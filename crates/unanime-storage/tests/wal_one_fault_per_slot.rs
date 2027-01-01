//! Random histories of one WAL: writes, truncations, compactions, restarts and power losses in the
//! middle of them, then damage and repairs. Every entry is stored twice (prepare and header), so
//! with at most one fault per slot, recovery must neither forget an acknowledged entry nor return
//! a different one. It may report the slot as faulty, and the group repairs it. Without a fault, it
//! should not report any slot as faulty, also not after a power loss in the middle of an append. A
//! torn frame can show the stamp of an older one, so that can happen, but it must be rare.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::indexing_slicing)]

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use unanime_kernel::{
    ClockInterval, EntryKind, EntryMeta, NodeSet, PersistedState, SnapshotAnchor,
};
use unanime_storage::{
    BlockDevice, HEADER_SLOT_SIZE, StorageError, TwoRingWal, WalHeaderSlot, WalRecoveryReport,
    payload_digest_128,
};

type Wal = TwoRingWal<Ring, Ring>;
type Header = [u8; HEADER_SLOT_SIZE];
/// How many writes and syncs the disks can still do. `None` means no limit.
type Power = Rc<Cell<Option<u64>>>;
const SLOTS: usize = 64;
/// The smallest unit that reaches the disk as a whole.
const SECTOR_SIZE: usize = 512;

/// One of the two rings. The header ring also remembers every version of every slot, oldest first,
/// because a lost write can leave any of them behind, also one from the middle of a batch.
#[derive(Clone)]
struct Ring {
    bytes: Vec<u8>,
    /// Offset, old bytes and new bytes of the writes since the last sync.
    unsynced: Vec<(usize, Vec<u8>, Vec<u8>)>,
    versions: Vec<Vec<Header>>,
    synced_versions: Vec<usize>,
    power: Power,
}

impl Ring {
    fn new(len: usize, header_slots: usize, power: &Power) -> Self {
        Self {
            bytes: vec![0; len],
            unsynced: Vec::new(),
            versions: vec![vec![[0; HEADER_SLOT_SIZE]]; header_slots],
            synced_versions: vec![1; header_slots],
            power: power.clone(),
        }
    }

    fn use_power(&self) -> Result<(), StorageError> {
        match self.power.get() {
            Some(0) => Err(StorageError::MalformedRecord {
                reason: "power loss",
            }),
            left => {
                self.power.set(left.map(|n| n - 1));
                Ok(())
            }
        }
    }

    fn header(&self, slot: usize) -> Header {
        let at = slot * HEADER_SLOT_SIZE;
        self.bytes[at..at + HEADER_SLOT_SIZE].try_into().unwrap()
    }

    fn put(&mut self, at: usize, data: &[u8]) {
        self.bytes[at..at + data.len()].copy_from_slice(data);
        if !self.versions.is_empty() {
            self.note_version(at / HEADER_SLOT_SIZE);
        }
    }

    /// Changes bytes on the disk behind the back of the WAL.
    fn break_at(&mut self, at: usize, data: &[u8]) {
        self.put(at, data);
        // Only a new write can be lost now. Before it, the slot would have a second fault.
        if let Some(versions) = self.versions.get_mut(at / HEADER_SLOT_SIZE) {
            versions.drain(..versions.len() - 1);
        }
        self.synced_versions = self.versions.iter().map(Vec::len).collect();
    }

    /// Every sector of every unsynced write reaches the disk or not.
    fn lose_power(&mut self, rng: &mut Rng) {
        let writes = std::mem::take(&mut self.unsynced);
        for (at, old, _) in writes.iter().rev() {
            self.put(*at, old);
        }
        for (versions, synced) in self.versions.iter_mut().zip(&self.synced_versions) {
            versions.truncate(*synced);
        }
        let chance = [0, 50, 90, 100][rng.below(4) as usize];
        for (at, _, new) in &writes {
            let mut from = *at;
            while from < at + new.len() {
                let to = ((from / SECTOR_SIZE + 1) * SECTOR_SIZE).min(at + new.len());
                if rng.percent(chance) {
                    self.put(from, &new[from - at..to - at]);
                }
                from = to;
            }
        }
        self.synced_versions = self.versions.iter().map(Vec::len).collect();
    }

    fn note_version(&mut self, slot: usize) {
        let now = self.header(slot);
        if self.versions[slot].last() != Some(&now) {
            self.versions[slot].push(now);
        }
    }
}

impl BlockDevice for Ring {
    fn read_at(&self, offset: u64, buf: &mut [u8]) -> Result<(), StorageError> {
        let at = offset as usize;
        let cap = self.len();
        let len = buf.len();
        let from = self.bytes.get(at..at + len);
        buf.copy_from_slice(from.ok_or(StorageError::OutOfBounds { offset, len, cap })?);
        Ok(())
    }

    fn write_at(&mut self, offset: u64, data: &[u8]) -> Result<(), StorageError> {
        self.use_power()?;
        let at = offset as usize;
        let (len, cap) = (data.len(), self.len());
        let old = self.bytes.get(at..at + len);
        let old = old.ok_or(StorageError::OutOfBounds { offset, len, cap })?;
        self.unsynced.push((at, old.to_vec(), data.to_vec()));
        self.put(at, data);
        Ok(())
    }

    fn sync_data(&mut self) -> Result<(), StorageError> {
        self.use_power()?;
        self.unsynced.clear();
        self.synced_versions = self.versions.iter().map(Vec::len).collect();
        Ok(())
    }

    fn sync_parent_dir(&mut self) -> Result<(), StorageError> {
        Ok(())
    }

    fn len(&self) -> u64 {
        self.bytes.len() as u64
    }
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        let mut rng = Self(seed.wrapping_mul(0x2545_F491_4F6C_DD1D) | 1);
        for _ in 0..8 {
            rng.next();
        }
        rng
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x9E37_79B9_7F4A_7C15)
    }

    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 11) % n.max(1)
    }

    fn percent(&mut self, p: u64) -> bool {
        self.below(100) < p
    }
}

fn bootstrap() -> SnapshotAnchor {
    PersistedState::bootstrap(NodeSet::EMPTY.insert(1).insert(2).insert(3))
        .log
        .anchor
}

/// The payload has 24 bytes and up to `spread` - 1 more. With a small spread, frames of a full
/// ring start close to where older ones started.
fn entry(index: u64, term: u64, parent_hash: u128, tag: u64, spread: u64) -> (EntryMeta, Vec<u8>) {
    let mut payload = format!("i{index} t{term} x{tag}").into_bytes();
    let more = (tag.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> 40) % spread;
    payload.resize(24 + more as usize, 7);
    let payload_digest = payload_digest_128(&payload);
    let payload_bytes = payload.len() as u32;
    let ts = ClockInterval::exact(100 + index);
    let kind = EntryKind::Data;
    let entry_hash = EntryMeta::compute_full_hash(
        index,
        term,
        parent_hash,
        payload_digest,
        payload_bytes,
        ts,
        1,
        1,
        index,
        kind,
    );
    let meta = EntryMeta {
        index,
        term,
        parent_hash,
        entry_hash,
        payload_digest,
        payload_bytes,
        ts,
        key_hint: 1,
        client_id: 1,
        seq_no: index,
        kind,
    };
    (meta, payload)
}

struct Lab {
    wal: Wal,
    power: Power,
    anchor: SnapshotAnchor,
    /// Acknowledged entries above the anchor.
    log: BTreeMap<u64, EntryMeta>,
    /// Entries from this index on can be gone after a power loss: a write or truncation that
    /// removes them has started.
    replacing: Option<u64>,
    term: u64,
    tag: u64,
    spread: u64,
    payloads: BTreeMap<u128, Vec<u8>>,
    /// Offset, bytes before and bytes after of every prepare write.
    frames: Vec<(u64, usize, Vec<u8>, Vec<u8>)>,
    /// Slots with a fault that no write has removed.
    hit: BTreeSet<u64>,
    faulty: Vec<u64>,
    trace: Vec<String>,
}

fn slot_of(index: u64) -> usize {
    ((index - 1) % SLOTS as u64) as usize
}

impl Lab {
    fn new(ring: usize, spread: u64) -> Self {
        let power = Power::default();
        let (prepares, headers) = (
            Ring::new(ring, 0, &power),
            Ring::new(SLOTS * HEADER_SLOT_SIZE, SLOTS, &power),
        );
        Self {
            wal: TwoRingWal::new(prepares, headers, 1),
            power,
            anchor: bootstrap(),
            log: BTreeMap::new(),
            replacing: None,
            term: 1,
            tag: 0,
            spread,
            payloads: BTreeMap::new(),
            frames: Vec::new(),
            hit: BTreeSet::new(),
            faulty: Vec::new(),
            trace: Vec::new(),
        }
    }

    fn last(&self) -> u64 {
        self.log.keys().last().copied().unwrap_or(self.anchor.index)
    }

    fn power_lost(&self) -> bool {
        self.power.get() == Some(0)
    }

    /// Writes entries from `first` on, replacing what is there. Stops if the ring is full.
    fn write(&mut self, first: u64, count: u64, how: u64) {
        let mut parent = if first == self.anchor.index + 1 {
            self.anchor.entry_hash
        } else {
            self.log[&(first - 1)].entry_hash
        };
        let mut entries = Vec::new();
        for index in first..first + count {
            self.tag += 1;
            // A new leader can send entries of several terms at once.
            self.term += u64::from(self.tag.is_multiple_of(7));
            let e = entry(index, self.term, parent, self.tag, self.spread);
            parent = e.0.entry_hash;
            self.payloads.insert(parent, e.1.clone());
            entries.push(e);
        }
        self.replacing = Some(first);
        let before = self.wal.prepares_device().bytes.clone();
        match how {
            0 => {
                let staged = entries
                    .iter()
                    .enumerate()
                    .take_while(|(i, (meta, payload))| {
                        self.wal
                            .stage_append_with_truncate(*meta, payload, *i == 0)
                            .is_ok()
                    });
                let staged = staged.count();
                entries.truncate(staged);
                if staged != 0 && !self.power_lost() && self.wal.sync_both_rings().is_ok() {
                    self.finish(&entries, &before);
                }
            }
            1 => {
                let batch: Vec<_> = entries.iter().map(|(e, p)| (*e, p.as_slice())).collect();
                if self
                    .wal
                    .append_batch_and_sync_with_truncate(&batch, true)
                    .is_ok()
                {
                    self.finish(&entries, &before);
                }
            }
            _ => {
                for e in &entries {
                    self.replacing = Some(e.0.index);
                    let before = self.wal.prepares_device().bytes.clone();
                    if self.wal.append_and_sync(e.0, &e.1).is_err() {
                        break;
                    }
                    self.finish(std::slice::from_ref(e), &before);
                }
            }
        }
        if self.power_lost() {
            self.trace.push(format!("write {first}.. ({how}) started"));
        } else {
            self.replacing = None;
        }
    }

    fn finish(&mut self, entries: &[(EntryMeta, Vec<u8>)], before: &[u8]) {
        self.log.split_off(&entries[0].0.index);
        for (meta, _) in entries {
            self.trace
                .push(format!("write {}@{}", meta.index, meta.term));
            self.note_frame(meta.index, before);
            self.log.insert(meta.index, *meta);
        }
    }

    /// Remembers where the prepare of `index` is and what was there `before`.
    fn note_frame(&mut self, index: u64, before: &[u8]) {
        self.hit.remove(&index);
        self.faulty.retain(|&i| i != index);
        let h = self.wal.headers_device().header(slot_of(index));
        let h = WalHeaderSlot::decode(&h).unwrap();
        let at = h.prepare_offset as usize;
        let place = at..at + h.prepare_len as usize;
        let after = self.wal.prepares_device().bytes[place.clone()].to_vec();
        self.frames.push((index, at, before[place].to_vec(), after));
    }

    fn truncate(&mut self, keep: u64) {
        self.trace.push(format!("truncate above {keep}"));
        self.replacing = Some(keep + 1);
        if self.wal.truncate_suffix_above(keep).is_ok() {
            self.log.split_off(&(keep + 1));
            self.replacing = None;
        }
    }

    fn compact(&mut self, upto: u64) {
        let e = self.log[&upto];
        self.anchor = SnapshotAnchor {
            index: e.index,
            term: e.term,
            entry_hash: e.entry_hash,
            parent_hash: e.parent_hash,
            ..bootstrap()
        };
        self.trace.push(format!("compact up to {upto}"));
        let _ = self.wal.recycle_upto(upto);
        self.log = self.log.split_off(&(upto + 1));
    }

    fn repair(&mut self, index: u64) {
        let Some(&e) = self.log.get(&index) else {
            return;
        };
        let before = self.wal.prepares_device().bytes.clone();
        let done = self.wal.repair_slot(e, &self.payloads[&e.entry_hash]);
        self.trace
            .push(format!("repair {index}@{}: {}", e.term, done.is_ok()));
        if done.is_ok() {
            self.note_frame(index, &before);
        }
    }

    /// Restarts and checks what recovery reports. The replica then counts on that log.
    fn restart(&mut self, rng: &mut Rng, when: &str) -> Option<String> {
        if self.power_lost() {
            self.trace.push("power loss".into());
            self.power.set(None);
            self.wal.prepares_device_mut().lose_power(rng);
            self.wal.headers_device_mut().lose_power(rng);
        }
        let (prepares, headers) = (self.wal.prepares_device(), self.wal.headers_device());
        let before = prepares.bytes.clone();
        let mut wal = TwoRingWal::new(prepares.clone(), headers.clone(), self.wal.segment_gen());
        let report = match wal.recover(self.anchor, 16, 1_000) {
            Err(_) if self.power_lost() => {
                self.wal = wal;
                return None;
            }
            report => report.unwrap(),
        };
        self.wal = wal;
        if let Some(bad) = self.check(&report, when) {
            return Some(bad);
        }
        self.trace
            .push(format!("restart, faulty {:?}", report.faulty_indices));
        self.faulty.clone_from(&report.faulty_indices);
        let intact = |i: &u64| report.log.get(*i).is_some() && !report.log.is_faulty(*i);
        if let Some(first) = self.replacing.take() {
            self.log.split_off(&first);
            // Entries behind a damaged slot are not certain. The leader replaces them.
            let known = first == self.anchor.index + 1 || intact(&(first - 1));
            let end = if known { report.log.last_index() } else { 0 };
            for index in (first..=end).take_while(intact) {
                self.log.insert(index, report.log.get(index).unwrap());
                self.note_frame(index, &before);
            }
            let last = self.last();
            self.faulty.retain(|&i| i <= last);
            if self.wal.truncate_suffix_above(last).is_err() {
                self.replacing = Some(last + 1);
            }
        }
        self.hit.retain(|i| !intact(i));
        None
    }

    /// Restarts, sometimes with a power loss in the middle of the recovery.
    fn restarts(&mut self, rng: &mut Rng, when: &str) -> Option<String> {
        if !self.power_lost() && rng.percent(20) {
            self.power.set(Some(rng.below(6)));
            let bad = self.restart(rng, when);
            if bad.is_some() || !self.power_lost() {
                self.power.set(None);
                return bad;
            }
        }
        self.restart(rng, when)
    }

    fn step(&mut self, rng: &mut Rng, power_losses: bool) -> Option<String> {
        if power_losses && rng.percent(25) {
            self.power.set(Some(rng.below(12)));
        }
        let (first, last) = (self.anchor.index + 1, self.last());
        let room = self.anchor.index + SLOTS as u64 - last;
        match rng.below(24) {
            0..=8 if room > 4 => self.write(last + 1, 1 + rng.below(3), rng.below(3)),
            9..=14 if last >= first && room > 4 => {
                self.term += 1 + rng.below(2);
                let from = last - rng.below((last - first + 1).min(4));
                self.write(from, 1 + rng.below(4), rng.below(3));
            }
            15 if last >= first => {
                self.truncate(first - 1 + rng.below(last - first + 1));
                self.term += 1;
            }
            16..=17 if last >= first && self.faulty.is_empty() && self.hit.is_empty() => {
                self.compact(first + rng.below(last - first + 1));
            }
            18..=21 if !self.faulty.is_empty() => {
                self.repair(self.faulty[rng.below(self.faulty.len() as u64) as usize]);
            }
            22..=23 => return self.restarts(rng, "after a restart"),
            _ => {}
        }
        if self.power_lost() {
            return self.restarts(rng, "after a power loss");
        }
        self.power.set(None);
        None
    }

    /// Damages the place of `index` once: its header or its prepare.
    fn damage(&mut self, rng: &mut Rng, index: u64) -> Option<String> {
        let slot = slot_of(index);
        let ring = self.wal.headers_device_mut();
        match rng.below(8) {
            0..=3 => {
                let versions = &ring.versions[slot];
                let old = versions.len().checked_sub(2).map(|i| versions[i])?;
                ring.break_at(slot * HEADER_SLOT_SIZE, &old);
                Some(format!("header {index} went back by one version"))
            }
            4..=5 => {
                // The first 16 bytes name the slot.
                let bytes = [16, 128][rng.below(2) as usize];
                let at = slot * HEADER_SLOT_SIZE + rng.below(bytes) as usize;
                ring.break_at(at, &[ring.bytes[at] ^ (1 << rng.below(8))]);
                Some(format!("header {index} is corrupt"))
            }
            kind => {
                let (_, at, before, after) = self.frames.iter().rfind(|f| f.0 == index)?;
                let ring = self.wal.prepares_device_mut();
                if ring.bytes[*at..at + after.len()] != after[..] {
                    return None;
                }
                if kind == 6 {
                    ring.break_at(*at, before);
                    return Some(format!("prepare {index} was never written"));
                }
                let end = at + after.len() - 5;
                ring.break_at(end, &[ring.bytes[end] ^ 0xFF]);
                Some(format!("prepare {index} is damaged"))
            }
        }
    }

    /// What `report` gets wrong about the acknowledged entries.
    fn check(&self, report: &WalRecoveryReport, when: &str) -> Option<String> {
        let log = &report.log;
        let mut wrong = None;
        for (&index, stored) in &self.log {
            if self.replacing.is_some_and(|first| index >= first) {
                break;
            }
            let kind = match log.get(index) {
                None => Some("FORGOT"),
                Some(e) if !log.is_faulty(index) => (e != *stored).then_some("STALE"),
                Some(e) => ((e.term != 0 && e.term != stored.term)
                    || (e.entry_hash != 0 && e.entry_hash != stored.entry_hash))
                    .then_some("STALE-HEADER"),
            };
            if let Some(kind) = kind {
                wrong = Some(format!("{kind} {index}@{}", stored.term));
                break;
            }
        }
        // A torn write that replaces entries looks like two faults, so its slots may be faulty.
        let healthy = self.hit.is_empty() && self.faulty.is_empty();
        let end = self.replacing.filter(|&first| first <= self.last());
        let mut ghosts = report.faulty_indices.iter();
        if healthy && let Some(index) = ghosts.find(|&&i| end.is_none_or(|first| i < first)) {
            wrong = wrong.or(Some(format!("GHOST {index}")));
        }
        let wrong = wrong?;
        let found = (self.anchor.index + 1..=log.last_index()).map(|i| {
            let term = log.term_of(i).unwrap();
            format!("{i}@{term}{}", if log.is_faulty(i) { "?" } else { "" })
        });
        Some(format!(
            "{wrong} {when}: recovered {:?}, torn {:?}, stored {:?}\n      {}",
            found.collect::<Vec<_>>(),
            report.truncated_torn_tail,
            self.log
                .values()
                .map(|e| format!("{}@{}", e.index, e.term))
                .collect::<Vec<_>>(),
            self.trace.join("\n      "),
        ))
    }
}

/// Returns what recovery got wrong.
fn run(seed: u64) -> Option<String> {
    let mut rng = Rng::new(seed);
    let small = rng.percent(30);
    let ring = if small {
        1_500 + rng.below(1_500)
    } else {
        64 * 1024
    };
    let spread = [40, 40, 8, 2][rng.below(4) as usize];
    let mut lab = Lab::new(ring as usize, spread);
    let power_losses = rng.percent(50);
    for _ in 0..1 + rng.below(3) {
        for _ in 0..2 + rng.below(9) {
            if let Some(bad) = lab.step(&mut rng, power_losses) {
                return Some(bad);
            }
        }
        for _ in 0..rng.below(5) {
            // Slots above the end hold no acknowledged entry, but their headers can go back too.
            let index = (lab.last() + rng.below(3)).saturating_sub(rng.below(5));
            if index > lab.anchor.index
                && index < lab.anchor.index + SLOTS as u64
                && !lab.hit.contains(&index)
                && !lab.faulty.contains(&index)
                && let Some(what) = lab.damage(&mut rng, index)
            {
                lab.hit.insert(index);
                lab.trace.push(what);
            }
        }
        for when in ["after the damage", "after a second restart"] {
            if let Some(bad) = lab.restarts(&mut rng, when) {
                return Some(bad);
            }
        }
    }
    None
}

#[test]
fn recovery_keeps_every_entry_with_one_fault_per_slot() {
    let env = |name: &str, default: u64| {
        std::env::var(name)
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(default)
    };
    let (first, count) = (env("WAL_SEED", 1), env("WAL_SEEDS", 5_000));
    let mut bad = BTreeMap::<String, (u64, String)>::new();
    // The first ones found bugs before.
    for seed in [130_573].into_iter().chain(first..first + count) {
        if let Some(b) = run(seed) {
            let kind = b.split(' ').next().unwrap().to_string();
            let e = bad.entry(kind).or_insert((0, String::new()));
            e.0 += 1;
            if e.0 <= env("WAL_SHOW", 2) {
                e.1 += &format!("\n    seed {seed}: {b}");
            }
        }
    }
    let ghosts = bad.get("GHOST").map_or(0, |e| e.0);
    if ghosts <= count / 10_000 {
        bad.remove("GHOST");
    }
    let list: Vec<_> = bad
        .iter()
        .map(|(k, (n, ex))| format!("  {k}: {n}{ex}"))
        .collect();
    assert!(bad.is_empty(), "of {count} histories:\n{}", list.join("\n"));
}
