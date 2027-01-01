# Unanime

> **Early development (pre-1.0):** Unanime is under active early development.
> Its Rust API, wire framing, and on-disk storage formats may change in
> breaking ways before `1.0`. Review the [limits](#limits) and test thoroughly
> under your own storage and network conditions before relying on it in
> production.

**Raft for replicated databases, queues and metadata stores in Rust. No vote or
acknowledgement leaves until the write behind it is on disk.**

Unanime is a Raft library for building replicated databases, queues and metadata
stores in Rust. It includes the consensus logic, a write-ahead log and a wire
format. You supply the state machine and its snapshots, the event loop, and the
connections between replicas. It starts no background thread and needs no async
runtime.

## Why Unanime if we already have Raft?

Raft defines how replicas agree on a log. Unanime implements those rules
in Rust. It tracks which messages your service can send while a disk
write is still in progress.

Consider a vote. A Raft replica can vote for only one candidate per term.
If it replies before saving its vote, a crash could let it vote twice.

Unanime gives your service a write request and holds the reply. In this
example, write `42` stores the term and vote. Only after the write is
durable can your service acknowledge `42` and collect the reply.

*Flow summary:* `Candidate` requests a vote in term 7 -> your service calls
`step_wire` and `take_ready` -> Unanime returns write ID `42` and holds the
reply -> if storage confirms durability, `step_persist_ack(42)` + `take_ready`
releases the vote grant; if storage fails, no reply is ever released.

```mermaid
sequenceDiagram
    accTitle: When can a replica send its vote?
    accDescr: Unanime holds the vote reply until the service confirms that the term and vote are durable. A failed sync leaves the reply pending.
    participant C as Candidate
    participant H as Your service
    participant U as Unanime
    participant D as Storage

    C->>H: Request a vote in term 7
    H->>U: step_wire, then take_ready
    U-->>H: Save term and vote (write ID 42)
    Note over H,U: Unanime holds the vote reply
    H->>D: Persist
    alt Sync succeeds
        D-->>H: Durable
        H->>U: step_persist_ack for ID 42
        H->>U: take_ready()
        U-->>H: Release the vote reply
        H-->>C: Vote granted
    else Sync fails
        D-->>H: Error
        Note over H,U: No acknowledgement, no reply
    end
```

Your service chooses how to store the vote and send the reply. Unanime
also provides a write-ahead log, lease checks for local reads and a way
to detect a leader that still sends heartbeats while writes stall. If
your current Raft library already fits those needs, there's little
reason to switch.

## How a write commits

A key-value store runs one replica in each of three availability zones.
When a client sends `put("color", "blue")`, the leader can forward the entry
to both followers while writing it to its own disk.

In this group, a new write needs two durable copies to commit. The leader
counts its own copy only after your application confirms that the write
has reached durable storage.

The log index returned by `propose` is tentative. If leadership changes, a
different write can take that slot. Before reporting success, match the
client's `(client_id, seq_no)` to the committed entry in `ReadyWork::applies`.

Use a nonzero client ID for retries. The group tracks up to 64 request IDs
across all clients. After eviction, an old request can execute again.

## Changing voters

To replace replica 3 with replica 4, add 4 as a learner and let it catch up.
If the leader has compacted its log, the snapshot must include 4 before
promotion. Include 3 in the target learners when you demote it.

Start replica 4 with `PersistedState::bootstrap_with_learners`: the voters of the
group, and 4 as a learner. Without its own ID it takes itself for a removed
replica and does nothing.

While both configurations are active, a quorum needs a majority of the old
voters `{1, 2, 3}` and a majority of the new voters `{1, 2, 4}`.

| Replicas with durable copies | Old group | New group | Quorum |
| --- | --- | --- | --- |
| 1 and 3 | 2 of 3 | 1 of 3 | No |
| 1 and 2 | 2 of 3 | 2 of 3 | Yes |
| 1, 3 and 4 | 2 of 3 | 2 of 3 | Yes |

We use **Lean 4** to prove specific rules in the consensus kernel. One proof
shows that any quorum accepted during this transition has both majorities.
Another shows that a follower cannot authorize a local read under a lease.
The host remains responsible for durable writes and clock accuracy.

## Getting started

The full library requires Rust 1.100 or later and Unix file APIs.
The standalone `unanime-kernel` crate also works in `no_std` environments.

Add `unanime` to your project:

```sh
cargo add unanime
```

Or depend on a local checkout from your application directory:

```sh
cargo add unanime --path ../unanime
```

For a new group, give each replica a unique ID in `1..=7` and the same initial
set of voters. On restart, recover the replica's state and log payloads from
disk via `SuperblockStore::open` and `TwoRingWal::recover` instead of calling
`bootstrap` again.

<details>
<summary>Open the first replica in a three-node group</summary>

```rust
use std::collections::BTreeMap;
use unanime::{
    ClockSource, ConfigError, FailSlowConfig, MonotonicClock, NoopLiveness, UnanimeReplica,
};
use unanime::kernel::{KernelConfig, NodeSet, PersistedState};
use unanime::net::LaneLimits;

fn main() -> Result<(), ConfigError> {
    let voters = NodeSet::EMPTY.insert(1).insert(2).insert(3);
    let clock = MonotonicClock::new();
    let config = KernelConfig {
        self_id: 1,
        clock_mode: clock.mode(),
        lease_delta: 100,
        drift_epsilon: 5,
        detect_ticks: 300,
        rank_stagger_ticks: 20,
        max_uncommitted_bytes: 8 * 1024 * 1024,
        max_inflight_msgs: 16,
        max_inflight_bytes: 1024 * 1024,
        liveness_fabric_enabled: false,
    };

    let replica = UnanimeReplica::open(
        config,
        PersistedState::bootstrap(voters),
        BTreeMap::new(),
        NoopLiveness,
        LaneLimits::default(),
        FailSlowConfig::default(),
        clock.now(),
    )?;
    println!("Replica 1 starts as {:?}", replica.role());
    Ok(())
}
```

The example uses a monotonic clock in milliseconds. Choose a drift bound that
your clocks can uphold over the lease duration.

</details>

## Driving a replica

Pass incoming messages to `step_wire`, advance time with `tick`, and submit
client writes with `propose`. After each event, call `take_ready` to collect
the writes, outbound messages, and committed entries your application needs
to handle.

**Acknowledge a write only after it is durable.** Persist the term and vote
and acknowledge them before writing log entries for that term. After each
`step_persist_ack`, call `take_ready` again to collect any messages or writes
that were waiting for the acknowledgement.

Apply committed entries in order and skip repeated effects for duplicates.
Track the index your application has actually applied. `applied_index()` counts
an entry once `take_ready` has returned it, before your application runs it.

For a local read, call `authorize_read` on the leader. If it returns
`LocalImmediate`, serve the read from application state at the returned index.

The host transfers snapshot data separately from the snapshot anchor. Get it from
the replica that sent the `InstallSnapshot` message: that is not always the leader.
If no such message with this index arrived, the snapshot is one of your own
application state: store that state and fetch nothing.
Acknowledge installation only after both are durable. Compact applied entries
proactively with `build_local_snapshot_anchor`, `complete_local_compaction`,
and `TwoRingWal::recycle_upto` before filling the 56-entry normal log window.
Another thread can store the checkpoint and the superblock while writes go on, as
the `background_compaction` example shows. A newly elected leader should call
`propose_noop` to commit prior-term entries without waiting for a client write.
Turn on commit hints with `enable_commit_hints` so that repeated restarts before
a compaction cannot fill the window. See `ReadyWork` in the API documentation
(`cargo doc --workspace --locked --no-deps --open`) for the full persistence
order.

## Limits

A group supports up to seven replicas (`1..=7`) in one region, including
learners and replicas involved in a membership change. The in-memory log window
holds up to 64 uncompacted entries (`MAX_LOG_WINDOW = 64`: 56 normal write
slots plus 8 slots reserved for control entries and leader commit barriers), so
hosts must compact applied history periodically and size `TwoRingWal`'s prepare
ring with spare room for recovery control frames. The API, wire format, and
on-disk format may change before 1.0.

## License

Apache-2.0

---

[Design guide][design] · [References][references]

[design]: DESIGN.md
[references]: DESIGN.md#references
