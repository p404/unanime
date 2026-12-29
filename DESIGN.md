# Design and references

Unanime implements a Raft-based protocol in Rust. The application owns the
event loop, clock, storage and transport. The library decides which writes
to request, which messages can leave and which entries the application can
apply.

## What ships

The `unanime` crate brings four Rust crates together. The kernel runs
without the standard library or a heap. The full library uses Unix file
APIs and has no third-party runtime dependencies.

| Crate | Responsibility | Start with |
| --- | --- | --- |
| `unanime-kernel` | Elections, log replication, membership changes and read leases | `step`, `next_owned_term`, `authorize_read` |
| `unanime-core` | Connects the kernel to the application's event loop | `UnanimeReplica`, `ReadyWork` |
| `unanime-storage` | Stores replica metadata and keeps log headers and payloads in separate rings | `SuperblockStore`, `TwoRingWal` |
| `unanime-net` | Encodes frames with CRC32C checksums and queues control traffic separately from log data | `WireEnvelope`, `DualLanePeerRouter` |

To follow a write in the code, start at `UnanimeReplica::propose`. Inspect
the work returned by `take_ready`, then follow `step_persist_ack` to see
which messages and application updates the completed writes release.

## How Unanime evolved

We started with three replicas in one region, one per availability zone.
Raft gave us a way to agree on the order of writes. We still had to decide
what the leader could do while it waited for its disk.

### When the followers finish first

Suppose A leads the group and a client asks it to set `color` to `blue`.
A has saved its current term and vote, and the waiting period for any
earlier read leases has passed. It sends the new entry to B and C while
writing the same entry locally. Both followers finish first.

| What A knows | Confirmed copies | What A can do |
| --- | --- | --- |
| B has acknowledged the write | B | Keep waiting for a majority. |
| C has also acknowledged it | B and C | Count a majority, even while A's disk is busy. |
| A's host has confirmed its local sync | A, B and C | Hand the committed entry to the application in log order. |

The group can commit the write before A can apply it locally. That distinction
shaped the API. The Rust kernel keeps durable state separate from work in
progress. It asks the application hosting the replica to perform I/O. The
host reports completed writes through `PersistAck` events. This lets a
service overlap disk and network operations in its own event loop.

A write can also replace entries that are already on disk. As soon as the host takes
such a write, the replica stops counting on the old entries. The disk may lose them
at any moment, and the confirmation comes only later. The host must run WAL work in
the order it took it. The documentation of `ReadyWork` has the details.

### What a heartbeat tells us

A leader with a slow disk can keep sending heartbeats even as writes stall.
We gave votes and heartbeats their own queue so they can get past a backlog
of log entries. That also makes heartbeat latency a poor measure of how
long a client waits for a write.

For example, a 2 ms round trip between the followers and disk sync times
of 3 ms and 5 ms give a probe estimate of 7 ms. The driver adds the round
trip to the slower sync. If client writes keep taking much longer, a
follower that is close to the latest commit and has heard recently from
its peer can request a pre-vote. The usual election rules still decide
who leads.

### How replacing a voter changed election terms

A term is the number attached to an election. In Unanime, each replica
has a sequence of terms it can propose. Our first version spaced those
numbers by the current voter count.

Replace voter 3 with voter 4. The group still has three voters, but IDs 1
and 4 are now three apart. With a spacing of three, both could pick term 4
after term 3. That gave the two candidates a chance to split the vote.

We changed the spacing to seven, the number of replica IDs the kernel
supports. Replica 1 can propose terms 1, 8, 15 and so on. Replica 4 gets
4, 11, 18. Those sequences stay the same as voters join and leave.
A candidate still needs votes to win.

We used Lean 4 (`proofs/lean/Proofs.lean`) to prove that distinct valid IDs
choose different terms when the counter has room for another full step of
seven. We also proved that while both voter sets are active, every accepted
quorum has a majority in each set. A separate proof shows that a follower
cannot authorize a local read under a lease.

These proofs cover specific kernel decisions. The host supplies a clock
that meets the configured drift or uncertainty bound and acknowledges
writes only after they are durable. The crates build without Lean.

### Why one replica keeps five copies of its vote

Each replica stores its term, vote and snapshot metadata in a small record
called the superblock. Our first layout kept four copies. Two matching
copies could get a replica through recovery. If those were the only two
left, losing one more sector could prevent the next restart.

The current layout reserves five sectors. An update requires four verified
copies, so one sector can be unavailable. On restart, the store looks for
the newest consistent generation with at least two distinct matching copy
tags. Before reopening, it restores at least three correctly placed copies.
That leaves two if another sector fails.

These are local copies. All five together still represent one replica's vote.

### What changed when we batched writes

A follower has log entries 1 through 5. Only 1 and 2 are committed. A new
leader replaces the rest with two different entries, 3′ and 4′. The host
writes both in one batch. The write-ahead log (WAL) keeps payloads and
headers in separate rings, so the host syncs both rings before it reports
either write to the kernel.

| Point in time | Live entries on disk | Kernel's view of the durable log |
| --- | --- | --- |
| Before replacement | 1, 2, 3, 4, 5 | 1, 2, 3, 4, 5 |
| After the host acknowledges 3′ | 1, 2, 3′, 4′ | 1, 2, 3′ |
| After the host acknowledges 4′ | 1, 2, 3′, 4′ | 1, 2, 3′, 4′ |

An earlier driver saw the last index drop from 5 to 3 and queued a request
to delete everything above 3. By the time the host picked up that request,
it could erase 4′.

Now the conflicting write itself retires the old entries. Acknowledging it
never queues a second truncation. When a snapshot or repair requires a
separate truncation, the host completes it before writing any new entries.

## References

| Paper | Idea in Unanime | Rust entry point |
| --- | --- | --- |
| [Raft][raft] (2014) | Require a majority in each voter set | `Membership::is_quorum` |
| [Ongaro’s dissertation][thesis] §10.2.1 | Replicate while writing locally | `handle_propose` |
| [LeaseGuard][lease] (2026) | Tie read leases to committed entries | `authorize_read` |
| [CockroachDB leader leases][cockroach] §3.3.5 | Check quorum support before changing voters | `lsu_blocks_reconfig` |
| [Avicenna][avicenna] (2026) | Estimate latency under a different leader | `record_shadow_probe_ack` |
| [One-Size-Fits-None][adr] (2025) | Detect sustained slowdowns | `FailSlowCanary::evaluate` |
| [Protocol-Aware Recovery][ctrl] (2018) | Ask peers about damaged log entries | `handle_local_corrupt_slot` |
| [Lean 4][lean] (2021) | Verify how replicas choose election terms | `next_owned_term` |

**Related code** · [etcd Raft][etcd] · [TigerBeetle journal][journal] · [TigerBeetle superblock][superblock]

[raft]: https://www.usenix.org/conference/atc14/technical-sessions/presentation/ongaro "Diego Ongaro and John Ousterhout, In Search of an Understandable Consensus Algorithm, USENIX ATC 2014, §§5–6"
[thesis]: https://web.stanford.edu/~ouster/cgi-bin/papers/OngaroPhD.pdf#page=159 "Diego Ongaro, Consensus: Bridging Theory and Practice, Stanford 2014, §10.2.1"
[lease]: https://arxiv.org/abs/2512.15659 "A. Jesse Jiryu Davis, Murat Demirbas and Lingzhi Deng, LeaseGuard: Raft Leases Done Right, SIGMOD 2026"
[cockroach]: https://assets.ctfassets.net/00voh0j35590/2EHUM3hbvPrvrYle4IAB5c/f5ad2be3b27726d04715e40785dd086c/leader-leases-paper-2.pdf#page=6 "Ibrahim Kettaneh et al., Scalable Leader Leases for Multi Consensus Groups in CockroachDB, SIGMOD Companion 2026, §3.3.5"
[avicenna]: https://khiemn.com/publication/avicenna/avicenna-eurosys26.pdf "Christopher Hodsdon et al., Avicenna: Masking Slowdowns in Replicated State Machines with Counterfactual Evaluation, EuroSys 2026"
[adr]: https://www.usenix.org/conference/nsdi25/presentation/lu "Ruiming Lu et al., One-Size-Fits-None: Understanding and Enhancing Slow-Fault Tolerance in Modern Distributed Systems, NSDI 2025"
[ctrl]: https://www.usenix.org/conference/fast18/presentation/alagappan "Ramnatthan Alagappan et al., Protocol-Aware Recovery for Consensus-Based Storage, FAST 2018"
[lean]: https://lean-lang.org/papers/lean4.pdf "Leonardo de Moura and Sebastian Ullrich, The Lean 4 Theorem Prover and Programming Language, CADE 2021"
[etcd]: https://github.com/etcd-io/raft
[journal]: https://github.com/tigerbeetle/tigerbeetle/blob/main/src/vsr/journal.zig
[superblock]: https://github.com/tigerbeetle/tigerbeetle/blob/main/src/vsr/superblock.zig
