# unanime-core

Drive a Raft-based replica from your Rust event loop. Feed `UnanimeReplica`
client proposals, clock ticks, and peer messages. Its `take_ready` method
returns the work your application must perform.

Follow the persistence order in `ReadyWork`. Acknowledge each write with
`step_persist_ack` only after it is durable, then drain any newly available work.

The workspace README shows how to open the first replica in a three-node group.
