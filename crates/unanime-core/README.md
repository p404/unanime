# unanime-core

Drive a Raft-based replica from your Rust event loop. Feed `UnanimeReplica`
client proposals, clock ticks, and peer messages. Its `take_ready` method
returns the work your application must perform.

Follow the persistence order in `ReadyWork`. Acknowledge each write with
`step_persist_ack` only after it is durable, then drain any newly available work.

See the [`unanime` documentation](https://docs.rs/unanime) for a complete example
opening the first replica in a three-node group.
