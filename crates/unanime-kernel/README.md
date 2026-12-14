# unanime-kernel

The consensus state machine for Unanime.
It runs without the Rust standard library, heap allocation, or external dependencies.

Pass one `Input` to `step` and use the returned `StepEffects` to drive your
storage and transport. Report a write with `Input::PersistAck` only once it is
durable. The kernel can then release messages that depend on the write.

Use `unanime-core` for a replica driver that also manages payloads and peer queues.
