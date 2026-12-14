# unanime-storage

Durable storage for Unanime replicas.
`SuperblockStore` records the term, vote, and snapshot anchor. `TwoRingWal`
keeps log entries and their headers in separate rings for recovery.

Use `OsFileDevice` for Unix files or implement `BlockDevice` for your own
storage. The replica depends on the device reporting a successful sync only
when the data is durable.
