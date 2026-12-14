# unanime-net

Encode messages and queue traffic between Unanime replicas.
Each peer has separate queues for control messages and log data, so a backlog
of writes need not delay a heartbeat.

Use `encode_envelope` and `decode_envelope` for a transport that preserves message
boundaries. Use `read_frame` and `write_frame` for byte streams.
