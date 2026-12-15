# Security Policy

## Scope

Unanime is a sans-IO consensus library. The host application owns network
transport authentication (such as mTLS between peers), OS filesystem durability,
and clock accuracy. Unanime assumes non-Byzantine, authenticated cluster peers;
CRC32C frame checksums and 128-bit digests detect accidental corruption rather
than cryptographic forgery.

## Reporting a Vulnerability

If you discover a safety, durability, or security issue in Unanime, please report
it privately via GitHub Security Advisories on
`https://github.com/p404/unanime/security/advisories` rather than opening a
public issue. Include a minimal reproduction, affected crate version, and
observed impact.
