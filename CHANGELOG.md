# Changelog

All notable changes to Unanime are documented in this file.

## [0.1.1] - 2026-12-14

### Fixed
- **Checkpoint client deduplication accuracy:** `build_local_snapshot_anchor` now
  replays `persisted.log.anchor.dedup_ring` over `(anchor.index + 1)..=anchor_index`
  instead of reading the live volatile ring, preventing newer writes from evicting
  older deduplication entries before checkpoint replay.
- **Crash-recovery deduplication initialization:** `crash_recover` now initializes
  deduplication state strictly from `persisted.log.anchor.dedup_ring` so post-anchor
  records cannot evict anchored requests before WAL replay.
- **Full log-window restart deadlock:** Reserved `LOG_WINDOW_CONTROL_HEADROOM = 8`
  slots of the 64-entry `LogWindow` for control entries and current-term commit
  barriers (enforced symmetrically on leaders and followers), added
  `UnanimeReplica::propose_noop`, and enforced checked log-index increments.
- **Packaging and metadata:** Anchored `include` globs in root `Cargo.toml` so
  `specs/tla/README.md` is excluded from the published `unanime` tarball, added
  `repository` metadata across all publishable crates, and enabled `missing_docs`
  across the workspace.

### Added
- `LOG_WINDOW_CONTROL_HEADROOM` constant in `unanime-kernel` and
  `UnanimeReplica::propose_noop` in `unanime-core`.
- `Display` and `core::error::Error` implementations for `ProposeError`.
- Full test suites, TLA+/Veil/SMT specifications, Kani harnesses, and refreshed
  Lean 4 / Aeneas proofs in the repository.
- GitHub Actions CI workflow (`.github/workflows/ci.yml`).

## [0.1.0] - 2026-12-14

- Initial release of `unanime`, `unanime-kernel`, `unanime-storage`,
  `unanime-net`, and `unanime-core`.
