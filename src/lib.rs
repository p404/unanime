// Rustdoc renders both files on one page. Resolve both README links on that page.
#![doc = "[design]: #design-and-references\n[references]: #references\n"]
#![doc = include_str!("../README.md")]
#![doc = include_str!("../DESIGN.md")]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

#[doc(inline)]
pub use unanime_core::*;

/// Protocol types and consensus transitions.
pub use unanime_kernel as kernel;
/// Message framing and per-peer queues.
pub use unanime_net as net;
/// Durable replica metadata and write-ahead logging.
pub use unanime_storage as storage;
