.PHONY: all fmt clippy no-std test doc bakeoff export-trace

all: fmt clippy no-std test doc

fmt:
	cargo fmt --all -- --check

clippy:
	cargo clippy --workspace --all-targets --all-features -- -D warnings

no-std:
	cargo check -p unanime-kernel --no-default-features

test:
	cargo test --workspace

doc:
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

bakeoff:
	cargo run --release -p unanime-core --example local_bakeoff

export-trace:
	cargo run -p unanime-sim --example export_trace
