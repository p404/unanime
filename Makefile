.PHONY: all fmt clippy no-std test test-default-features doc package bakeoff export-trace

all: fmt clippy no-std test-default-features test doc

fmt:
	cargo fmt --all -- --check

clippy:
	cargo clippy -p unanime-kernel --no-default-features -- -D warnings
	cargo clippy -p unanime-kernel -p unanime-storage -p unanime-net -p unanime-core -p unanime -- -D warnings
	cargo clippy --workspace --all-targets --all-features -- -D warnings

no-std:
	cargo check -p unanime-kernel --no-default-features

test-default-features:
	cargo test -p unanime-kernel --lib
	cargo test -p unanime-storage
	cargo test -p unanime-net
	cargo test -p unanime-core
	cargo test -p unanime --doc

test:
	cargo test --workspace

doc:
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

package:
	cargo package --workspace --exclude unanime-sim --locked

bakeoff:
	cargo run --release -p unanime-core --example local_bakeoff

export-trace:
	cargo run -p unanime-sim --example export_trace
