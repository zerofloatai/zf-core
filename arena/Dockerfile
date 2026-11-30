# Multi-stage Linux container for leanprover/lean-kernel-arena
# Builds zf-verify completely offline (zero external Cargo crates).

FROM rust:1.85-slim-bookworm AS builder

WORKDIR /src/crates
COPY crates/ /src/crates/

RUN cargo build --release -p zf-verify --offline

FROM debian:bookworm-slim AS runtime

COPY --from=builder /src/crates/target/release/zf-verify /usr/local/bin/zf-verify

ENTRYPOINT ["/usr/local/bin/zf-verify", "--arena"]
