# lean-pq-native

The internal C ABI (`lpq_*`) that the Java, .NET, Go, Zig and Nim bindings call. It is not a supported or versioned C API.

- Java loads its `cdylib` through FFM and .NET through P/Invoke; Go, Zig and Nim link its `staticlib`.
- [`include/lean_pq_native.h`](include/lean_pq_native.h) declares every function, handle and byte format. A list of byte strings of varying lengths, such as leanPCS claims and openings, is one buffer: each string after its length, 4 bytes little-endian.
- `scripts/stage-static.sh` builds one Rust target's static archive with `cargo zigbuild` and stages it for Go, Zig and Nim, without the LLVM bitcode that Go refuses since Go 1.27 (`scripts/strip-archive.sh`, which needs `rustup component add llvm-tools`).
- On Linux, `build.rs` links the `cdylib` with `-Wl,--no-relax`, which keeps the proved leanSPHINCS and leanXMSS instructions as they are. A program that links the `staticlib` must pass the flag itself (see [Verified leanSPHINCS notes](../README.md#verified-leansphincs-notes-linux)). `LEAN_PQ_LINK_RELAX=allow` leaves the flag out, for a linker that rejects it, such as Zig's (`cargo zigbuild`).
