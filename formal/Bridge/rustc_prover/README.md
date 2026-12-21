# The `x86v3clmul` prover pin

`build.sh` compiles the `x86v3clmul` tier of the prover (`crates/tiers/x86v3clmul`) behind the C entry points of `shim/src/lib.rs` into one fat-LTO assembly module, `shim/asm/prover-x86v3clmul.s`, which `SHA256SUMS` pins. The assembly is over the repository's 1 MiB file limit and is not committed: run `build.sh` before anything reads it, and `build.sh --check` to rebuild it twice and compare.

- Flags: the bindings' x86-64 baseline (`-C target-cpu=x86-64 -C target-feature=+avx2,+pclmulqdq`, `bindings/.cargo/config.toml`), and `scripts/tier-rustc`, which adds the tier's features (`crates/tiers/generate.sh`: `$x86v3,+vpclmulqdq`) to the tier's crates. The workspace's release profile, but fat LTO in place of thin.
- Allocator: the release links jemalloc (`allocator`), the pin links the C library's `malloc`, as the shim installs no global allocator. Both sit behind Rust's allocation entries (`__rust_alloc`, `__rust_dealloc`, `__rust_realloc`, `__rust_alloc_zeroed`), whose contract the proofs assume.
- Panics unwind, as in the release.
- `build.sh --undefined` lists the symbols the assembly calls and does not define. It needs `clang`: GNU `as` rejects the quoted symbol names.
