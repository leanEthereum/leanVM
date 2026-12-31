//! Links the shared library on Linux with `-Wl,--no-relax`, so that the linker keeps the proved
//! leanSPHINCS instructions as they are: GNU `ld` otherwise rewrites the x86-64 GOT loads to `lea`,
//! and `lld` rewrites AArch64 `adrp` and `add` pairs to `nop` and `adr`. The flag applies to the
//! `cdylib` only. A program that links the static library must pass the flag itself.
//!
//! `LEAN_PQ_LINK_RELAX=allow` leaves the flag out, for a linker that rejects it. The library that
//! linker writes does not hold the proved bytes when it relaxes them.

use std::env;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=LEAN_PQ_LINK_RELAX");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && env::var("LEAN_PQ_LINK_RELAX").as_deref() != Ok("allow")
    {
        println!("cargo:rustc-cdylib-link-arg=-Wl,--no-relax");
    }
}
