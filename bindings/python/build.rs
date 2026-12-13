//! Links the extension module on Linux with `-Wl,--no-relax`, so that the linker keeps the proved
//! leanSPHINCS instructions as they are: GNU `ld` otherwise rewrites the x86-64 GOT loads to `lea`,
//! and `lld` rewrites AArch64 `adrp` and `add` pairs to `nop` and `adr`. The script ships in the
//! sdist, so a wheel built from it gets the flag too.
//!
//! `LEAN_PQ_LINK_RELAX=allow` leaves the flag out, for a linker that rejects it. The module that
//! linker writes does not hold the proved bytes when it relaxes them.
//!
//! On x86-64 Linux it also passes `-Wl,-z,separate-code` and `-Wl,-e,0`, so that the module's
//! entry address is 0 on a read-only page, the shape the linked-ELF checkers take for a library
//! that only a dynamic loader runs: the musllinux toolchain's `ld` otherwise puts the first page
//! in an executable segment, and older `ld` versions set the entry to the start of `.text`.

use std::env;

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=LEAN_PQ_LINK_RELAX");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && env::var("LEAN_PQ_LINK_RELAX").as_deref() != Ok("allow")
    {
        println!("cargo:rustc-cdylib-link-arg=-Wl,--no-relax");
    }
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64")
    {
        println!("cargo:rustc-cdylib-link-arg=-Wl,-z,separate-code");
        println!("cargo:rustc-cdylib-link-arg=-Wl,-e,0");
    }
}
