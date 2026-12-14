extern crate napi_build;

use std::env;

fn main() {
    napi_build::setup();
    // On Linux, `-Wl,--no-relax` keeps the proved leanSPHINCS instructions as they are: GNU `ld`
    // otherwise rewrites the x86-64 GOT loads to `lea`, and `lld` rewrites AArch64 `adrp` and `add`
    // pairs to `nop` and `adr`. `LEAN_PQ_LINK_RELAX=allow` leaves the flag out, for a linker that
    // rejects it; the addon that linker writes does not hold the proved bytes when it relaxes them.
    println!("cargo:rerun-if-env-changed=LEAN_PQ_LINK_RELAX");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && env::var("LEAN_PQ_LINK_RELAX").as_deref() != Ok("allow")
    {
        println!("cargo:rustc-cdylib-link-arg=-Wl,--no-relax");
    }
    // On x86-64 glibc Linux, `-z separate-code` and `-e 0` give the addon entry address 0 on a
    // read-only page, the shape the linked-ELF checkers take for a library that only a dynamic
    // loader runs: napi's cross `ld` otherwise sets the entry to the start of `.text`. The musl
    // addon links with Zig, which rejects `-z separate-code`; its addon passes the checkers as is.
    if env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux")
        && env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("x86_64")
        && env::var("CARGO_CFG_TARGET_ENV").as_deref() == Ok("gnu")
    {
        println!("cargo:rustc-cdylib-link-arg=-Wl,-z,separate-code");
        println!("cargo:rustc-cdylib-link-arg=-Wl,-e,0");
    }
}
