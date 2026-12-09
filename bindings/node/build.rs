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
}
