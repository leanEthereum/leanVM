fn main() {
    let dir = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-arg=-T{dir}/link.x");
    // Keep the relocations in the image (metadata only: the loaded bytes are the same): they pair each `auipc` with
    // its users exactly, for the proof generator.
    println!("cargo:rustc-link-arg=--emit-relocs");
    println!("cargo:rerun-if-changed=link.x");
}
