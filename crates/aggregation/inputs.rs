//! The guest's compiler, which `build.rs` and `formal/lean_vm/scripts/guest-export --compiler-digest` share: the files
//! the guest is compiled by, and their digest, the artefact's `compiler` line.

use std::path::Path;

/// The compiler and its driver (`formal/lean_vm/scripts/rust-compile`): paths from the repository's root, a directory
/// standing for its `.rs` files.
pub const COMPILER: &[&str] = &[
    "crates/zkdsl_compiler/src",
    "crates/zkdsl_compiler/Cargo.toml",
    "formal/lean_vm/scripts/rust-compile/src",
    "formal/lean_vm/scripts/rust-compile/Cargo.toml",
];

/// Keccak-256, in hexadecimal, of the files of [`COMPILER`] under `root` in the order of their paths, each its path
/// and its contents' Keccak-256.
pub fn compiler_digest(root: &Path) -> String {
    let mut files = Vec::new();
    for input in COMPILER {
        if root.join(input).is_dir() {
            source_files(root, input, &mut files);
        } else {
            files.push(input.to_string());
        }
    }
    files.sort();
    let mut all = Vec::new();
    for file in &files {
        let text = std::fs::read(root.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"));
        all.extend_from_slice(file.as_bytes());
        all.push(0);
        all.extend_from_slice(&keccak256::hash(&text));
    }
    keccak256::hash(&all).iter().map(|b| format!("{b:02x}")).collect()
}

/// The `.rs` files under the directory `dir` of `root`, at any depth.
fn source_files(root: &Path, dir: &str, out: &mut Vec<String>) {
    let entries = std::fs::read_dir(root.join(dir)).unwrap_or_else(|e| panic!("{dir}: {e}"));
    for entry in entries {
        let name = entry.unwrap().file_name().into_string().unwrap();
        let path = format!("{dir}/{name}");
        if root.join(&path).is_dir() {
            source_files(root, &path, out);
        } else if name.ends_with(".rs") {
            out.push(path);
        }
    }
}
