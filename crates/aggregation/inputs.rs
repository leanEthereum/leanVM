//! The guest's compiler, which `build.rs` and `formal/lean_vm/scripts/guest-export --compiler-digest` share: the files
//! the Lean front and back ends compile the guest from, and their digest, the artefact's `compiler` line.

use std::path::Path;

/// The Lean front and back ends with their driver (`cli/GuestArtifact.lean`), the modules it imports and the Lean
/// toolchain: paths from the repository's root, a directory standing for its `.lean` files. A directory holding a
/// `.lake` is not listed, since a Lean build writes there.
pub const COMPILER: &[&str] = &[
    "formal/lean_vm/cli/GuestArtifact.lean",
    "formal/lean_vm/LeanVM/Frontend",
    "formal/lean_vm/LeanVM/Compiler",
    "formal/lean_vm/LeanVM/Core",
    "formal/lean_vm/LeanVM/Core.lean",
    "formal/lean_vm/LeanVM/GetElemDecide.lean",
    "formal/lean_vm/LeanVM/Parameters",
    "formal/lean_vm/lakefile.toml",
    "formal/lean_vm/lake-manifest.json",
    "formal/lean_vm/lean-toolchain",
    "formal/Statement/Fast",
    "formal/Statement/Field.lean",
    "formal/Statement/Keccak.lean",
    "formal/Statement/LeanIsa.lean",
    "formal/Statement/LeanVmVerifier.lean",
    "formal/Statement/Lemmas/FieldModulus.lean",
    "formal/Statement/Verifier",
    "formal/fast_fields/FastFields",
];

/// Keccak-256, in hexadecimal, of the files of [`COMPILER`] under `root` in the order of their paths, each its path
/// and its contents' Keccak-256.
pub fn compiler_digest(root: &Path) -> String {
    let mut files = Vec::new();
    for input in COMPILER {
        if root.join(input).is_dir() {
            lean_files(root, input, &mut files);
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

/// The `.lean` files under the directory `dir` of `root`, at any depth.
fn lean_files(root: &Path, dir: &str, out: &mut Vec<String>) {
    let entries = std::fs::read_dir(root.join(dir)).unwrap_or_else(|e| panic!("{dir}: {e}"));
    for entry in entries {
        let name = entry.unwrap().file_name().into_string().unwrap();
        let path = format!("{dir}/{name}");
        if root.join(&path).is_dir() {
            lean_files(root, &path, out);
        } else if name.ends_with(".lean") {
            out.push(path);
        }
    }
}
