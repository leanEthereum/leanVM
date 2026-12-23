//! What the compiled guest is compiled from, and its hash, which `guests/lean_ethereum.digest` pins beside the guest's.
//! A module of `build.rs`, which compares the two, and of `guest-export`, whose `--sources` prints it for
//! `formal/Proofs/lean_vm/scripts/guest-artifact` to write.

use std::collections::BTreeSet;
use std::path::Path;

/// The inputs that are not Lean modules: the toolchain, the revisions of the dependencies and what writes the
/// placeholders. Not the placeholders, constants of this crate and of those below it: `unified_guest` refuses a guest
/// compiled at others.
const INPUTS: &[&str] = &[
    "formal/Proofs/lean_vm/lean-toolchain",
    "formal/Proofs/lean_vm/lake-manifest.json",
    "formal/Proofs/lean_vm/scripts/guest-export/src/export/config.rs",
];

/// The program that compiles the guest, which imports the guest, its language and the Lean back end.
const ROOT_MODULE: &str = "formal/Proofs/lean_vm/cli/GuestArtifact.lean";

/// The source directories of the Lean packages of this repository that it is written in.
const LEAN_PACKAGES: &[&str] = &[
    "formal",
    "formal/Proofs/fast",
    "formal/Proofs/common",
    "formal/Proofs/lean_vm",
];

/// The modules `guest-artifact` generates, which a fresh checkout does not have.
const GENERATED: &str = "formal/Proofs/lean_vm/LeanVM/Guest/Data/";

/// The files the guest is compiled from, relative to the repository `root`.
pub fn files(root: &Path) -> BTreeSet<String> {
    let mut found = INPUTS.iter().map(|input| input.to_string()).collect();
    add_module(root, ROOT_MODULE.into(), &mut found);
    found
}

/// Adds to `found` the Lean module `file` and those of [`LEAN_PACKAGES`] it imports.
fn add_module(root: &Path, file: String, found: &mut BTreeSet<String>) {
    if file.starts_with(GENERATED) || found.contains(&file) {
        return;
    }
    let Ok(text) = std::fs::read_to_string(root.join(&file)) else {
        return;
    };
    found.insert(file);
    for line in text.lines().filter(|line| line.contains("import ")) {
        let mut words = line.split_whitespace();
        let Some(module) = words.find(|word| !["public", "meta", "import", "all"].contains(word)) else {
            continue;
        };
        for package in LEAN_PACKAGES {
            add_module(root, format!("{package}/{}.lean", module.replace('.', "/")), found);
        }
    }
}

/// Keccak-256, in hexadecimal, of the names, lengths and contents of `files`, whatever line endings git checked out.
pub fn hash(root: &Path, files: &BTreeSet<String>) -> String {
    let mut all = Vec::new();
    for file in files {
        let mut bytes = std::fs::read(root.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"));
        bytes.retain(|&b| b != b'\r');
        all.extend(format!("{file} {}\n", bytes.len()).into_bytes());
        all.extend(bytes);
    }
    keccak256::hash(&all).iter().map(|b| format!("{b:02x}")).collect()
}
