//! The guest the prover loads, `guests/lean_ethereum.compiled`, is the guest `guests/lean_ethereum.py` compiled at the
//! fixed point on its own size, and it is not committed: this script writes it with
//! `formal/lean_vm/scripts/guest-artifact` when a file it is compiled from changed since the last build, or takes the
//! file `LEANVM_GUEST_ARTIFACT` names, written by that script from the same tree: an artefact whose `compiler` line is
//! not the digest of this tree's compiler ([`inputs::compiler_digest`]) is refused. A source package without
//! `formal/` (the Python sdist, `bindings/python/scripts/complete-sdist.sh`) ships the artefact in `guests/`, and it is
//! taken as is.

mod inputs;

use std::io::BufRead;
use std::path::{Path, PathBuf};
use std::process::Command;

/// What the artefact is compiled from besides its compiler ([`inputs::COMPILER`]): the guest, the placeholders (this
/// crate's sources), their export (`guest-export --placeholders`) and the script that drives both.
const SOURCES: &[&str] = &[
    "guests/lean_ethereum.py",
    "crates/aggregation/src",
    "formal/lean_vm/scripts/guest-artifact",
    "formal/lean_vm/scripts/guest-export/src",
    "formal/lean_vm/scripts/guest-export/build.rs",
    "formal/lean_vm/scripts/guest-export/Cargo.toml",
    "formal/lean_vm/scripts/Cargo.toml",
];

/// The variables a build script inherits that would retarget the nested cargo builds of the script (a wrapper such as
/// clippy's, another target's flags or target directory).
const NESTED_CARGO_UNSET: &[&str] = &[
    "CARGO_TARGET_DIR",
    "CARGO_BUILD_TARGET",
    "CARGO_ENCODED_RUSTFLAGS",
    "RUSTFLAGS",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "CLIPPY_ARGS",
    "CARGO_MAKEFLAGS",
    "MAKEFLAGS",
    "MFLAGS",
];

fn main() {
    let root = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../..");
    let repo = root.join("formal/lean_vm/scripts/guest-artifact").exists();
    println!("cargo:rerun-if-env-changed=LEANVM_GUEST_ARTIFACT");
    let artifact = match std::env::var_os("LEANVM_GUEST_ARTIFACT") {
        Some(path) => PathBuf::from(path),
        None if !repo => root.join("guests/lean_ethereum.compiled"),
        None => {
            for input in SOURCES {
                println!("cargo:rerun-if-changed={}", root.join(input).display());
            }
            write_artifact(&root);
            root.join("guests/lean_ethereum.compiled")
        }
    };
    println!("cargo:rerun-if-changed={}", artifact.display());
    if repo {
        for input in inputs::COMPILER {
            println!("cargo:rerun-if-changed={}", root.join(input).display());
        }
        check_compiler(&root, &artifact);
    }
    let artifact = artifact
        .canonicalize()
        .unwrap_or_else(|e| panic!("the guest's artefact {}: {e}", artifact.display()));
    println!("cargo:rustc-env=LEANVM_GUEST_ARTIFACT_PATH={}", artifact.display());
}

fn write_artifact(root: &Path) {
    let mut cmd = Command::new(root.join("formal/lean_vm/scripts/guest-artifact"));
    for var in NESTED_CARGO_UNSET {
        cmd.env_remove(var);
    }
    // Its progress on stderr: a build script's stdout is cargo's instructions.
    cmd.stdout(std::process::Stdio::from(std::io::stderr()));
    let status = cmd
        .status()
        .unwrap_or_else(|e| panic!("formal/lean_vm/scripts/guest-artifact: {e}"));
    assert!(
        status.success(),
        "formal/lean_vm/scripts/guest-artifact failed ({status}): the guest does not compile, or its build failed; \
         or set LEANVM_GUEST_ARTIFACT to a guests/lean_ethereum.compiled that script wrote from this tree"
    );
}

/// Refuses an artefact another compiler wrote: its `compiler` line is not the digest of this tree's.
fn check_compiler(root: &Path, artifact: &Path) {
    let file =
        std::fs::File::open(artifact).unwrap_or_else(|e| panic!("the guest's artefact {}: {e}", artifact.display()));
    let first = std::io::BufReader::new(file)
        .lines()
        .next()
        .and_then(Result::ok)
        .unwrap_or_default();
    let ours = inputs::compiler_digest(root);
    assert!(
        first.strip_prefix("compiler ") == Some(ours.as_str()),
        "the guest's artefact {} was not compiled by this tree's compiler (its `compiler` line is not \
         `compiler {ours}`, crates/aggregation/inputs.rs): write it with formal/lean_vm/scripts/guest-artifact",
        artifact.display()
    );
}
