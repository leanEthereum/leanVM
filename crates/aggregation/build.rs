//! The guest the prover loads, `guests/lean_ethereum.compiled`, is the Lean back end's compilation of the Lean guest
//! (`formal/Proofs/lean_vm/LeanVM/Guest/Program/`) at the fixed point on its own size, and it is not committed: this
//! script writes it with `formal/Proofs/lean_vm/scripts/guest-artifact` when a file it is compiled from changed since
//! the last build, or takes the file `LEANVM_GUEST_ARTIFACT` names, written by that script from the same tree. A source
//! package without the Lean tree (the Python sdist, `bindings/python/scripts/complete-sdist.sh`) ships the artefact in
//! `guests/`, and it is taken as is. `unified_guest` checks its digest when it loads it, wherever it is from.
//!
//! Without Lean, the artefact is the one whose digest is committed (`guests/lean_ethereum.digest`), downloaded from the
//! release CI publishes it to (`rust.yml`'s `publish-guest`). So an edit to the guest has no effect without Lean.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

/// What the artefact is compiled from, less the Lean modules (`lean_sources`) and the placeholders, constants of this
/// crate and of those below it: those would run the Lean build at each edit of the Rust, and `unified_guest` refuses an
/// artefact compiled at others.
const INPUTS: &[&str] = &[
    "formal/Proofs/lean_vm/scripts/guest-artifact",
    "formal/Proofs/lean_vm/scripts/guest-export",
    "formal/Proofs/lean_vm/scripts/Cargo.toml",
    "formal/Proofs/lean_vm/scripts/Cargo.lock",
    "formal/Proofs/lean_vm/lakefile.toml",
    "formal/Proofs/lean_vm/lake-manifest.json",
    "formal/Proofs/lean_vm/lean-toolchain",
    "guests/lean_ethereum.compiled",
    "guests/lean_ethereum.digest",
];

/// The source directories of the Lean packages of this repository that the Lean back end is written in.
const LEAN_PACKAGES: &[&str] = &[
    "formal",
    "formal/Proofs/fast",
    "formal/Proofs/common",
    "formal/Proofs/lean_vm",
];

/// Where CI publishes each compiled guest, as `lean_ethereum-<digest>.compiled`.
const PUBLISHED: &str = "https://github.com/leanEthereum/leanVM/releases/download/guest-artifacts";

/// The variables a build script inherits that would retarget the nested cargo build of `guest-export` (a wrapper such
/// as clippy's, another target's flags).
const NESTED_CARGO_UNSET: &[&str] = &[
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
    println!("cargo:rerun-if-env-changed=LEANVM_GUEST_ARTIFACT");
    let artifact = match std::env::var_os("LEANVM_GUEST_ARTIFACT") {
        Some(path) => {
            let path = PathBuf::from(path);
            println!("cargo:rerun-if-changed={}", path.display());
            path
        }
        None if !root.join("formal/Proofs/lean_vm/scripts/guest-artifact").exists() => {
            let path = root.join("guests/lean_ethereum.compiled");
            println!("cargo:rerun-if-changed={}", path.display());
            path
        }
        None => {
            for input in INPUTS {
                println!("cargo:rerun-if-changed={}", root.join(input).display());
            }
            let mut sources = BTreeSet::new();
            lean_sources(
                &root,
                root.join("formal/Proofs/lean_vm/cli/GuestArtifact.lean"),
                &mut sources,
            );
            for source in sources {
                println!("cargo:rerun-if-changed={}", source.display());
            }
            match lean_bin() {
                Some(bin) => write_artifact(&root, bin),
                None => {
                    warn_edited(&root);
                    fetch_artifact(&root)
                }
            }
            root.join("guests/lean_ethereum.compiled")
        }
    };
    let artifact = artifact
        .canonicalize()
        .unwrap_or_else(|e| panic!("the guest's artefact {}: {e}", artifact.display()));
    println!("cargo:rustc-env=LEANVM_GUEST_ARTIFACT_PATH={}", artifact.display());
}

/// Adds to `found` the Lean module `file` and those of [`LEAN_PACKAGES`] it imports.
fn lean_sources(root: &Path, file: PathBuf, found: &mut BTreeSet<PathBuf>) {
    let Ok(text) = std::fs::read_to_string(&file) else {
        return;
    };
    if !found.insert(file) {
        return;
    }
    for line in text.lines().filter(|line| line.contains("import ")) {
        let mut words = line.split_whitespace();
        let Some(module) = words.find(|word| !["public", "meta", "import", "all"].contains(word)) else {
            continue;
        };
        for package in LEAN_PACKAGES {
            lean_sources(root, root.join(package).join(module.replace('.', "/") + ".lean"), found);
        }
    }
}

/// `lake`'s directory: on the `PATH`, else elan's default. None without python3, and on Windows: neither can run
/// `guest-artifact`.
fn lean_bin() -> Option<PathBuf> {
    let runs = |program| {
        let version = Command::new(program).arg("--version").output();
        version.is_ok_and(|o| o.status.success())
    };
    if cfg!(windows) || !runs("python3") {
        return None;
    }
    if runs("lake") {
        return Some(PathBuf::new());
    }
    let elan = std::env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))?;
    elan.join("bin/lake").is_file().then(|| elan.join("bin"))
}

/// Whether `path` holds the artefact of digest `digest`.
fn is_pinned(path: &Path, digest: &str) -> bool {
    let hex = |bytes: [u8; 32]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
    std::fs::read(path).is_ok_and(|bytes| hex(keccak256::hash(&bytes)) == digest)
}

/// Warns that uncommitted edits to the guest have no effect.
fn warn_edited(root: &Path) {
    const GUEST: &str = "formal/Proofs/lean_vm/LeanVM/Guest/Program";
    let git = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(["status", "--porcelain", "--", GUEST])
        .output();
    if git.is_ok_and(|o| !o.stdout.is_empty()) {
        println!("cargo:warning=Lean or python3 is not installed: the edits to {GUEST} have no effect on this build");
    }
}

/// The published artefact of the committed digest, unless `guests/` holds it. It is checked before it takes its name,
/// so a build beside this one reads a whole file.
fn fetch_artifact(root: &Path) {
    let guests = root.join("guests");
    let path = guests.join("lean_ethereum.compiled");
    let digest = std::fs::read_to_string(guests.join("lean_ethereum.digest")).unwrap();
    let digest = digest.trim();
    if is_pinned(&path, digest) {
        return;
    }
    let url = format!("{PUBLISHED}/lean_ethereum-{digest}.compiled");
    let download = guests.join(format!("lean_ethereum.compiled.{}", std::process::id()));
    let curl = Command::new("curl")
        .args(["-fsSL", "--retry", "3", "--connect-timeout", "30", "-o"])
        .arg(&download)
        .arg(&url)
        .output();
    let failure = match curl {
        Err(e) => Some(format!("curl does not run: {e}")),
        Ok(o) if !o.status.success() => Some(String::from_utf8_lossy(&o.stderr).trim().to_string()),
        Ok(_) if !is_pinned(&download, digest) => Some("the file downloaded has another digest".into()),
        // Another build may have put the same file there first.
        Ok(_) => std::fs::rename(&download, &path)
            .err()
            .filter(|_| !is_pinned(&path, digest))
            .map(|e| format!("{}: {e}", path.display())),
    };
    let _ = std::fs::remove_file(&download);
    if let Some(failure) = failure {
        panic!(
            "the compiled guest: Lean or python3 is not installed, guests/lean_ethereum.compiled is not the file of the digest in \
             guests/lean_ethereum.digest, and downloading {url} failed ({failure}). Either install elan \
             (https://github.com/leanprover/elan) and python3, and the build compiles the guest (not on Windows), or \
             set LEANVM_GUEST_ARTIFACT to the absolute path of a guests/lean_ethereum.compiled written from this tree"
        );
    }
}

fn write_artifact(root: &Path, bin: PathBuf) {
    let mut cmd = Command::new(root.join("formal/Proofs/lean_vm/scripts/guest-artifact"));
    for var in NESTED_CARGO_UNSET {
        cmd.env_remove(var);
    }
    if !bin.as_os_str().is_empty() {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let paths = std::iter::once(bin).chain(std::env::split_paths(&path));
        cmd.env("PATH", std::env::join_paths(paths).unwrap());
    }
    // Its progress on stderr: a build script's stdout is cargo's instructions.
    cmd.stdout(std::process::Stdio::from(std::io::stderr()));
    let status = cmd
        .status()
        .unwrap_or_else(|e| panic!("formal/Proofs/lean_vm/scripts/guest-artifact: {e}"));
    assert!(
        status.success(),
        "formal/Proofs/lean_vm/scripts/guest-artifact failed ({status}): the guest does not compile, or its Lean build \
         failed; LEANVM_GUEST_ARTIFACT can name a guests/lean_ethereum.compiled written from this tree instead"
    );
}
