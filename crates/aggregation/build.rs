//! The guest the prover loads, `guests/lean_ethereum.compiled`, is the Lean back end's compilation of the Lean guest
//! (`formal/Proofs/lean_vm/LeanVM/Guest/Program/`) at the fixed point on its own size, and it is not committed.
//! `guests/lean_ethereum.digest` is: the hash of the compiled guest and that of the sources it is compiled from
//! (`guest_sources.rs`). While the tree's sources have that hash, this script takes the file in `guests/` if it is the
//! pinned one, else downloads it from the release CI publishes it to (`rust.yml`'s `publish-guest`), else compiles it.
//! Once they differ, it compiles the guest and writes both hashes, to commit with the edit. Compiling is
//! `formal/Proofs/lean_vm/scripts/guest-artifact`, which needs Lean.
//!
//! `LEANVM_GUEST_ARTIFACT` names a file to take instead, written by that script from the same tree. A source package
//! without the Lean tree (the Python sdist, `bindings/python/scripts/complete-sdist.sh`) ships the file in `guests/`,
//! and it is taken as is. `unified_guest` checks the hash of the guest it loads, wherever it is from.

mod guest_sources;

use std::path::{Path, PathBuf};
use std::process::Command;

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
            pinned_artifact(&root);
            root.join("guests/lean_ethereum.compiled")
        }
    };
    let artifact = artifact
        .canonicalize()
        .unwrap_or_else(|e| panic!("the guest's artefact {}: {e}", artifact.display()));
    println!("cargo:rustc-env=LEANVM_GUEST_ARTIFACT_PATH={}", artifact.display());
}

/// Leaves in `guests/` the compiled guest of the tree's sources.
fn pinned_artifact(root: &Path) {
    let files = guest_sources::files(root);
    let read = ["guests/lean_ethereum.compiled", "guests/lean_ethereum.digest"];
    for file in files.iter().map(String::as_str).chain(read) {
        println!("cargo:rerun-if-changed={}", root.join(file).display());
    }
    let pins = std::fs::read_to_string(root.join("guests/lean_ethereum.digest")).unwrap_or_default();
    let pin = |name| pins.lines().find_map(|line| line.strip_prefix(name)?.strip_prefix(' '));
    let sources = guest_sources::hash(root, &files);
    let (Some(guest), true) = (pin("guest"), pin("sources") == Some(&sources)) else {
        let bin = lean_bin().unwrap_or_else(|| {
            panic!(
                "the compiled guest: its Lean sources are not those guests/lean_ethereum.digest pins, and {NO_LEAN}. \
                 Undo the edit, or {INSTALL}"
            )
        });
        write_artifact(root, bin, &["--digest"]);
        println!("cargo:warning=the guest's Lean sources changed: commit guests/lean_ethereum.digest with them");
        return;
    };
    let Err(failure) = fetch_artifact(root, guest) else {
        return;
    };
    match lean_bin() {
        Some(bin) => write_artifact(root, bin, &[]),
        None => panic!("the compiled guest: {failure}, and {NO_LEAN}. Connect to the network, or {INSTALL}"),
    }
}

const NO_LEAN: &str = "Lean or python3, which compile it, is not installed";
const INSTALL: &str = "install elan (https://github.com/leanprover/elan) and python3 (not on Windows), or set \
                       LEANVM_GUEST_ARTIFACT to the absolute path of a guests/lean_ethereum.compiled written from this \
                       tree";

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

/// Downloads the published guest of digest `digest`, unless `guests/` holds it. It is checked before it takes its name,
/// so a build beside this one reads a whole file. It keeps the date it was published at (`-R`), older than this run, or
/// the next build would run this script again.
fn fetch_artifact(root: &Path, digest: &str) -> Result<(), String> {
    let guests = root.join("guests");
    let path = guests.join("lean_ethereum.compiled");
    if is_pinned(&path, digest) {
        return Ok(());
    }
    let url = format!("{PUBLISHED}/lean_ethereum-{digest}.compiled");
    let download = guests.join(format!("lean_ethereum.compiled.{}", std::process::id()));
    let curl = Command::new("curl")
        .args(["-fsSLR", "--retry", "3", "--connect-timeout", "10", "-o"])
        .arg(&download)
        .arg(&url)
        .output();
    let result = match curl {
        Err(e) => Err(format!("curl does not run: {e}")),
        Ok(o) if !o.status.success() => Err(String::from_utf8_lossy(&o.stderr).trim().to_string()),
        Ok(_) if !is_pinned(&download, digest) => Err("the file downloaded has another digest".into()),
        // Another build may have put the same file there first.
        Ok(_) => std::fs::rename(&download, &path)
            .or_else(|e| if is_pinned(&path, digest) { Ok(()) } else { Err(e) })
            .map_err(|e| format!("{}: {e}", path.display())),
    };
    let _ = std::fs::remove_file(&download);
    result.map_err(|e| format!("downloading {url} failed ({e})"))
}

/// Compiles the guest into `guests/`, with `lake` in `bin`.
fn write_artifact(root: &Path, bin: PathBuf, args: &[&str]) {
    let mut cmd = Command::new(root.join("formal/Proofs/lean_vm/scripts/guest-artifact"));
    cmd.args(args);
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
