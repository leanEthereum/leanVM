//! The guest the prover loads, `guests/lean_ethereum.compiled`, is the Lean back end's compilation of the Lean guest
//! (`formal/Proofs/lean_vm/LeanVM/Guest/Program/`) at the fixed point on its own size, and it is not committed.
//! `guests/lean_ethereum.digest` is: the hash of the compiled guest and that of the sources it is compiled from
//! (`guest_sources.rs`). While the tree's sources have that hash, this script takes the file in `guests/` if it is the
//! pinned one, else downloads it from the release CI publishes it to (`rust.yml`'s `publish-guest`), else compiles it.
//! Once they differ, it compiles the guest and writes both hashes, to commit with the edit. Compiling is
//! `formal/Proofs/lean_vm/scripts/guest-artifact`, which needs Lean.
//!
//! `LEANVM_GUEST_ARTIFACT` names a file to take instead, written by that script from the same tree. A package without
//! the Lean tree (the Python sdist, `bindings/python/scripts/complete-sdist.sh`) ships the pinned file in `guests/`.
//! Whichever it takes, the crate embeds a copy in `OUT_DIR` of the bytes that have the committed hash.

mod guest_sources;

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

/// The script that compiles the guest.
const GUEST_ARTIFACT: &str = "formal/Proofs/lean_vm/scripts/guest-artifact";

/// What that script downloads the first time, Mathlib's build.
const LEAN_DEPENDENCIES: &str = "formal/Proofs/lean_vm/.lake/packages/mathlib/.lake/build";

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
    let started = SystemTime::now();
    let root = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap()).join("../..");
    let digest = root.join("guests/lean_ethereum.digest");
    println!("cargo:rerun-if-env-changed=LEANVM_GUEST_ARTIFACT");
    println!("cargo:rerun-if-changed={}", digest.display());
    let (artifact, guest) = match std::env::var_os("LEANVM_GUEST_ARTIFACT") {
        Some(path) => named_artifact(path.into(), &digest),
        None => tree_artifact(&root, &digest, started),
    };
    println!("cargo:rerun-if-changed={}", artifact.display());
    let embedded = PathBuf::from(std::env::var("OUT_DIR").unwrap()).join("lean_ethereum.compiled");
    std::fs::write(&embedded, guest).unwrap_or_else(|e| panic!("{}: {e}", embedded.display()));
    println!("cargo:rustc-env=LEANVM_GUEST_ARTIFACT_PATH={}", embedded.display());
}

/// The text of the digest file.
fn read_pins(digest: &Path) -> String {
    std::fs::read_to_string(digest).unwrap_or_else(|e| panic!("{}: {e}", digest.display()))
}

/// The hash on the line `name` of a digest file's text.
fn pin<'a>(pins: &'a str, name: &str) -> Option<&'a str> {
    pins.lines().find_map(|line| line.strip_prefix(name)?.strip_prefix(' '))
}

/// The file `LEANVM_GUEST_ARTIFACT` names and its bytes, once they have the hash committed in `digest`.
fn named_artifact(path: PathBuf, digest: &Path) -> (PathBuf, Vec<u8>) {
    let shown = path.display();
    assert!(
        path.is_absolute(),
        "LEANVM_GUEST_ARTIFACT: {shown} is not an absolute path"
    );
    let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("LEANVM_GUEST_ARTIFACT: {shown}: {e}"));
    assert!(
        pin(&read_pins(digest), "guest") == Some(&hash(&bytes)),
        "LEANVM_GUEST_ARTIFACT: {shown} is not the guest pinned by guests/lean_ethereum.digest; after a change to the \
         guest, its compiler or its placeholders, run `{GUEST_ARTIFACT} --digest`, which writes both"
    );
    (path, bytes)
}

/// Leaves in `guests/` the compiled guest of this tree, and gives its path and its bytes.
fn tree_artifact(root: &Path, digest: &Path, started: SystemTime) -> (PathBuf, Vec<u8>) {
    let path = root.join("guests/lean_ethereum.compiled");
    let pins = read_pins(digest);
    let has_lean_tree = root.join(GUEST_ARTIFACT).exists();
    let edited = has_lean_tree && {
        let files = guest_sources::files(root);
        for file in &files {
            println!("cargo:rerun-if-changed={}", root.join(file).display());
        }
        pin(&pins, "sources") != Some(&guest_sources::hash(root, &files))
    };
    let failure = match pin(&pins, "guest") {
        Some(guest) if !edited => match fetch_artifact(&path, guest) {
            Ok(bytes) => return (path, bytes),
            Err(e) => e,
        },
        _ => "its Lean sources changed (guests/lean_ethereum.digest pins others)".into(),
    };
    let Some(bin) = lean_bin().filter(|_| has_lean_tree) else {
        panic!(
            "the compiled guest: {failure}, and compiling it needs `formal/`, elan \
             (https://github.com/leanprover/elan) and python3, not on Windows. LEANVM_GUEST_ARTIFACT can name the \
             absolute path of a guests/lean_ethereum.compiled written from this tree instead"
        )
    };
    let first = !root.join(LEAN_DEPENDENCIES).exists();
    tell(&format!(
        "leanVM: compiling the guest with Lean: {failure}.\n{}",
        if first {
            "The first time takes a few minutes, downloads over 1 GB and writes about 9 GB in formal/."
        } else {
            "This can take a minute."
        }
    ));
    write_artifact(root, bin);
    let written = read_pins(digest);
    if written != pins {
        println!("cargo:warning=the compiled guest or its Lean sources changed: commit guests/lean_ethereum.digest");
    }
    for file in [&path, digest] {
        date_before(file, started);
    }
    let bytes = pin(&written, "guest").and_then(|guest| pinned_bytes(&path, guest));
    let bytes = bytes.unwrap_or_else(|| panic!("{} changed since {GUEST_ARTIFACT} wrote it", path.display()));
    (path, bytes)
}

/// Dates `file` before `time`, the start of this run, if it was written since: cargo runs this script again when a file
/// it reads is newer than its last run's start.
fn date_before(file: &Path, time: SystemTime) {
    let _ = std::fs::File::options().append(true).open(file).and_then(|f| {
        if f.metadata()?.modified()? >= time {
            f.set_modified(time - Duration::from_secs(60))?;
        }
        Ok(())
    });
}

/// Shows `message` in the user's terminal, if there is one: cargo shows a build script's output, warnings included, only
/// once the script ends.
fn tell(message: &str) {
    if let Ok(mut terminal) = std::fs::OpenOptions::new().write(true).open("/dev/tty") {
        // From the start of cargo's progress line, erased.
        let _ = write!(terminal, "\r\x1b[K{message}\n");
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

/// An artifact's digest: its Keccak-256, in hexadecimal.
fn hash(bytes: &[u8]) -> String {
    keccak256::hash(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// The bytes of `path`, if they are the artifact of digest `digest`.
fn pinned_bytes(path: &Path, digest: &str) -> Option<Vec<u8>> {
    std::fs::read(path).ok().filter(|bytes| hash(bytes) == digest)
}

/// Downloads the published guest of digest `digest` to `path`, unless it is there, and gives its bytes. They are checked
/// before the file takes its name, so a build beside this one reads a whole file. The file keeps the date it was
/// published at (`-R`), older than this run, or the next build would run this script again.
fn fetch_artifact(path: &Path, digest: &str) -> Result<Vec<u8>, String> {
    if let Some(bytes) = pinned_bytes(path, digest) {
        return Ok(bytes);
    }
    remove_partial_downloads(path);
    let url = format!("{PUBLISHED}/lean_ethereum-{digest}.compiled");
    let download = path.with_extension(format!("compiled.{}", std::process::id()));
    let curl = Command::new("curl")
        .args([
            "-fsSLR",
            "--retry",
            "3",
            "--connect-timeout",
            "10",
            "--max-time",
            "300",
            "-o",
        ])
        .arg(&download)
        .arg(&url)
        .output();
    let result = match curl {
        Err(e) => Err(format!("curl does not run: {e}")),
        Ok(o) if !o.status.success() => Err(String::from_utf8_lossy(&o.stderr).trim().to_string()),
        Ok(_) => match pinned_bytes(&download, digest) {
            None => Err("the file downloaded has another digest".into()),
            // Another build may have put the same file there first.
            Some(bytes) => match std::fs::rename(&download, path) {
                Err(e) if pinned_bytes(path, digest).is_none() => Err(format!("{}: {e}", path.display())),
                _ => Ok(bytes),
            },
        },
    };
    let _ = std::fs::remove_file(&download);
    result.map_err(|e| format!("downloading {url} failed ({e})"))
}

/// Removes what a build killed while it downloaded to `path` left beside it: older than any download lasts.
fn remove_partial_downloads(path: &Path) {
    let Some(files) = path.parent().and_then(|dir| dir.read_dir().ok()) else {
        return;
    };
    for file in files.flatten() {
        let partial = file
            .file_name()
            .to_string_lossy()
            .starts_with("lean_ethereum.compiled.");
        let modified = file.metadata().and_then(|m| m.modified()).ok();
        let age = modified.and_then(|m| m.elapsed().ok()).unwrap_or_default();
        if partial && age > Duration::from_secs(3600) {
            let _ = std::fs::remove_file(file.path());
        }
    }
}

/// Compiles the guest and writes it and its hashes into `guests/`, with `lake` in `bin`.
fn write_artifact(root: &Path, bin: PathBuf) {
    let mut cmd = Command::new(root.join(GUEST_ARTIFACT));
    cmd.arg("--digest");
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
    let status = cmd.status().unwrap_or_else(|e| panic!("{GUEST_ARTIFACT}: {e}"));
    assert!(
        status.success(),
        "{GUEST_ARTIFACT} failed ({status}): the guest does not compile, or its Lean build \
         failed; LEANVM_GUEST_ARTIFACT can name a guests/lean_ethereum.compiled written from this tree instead"
    );
}
