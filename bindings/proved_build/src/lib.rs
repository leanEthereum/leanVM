//! What the build scripts of `proved-sphincs` and `proved-vm` share: on Linux `x86_64` and
//! `aarch64`, check the pinned assembly against its `SHA256SUMS`, assemble it, rename and localize
//! its symbols, and archive the objects for the crate to link.
//!
//! Every step panics with the failed command or file: a build script has no other way to fail.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

mod sha256;

/// A build script's run on a target that links the proved assembly.
#[derive(Debug)]
pub struct Build {
    cfg: &'static str,
    arch: String,
    clang: String,
    objcopy: String,
    ar: String,
    out_dir: PathBuf,
}

impl Build {
    /// The build of the crate whose assembly sets `cfg(<cfg>)`, or `None` outside 64-bit
    /// little-endian Linux on `x86_64` or `aarch64`.
    ///
    /// # Panics
    ///
    /// Panics when no `llvm-objcopy` with `--set-symbol-visibility` is found.
    #[must_use]
    pub fn new(cfg: &'static str) -> Option<Self> {
        println!("cargo:rustc-check-cfg=cfg({cfg})");
        println!("cargo:rerun-if-changed=build.rs");
        println!("cargo:rerun-if-env-changed=CLANG");
        println!("cargo:rerun-if-env-changed=LLVM_OBJCOPY");
        println!("cargo:rerun-if-env-changed=LLVM_AR");

        let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
        if env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("linux")
            || env::var("CARGO_CFG_TARGET_POINTER_WIDTH").as_deref() != Ok("64")
            || env::var("CARGO_CFG_TARGET_ENDIAN").as_deref() != Ok("little")
            || !matches!(arch.as_str(), "x86_64" | "aarch64")
        {
            return None;
        }
        let objcopy = find_llvm_tool("LLVM_OBJCOPY", "llvm-objcopy");
        require_symbol_visibility(&objcopy);
        Some(Self {
            cfg,
            arch,
            clang: env::var("CLANG").unwrap_or_else(|_| "clang".to_owned()),
            objcopy,
            ar: find_llvm_tool_or("LLVM_AR", "llvm-ar", "ar"),
            out_dir: PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR")),
        })
    }

    /// The target's architecture as the pinned files name it: `x86_64` or `aarch64`.
    #[must_use]
    pub fn arch(&self) -> &str {
        &self.arch
    }

    /// The pinned files `rels` of the directory `rustc_dir`, itself relative to the crate: the
    /// committed ones, or what `build.sh` there writes when one is absent. Either way each is the
    /// file its `SHA256SUMS` pins.
    ///
    /// # Panics
    ///
    /// Panics when a file is absent and `build.sh` fails, or when a file's hash is not the pinned
    /// one.
    #[must_use]
    pub fn pinned<const N: usize>(&self, rustc_dir: &str, rels: [&str; N]) -> [PathBuf; N] {
        let manifest_dir = env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR");
        let rustc_dir = Path::new(&manifest_dir).join(rustc_dir);
        let sums = rustc_dir.join("SHA256SUMS");
        let build_sh = rustc_dir.join("build.sh");
        let toolchain = rustc_dir.join("rust-toolchain.toml");
        let paths = rels.map(|rel| rustc_dir.join(rel));
        for path in [&sums, &build_sh, &toolchain].into_iter().chain(&paths) {
            println!("cargo:rerun-if-changed={}", path.display());
        }
        if let Some(absent) = paths.iter().find(|path| !path.exists()) {
            let generated = Command::new("bash").arg(&build_sh).status();
            assert!(
                matches!(generated, Ok(status) if status.success()),
                "{} is absent and {} failed ({generated:?}). Install the rustup toolchain of {} \
                 with the targets that script names.",
                absent.display(),
                build_sh.display(),
                toolchain.display(),
            );
        }
        for (rel, path) in rels.iter().zip(&paths) {
            sha256::verify(&sums, rel, path);
        }
        paths
    }

    /// Assembles `asm` into the object `name` of the build's output directory.
    ///
    /// # Panics
    ///
    /// Panics when clang fails.
    #[must_use]
    pub fn assemble(&self, asm: &Path, name: &str) -> PathBuf {
        let object = self.out_dir.join(name);
        let mut clang = Command::new(&self.clang);
        clang.arg(format!("--target={}-unknown-linux-musl", self.arch));
        if self.arch == "x86_64" {
            // Emit R_X86_64_GOTPCREL instead of GOTPCRELX so lld never rewrites proved GOT
            // loads/calls into `lea` or `addr32 call`. GNU ld.bfd can still relax
            // R_X86_64_GOTPCREL on local or hidden symbols in both executables and `-shared` links
            // unless `-Wl,--no-relax` is passed at link time.
            clang.arg("-Wa,-mrelax-relocations=no");
        }
        run(clang.arg("-c").arg(asm).arg("-o").arg(&object));
        object
    }

    /// Runs `llvm-objcopy` with `args` on `object`, in place.
    ///
    /// # Panics
    ///
    /// Panics when it fails.
    pub fn objcopy(&self, object: &Path, args: &[&str]) {
        run(Command::new(&self.objcopy).args(args).arg(object));
    }

    /// Archives `objects` as `lib<lib>.a`, links it into the crate and sets the crate's `cfg`.
    ///
    /// # Panics
    ///
    /// Panics when the archiver fails.
    pub fn archive(&self, lib: &str, objects: &[&Path]) {
        let archive = self.out_dir.join(format!("lib{lib}.a"));
        let _ = fs::remove_file(&archive);
        run(Command::new(&self.ar)
            .arg("rcs")
            .arg(&archive)
            .args(objects));
        println!("cargo:rustc-cfg={}", self.cfg);
        println!("cargo:rustc-link-search=native={}", self.out_dir.display());
        println!("cargo:rustc-link-lib=static={lib}");
    }
}

fn run(cmd: &mut Command) {
    let status = cmd
        .status()
        .unwrap_or_else(|err| panic!("failed to run {cmd:?}: {err}"));
    assert!(status.success(), "{cmd:?} failed: {status}");
}

fn find_llvm_tool(env_name: &str, tool: &str) -> String {
    if let Ok(path) = env::var(env_name) {
        if !path.is_empty() {
            return path;
        }
    }
    if let Some(path) = rustc_llvm_bin(tool) {
        return path.to_string_lossy().into_owned();
    }
    if Command::new(tool).arg("--version").output().is_ok() {
        return tool.to_owned();
    }
    panic!(
        "{tool} not found: add the llvm-tools component to the Rust toolchain \
         (`rustup component add llvm-tools`), put {tool} on PATH, or set {env_name}"
    );
}

/// Panics unless `objcopy` has `--set-symbol-visibility`, which `llvm-objcopy` gained in LLVM 19:
/// an older one would fail later, after assembling, with a less clear message.
fn require_symbol_visibility(objcopy: &str) {
    let help = Command::new(objcopy)
        .arg("--help")
        .output()
        .unwrap_or_else(|err| panic!("failed to run {objcopy} --help: {err}"));
    assert!(
        String::from_utf8_lossy(&help.stdout).contains("--set-symbol-visibility"),
        "{objcopy} lacks --set-symbol-visibility: use llvm-objcopy from LLVM 19 or later, such as \
         the Rust toolchain's llvm-tools component (`rustup component add llvm-tools`), or set \
         LLVM_OBJCOPY"
    );
}

fn find_llvm_tool_or(env_name: &str, tool: &str, fallback: &str) -> String {
    if let Ok(path) = env::var(env_name) {
        if !path.is_empty() {
            return path;
        }
    }
    if let Some(path) = rustc_llvm_bin(tool) {
        return path.to_string_lossy().into_owned();
    }
    if Command::new(tool).arg("--version").output().is_ok() {
        tool.to_owned()
    } else {
        fallback.to_owned()
    }
}

fn rustc_llvm_bin(tool: &str) -> Option<PathBuf> {
    let rustc = env::var("RUSTC").unwrap_or_else(|_| "rustc".to_owned());
    let sysroot_out = Command::new(&rustc)
        .args(["--print", "sysroot"])
        .output()
        .ok()?;
    if !sysroot_out.status.success() {
        return None;
    }
    let sysroot = String::from_utf8(sysroot_out.stdout)
        .ok()?
        .trim()
        .to_owned();
    let vv_out = Command::new(&rustc).arg("-vV").output().ok()?;
    if !vv_out.status.success() {
        return None;
    }
    let vv = String::from_utf8(vv_out.stdout).ok()?;
    let host = vv
        .lines()
        .find_map(|line| line.strip_prefix("host: "))?
        .trim();
    let candidate = PathBuf::from(sysroot)
        .join("lib/rustlib")
        .join(host)
        .join("bin")
        .join(tool);
    candidate.is_file().then_some(candidate)
}
