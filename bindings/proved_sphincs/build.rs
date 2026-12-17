//! Build script that verifies, assembles, and localizes the proved leanSPHINCS and leanXMSS
//! assembly on Linux. One object (`signatures-*.s`) holds both verifiers and the functions they
//! share; each scheme's two wrappers are an object of their own.
//!
//! Platform notes for Linux `AArch64` consumers:
//! - `signatures-aarch64.s` does not emit `bti c` landing pads or `GNU_PROPERTY_AARCH64_FEATURE_1_BTI`
//!   notes. Direct `bl` calls from Rust wrappers work; indirect calls under enforced BTI require care.
//! - Statically linked `AArch64` executables whose `.text` exceeds 128 MiB may cause the linker to
//!   insert branch veneers (clobbering `x16`/`x17`). Run `check-linked-elf-arm` (built in
//!   `formal/Proofs/lean_sig_asm`) on final statically linked binaries to verify exact proved bytes.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[allow(clippy::too_many_lines)]
fn main() {
    println!("cargo:rustc-check-cfg=cfg(proved_sphincs_asm)");
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-env-changed=CLANG");
    println!("cargo:rerun-if-env-changed=LLVM_OBJCOPY");
    println!("cargo:rerun-if-env-changed=LLVM_AR");

    let target_os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let target_arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let pointer_width = env::var("CARGO_CFG_TARGET_POINTER_WIDTH").unwrap_or_default();
    let endian = env::var("CARGO_CFG_TARGET_ENDIAN").unwrap_or_default();

    // The proved code is for 64-bit little-endian Linux: any other target keeps the Rust verifier.
    if target_os != "linux" || pointer_width != "64" || endian != "little" {
        return;
    }

    let (asm_rel, wrapper_rel, xmss_wrapper_rel, clang_target) = match target_arch.as_str() {
        "x86_64" => (
            "asm/signatures-x86_64.s",
            "asm/wrapper-x86_64.s",
            "asm/xmss-wrapper-x86_64.s",
            "x86_64-unknown-linux-musl",
        ),
        "aarch64" => (
            "asm/signatures-aarch64.s",
            "asm/wrapper-aarch64.s",
            "asm/xmss-wrapper-aarch64.s",
            "aarch64-unknown-linux-musl",
        ),
        _ => return,
    };

    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR"));
    let rustc_dir = manifest_dir.join("../../formal/Bridge/rustc");
    let sha_path = rustc_dir.join("SHA256SUMS");
    let asm_path = rustc_dir.join(asm_rel);
    let wrapper_path = rustc_dir.join(wrapper_rel);
    let xmss_wrapper_path = rustc_dir.join(xmss_wrapper_rel);
    let build_sh = rustc_dir.join("build.sh");
    let toolchain_path = rustc_dir.join("rust-toolchain.toml");

    println!("cargo:rerun-if-changed={}", sha_path.display());
    println!("cargo:rerun-if-changed={}", asm_path.display());
    println!("cargo:rerun-if-changed={}", wrapper_path.display());
    println!("cargo:rerun-if-changed={}", xmss_wrapper_path.display());
    println!("cargo:rerun-if-changed={}", build_sh.display());
    println!("cargo:rerun-if-changed={}", toolchain_path.display());

    // Hybrid mode: assemble committed `asm/*.s` when present, or generate it on demand via
    // `build.sh` when absent. Either way, `verify_sha256` pins the three files to `SHA256SUMS`.
    if !asm_path.exists() || !wrapper_path.exists() || !xmss_wrapper_path.exists() {
        let generated = Command::new("bash").arg(&build_sh).status();
        assert!(
            matches!(generated, Ok(status) if status.success()),
            "{}, {} or {} is absent and {} failed ({generated:?}). Install the rustup toolchain in \
             {} with targets x86_64-unknown-linux-musl and aarch64-unknown-linux-musl.",
            asm_path.display(),
            wrapper_path.display(),
            xmss_wrapper_path.display(),
            build_sh.display(),
            toolchain_path.display(),
        );
    }

    verify_sha256(&sha_path, asm_rel, &asm_path);
    verify_sha256(&sha_path, wrapper_rel, &wrapper_path);
    verify_sha256(&sha_path, xmss_wrapper_rel, &xmss_wrapper_path);

    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    let obj_path = out_dir.join("proved_sphincs_asm.o");
    let wrapper_obj_path = out_dir.join("proved_sphincs_wrapper.o");
    let xmss_wrapper_obj_path = out_dir.join("proved_xmss_wrapper.o");
    let archive_path = out_dir.join("libproved_sphincs.a");

    let clang = env::var("CLANG").unwrap_or_else(|_| "clang".to_owned());
    let llvm_objcopy = find_llvm_tool("LLVM_OBJCOPY", "llvm-objcopy");
    require_symbol_visibility(&llvm_objcopy);
    let llvm_ar = find_llvm_tool_or("LLVM_AR", "llvm-ar", "ar");

    for (src, obj, desc) in [
        (&asm_path, &obj_path, "assemble proved signatures assembly"),
        (
            &wrapper_path,
            &wrapper_obj_path,
            "assemble proved leanSPHINCS wrapper assembly",
        ),
        (
            &xmss_wrapper_path,
            &xmss_wrapper_obj_path,
            "assemble proved leanXMSS wrapper assembly",
        ),
    ] {
        let mut clang_cmd = Command::new(&clang);
        clang_cmd.arg(format!("--target={clang_target}"));
        if target_arch == "x86_64" {
            // Emit R_X86_64_GOTPCREL instead of GOTPCRELX so lld never rewrites proved GOT
            // loads/calls into `lea` or `addr32 call`. Note: GNU ld.bfd can still relax
            // R_X86_64_GOTPCREL on local or hidden symbols in both executables and `-shared` links
            // unless `-Wl,--no-relax` is passed at link time.
            clang_cmd.arg("-Wa,-mrelax-relocations=no");
        }
        run(clang_cmd.arg("-c").arg(src).arg("-o").arg(obj), desc);
    }

    run(
        Command::new(&llvm_objcopy)
            .arg("--redefine-sym=sphincs_verify=__leanvm_proved_sphincs_verify")
            .arg("--redefine-sym=xmss_verify=__leanvm_proved_xmss_verify")
            .arg(&obj_path),
        "rename entry symbols in proved_sphincs_asm.o",
    );

    run(
        Command::new(&llvm_objcopy)
            .arg("--keep-global-symbol=__leanvm_proved_sphincs_verify")
            .arg("--keep-global-symbol=__leanvm_proved_xmss_verify")
            .arg("--set-symbol-visibility=__leanvm_proved_sphincs_verify=hidden")
            .arg("--set-symbol-visibility=__leanvm_proved_xmss_verify=hidden")
            .arg(&obj_path),
        "localize non-entry symbols in proved_sphincs_asm.o",
    );

    run(
        Command::new(&llvm_objcopy)
            .arg("--redefine-sym=sphincs_verify=__leanvm_proved_sphincs_verify")
            .arg("--redefine-sym=sphincs_verify_bool=__leanvm_proved_sphincs_verify_bool")
            .arg("--redefine-sym=sphincs_verify_checked=__leanvm_proved_sphincs_verify_checked")
            .arg(&wrapper_obj_path),
        "rename entry and callee symbols in proved_sphincs_wrapper.o",
    );

    run(
        Command::new(&llvm_objcopy)
            .arg("--keep-global-symbol=__leanvm_proved_sphincs_verify_bool")
            .arg("--keep-global-symbol=__leanvm_proved_sphincs_verify_checked")
            .arg("--set-symbol-visibility=__leanvm_proved_sphincs_verify_bool=hidden")
            .arg("--set-symbol-visibility=__leanvm_proved_sphincs_verify_checked=hidden")
            .arg(&wrapper_obj_path),
        "hide wrapper entry symbols in proved_sphincs_wrapper.o",
    );

    run(
        Command::new(&llvm_objcopy)
            .arg("--redefine-sym=xmss_verify=__leanvm_proved_xmss_verify")
            .arg("--redefine-sym=xmss_verify_bool=__leanvm_proved_xmss_verify_bool")
            .arg("--redefine-sym=xmss_verify_checked=__leanvm_proved_xmss_verify_checked")
            .arg(&xmss_wrapper_obj_path),
        "rename entry and callee symbols in proved_xmss_wrapper.o",
    );

    run(
        Command::new(&llvm_objcopy)
            .arg("--keep-global-symbol=__leanvm_proved_xmss_verify_bool")
            .arg("--keep-global-symbol=__leanvm_proved_xmss_verify_checked")
            .arg("--set-symbol-visibility=__leanvm_proved_xmss_verify_bool=hidden")
            .arg("--set-symbol-visibility=__leanvm_proved_xmss_verify_checked=hidden")
            .arg(&xmss_wrapper_obj_path),
        "hide wrapper entry symbols in proved_xmss_wrapper.o",
    );

    let _ = fs::remove_file(&archive_path);
    run(
        Command::new(&llvm_ar)
            .arg("rcs")
            .arg(&archive_path)
            .arg(&obj_path)
            .arg(&wrapper_obj_path)
            .arg(&xmss_wrapper_obj_path),
        "archive libproved_sphincs.a",
    );

    println!("cargo:rustc-cfg=proved_sphincs_asm");
    println!("cargo:rustc-link-search=native={}", out_dir.display());
    println!("cargo:rustc-link-lib=static=proved_sphincs");
}

fn run(cmd: &mut Command, what: &str) {
    let status = cmd
        .status()
        .unwrap_or_else(|err| panic!("failed to {what} ({cmd:?}): {err}"));
    assert!(status.success(), "failed to {what} ({cmd:?}): {status}");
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

fn verify_sha256(sha_path: &Path, asm_rel: &str, asm_path: &Path) {
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        "internal SHA-256 self-test failed"
    );

    let sums = fs::read_to_string(sha_path)
        .unwrap_or_else(|err| panic!("cannot read {}: {err}", sha_path.display()));
    let expected = sums
        .lines()
        .find_map(|line| {
            let mut parts = line.split_whitespace();
            let digest = parts.next()?;
            let file = parts.next()?;
            (file == asm_rel).then_some(digest)
        })
        .unwrap_or_else(|| panic!("{asm_rel} missing from {}", sha_path.display()));

    let asm_bytes = fs::read(asm_path)
        .unwrap_or_else(|err| panic!("cannot read {}: {err}", asm_path.display()));
    let actual = sha256_hex(&asm_bytes);
    assert_eq!(
        actual,
        expected,
        "SHA-256 mismatch for {}: expected {expected}, got {actual}",
        asm_path.display()
    );
}

#[allow(clippy::many_single_char_names, clippy::too_many_lines)]
fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a_2f98,
        0x7137_4491,
        0xb5c0_fbcf,
        0xe9b5_dba5,
        0x3956_c25b,
        0x59f1_11f1,
        0x923f_82a4,
        0xab1c_5ed5,
        0xd807_aa98,
        0x1283_5b01,
        0x2431_85be,
        0x550c_7dc3,
        0x72be_5d74,
        0x80de_b1fe,
        0x9bdc_06a7,
        0xc19b_f174,
        0xe49b_69c1,
        0xefbe_4786,
        0x0fc1_9dc6,
        0x240c_a1cc,
        0x2de9_2c6f,
        0x4a74_84aa,
        0x5cb0_a9dc,
        0x76f9_88da,
        0x983e_5152,
        0xa831_c66d,
        0xb003_27c8,
        0xbf59_7fc7,
        0xc6e0_0bf3,
        0xd5a7_9147,
        0x06ca_6351,
        0x1429_2967,
        0x27b7_0a85,
        0x2e1b_2138,
        0x4d2c_6dfc,
        0x5338_0d13,
        0x650a_7354,
        0x766a_0abb,
        0x81c2_c92e,
        0x9272_2c85,
        0xa2bf_e8a1,
        0xa81a_664b,
        0xc24b_8b70,
        0xc76c_51a3,
        0xd192_e819,
        0xd699_0624,
        0xf40e_3585,
        0x106a_a070,
        0x19a4_c116,
        0x1e37_6c08,
        0x2748_774c,
        0x34b0_bcb5,
        0x391c_0cb3,
        0x4ed8_aa4a,
        0x5b9c_ca4f,
        0x682e_6ff3,
        0x748f_82ee,
        0x78a5_636f,
        0x84c8_7814,
        0x8cc7_0208,
        0x90be_fffa,
        0xa450_6ceb,
        0xbef9_a3f7,
        0xc671_78f2,
    ];

    let mut state: [u32; 8] = [
        0x6a09_e667,
        0xbb67_ae85,
        0x3c6e_f372,
        0xa54f_f53a,
        0x510e_527f,
        0x9b05_688c,
        0x1f83_d9ab,
        0x5be0_cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity((data.len() + 9 + 63) & !63);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (i, &chunk) in block.as_chunks::<4>().0.iter().enumerate() {
            w[i] = u32::from_be_bytes(chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }

        for (s, delta) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *s = s.wrapping_add(delta);
        }
    }

    let mut out = String::with_capacity(64);
    for word in state {
        use std::fmt::Write;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}
