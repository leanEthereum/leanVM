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

fn main() {
    let Some(build) = proved_build::Build::new("proved_sphincs_asm") else {
        return;
    };
    let arch = build.arch();
    let [asm, wrapper, xmss_wrapper] = build.pinned(
        "../../formal/Bridge/rustc",
        [
            &format!("asm/signatures-{arch}.s"),
            &format!("asm/wrapper-{arch}.s"),
            &format!("asm/xmss-wrapper-{arch}.s"),
        ],
    );
    let object = build.assemble(&asm, "proved_sphincs_asm.o");
    let wrapper_object = build.assemble(&wrapper, "proved_sphincs_wrapper.o");
    let xmss_wrapper_object = build.assemble(&xmss_wrapper, "proved_xmss_wrapper.o");

    build.objcopy(
        &object,
        &[
            "--redefine-sym=sphincs_verify=__leanvm_proved_sphincs_verify",
            "--redefine-sym=xmss_verify=__leanvm_proved_xmss_verify",
        ],
    );
    // Every other symbol becomes local.
    build.objcopy(
        &object,
        &[
            "--keep-global-symbol=__leanvm_proved_sphincs_verify",
            "--keep-global-symbol=__leanvm_proved_xmss_verify",
            "--set-symbol-visibility=__leanvm_proved_sphincs_verify=hidden",
            "--set-symbol-visibility=__leanvm_proved_xmss_verify=hidden",
        ],
    );
    build.objcopy(
        &wrapper_object,
        &[
            "--redefine-sym=sphincs_verify=__leanvm_proved_sphincs_verify",
            "--redefine-sym=sphincs_verify_bool=__leanvm_proved_sphincs_verify_bool",
            "--redefine-sym=sphincs_verify_checked=__leanvm_proved_sphincs_verify_checked",
        ],
    );
    build.objcopy(
        &wrapper_object,
        &[
            "--keep-global-symbol=__leanvm_proved_sphincs_verify_bool",
            "--keep-global-symbol=__leanvm_proved_sphincs_verify_checked",
            "--set-symbol-visibility=__leanvm_proved_sphincs_verify_bool=hidden",
            "--set-symbol-visibility=__leanvm_proved_sphincs_verify_checked=hidden",
        ],
    );
    build.objcopy(
        &xmss_wrapper_object,
        &[
            "--redefine-sym=xmss_verify=__leanvm_proved_xmss_verify",
            "--redefine-sym=xmss_verify_bool=__leanvm_proved_xmss_verify_bool",
            "--redefine-sym=xmss_verify_checked=__leanvm_proved_xmss_verify_checked",
        ],
    );
    build.objcopy(
        &xmss_wrapper_object,
        &[
            "--keep-global-symbol=__leanvm_proved_xmss_verify_bool",
            "--keep-global-symbol=__leanvm_proved_xmss_verify_checked",
            "--set-symbol-visibility=__leanvm_proved_xmss_verify_bool=hidden",
            "--set-symbol-visibility=__leanvm_proved_xmss_verify_checked=hidden",
        ],
    );

    build.archive(
        "proved_sphincs",
        &[&object, &wrapper_object, &xmss_wrapper_object],
    );
}
