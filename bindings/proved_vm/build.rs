//! Build script that verifies, assembles, and localizes the proved leanVM verifier assembly on Linux.
//!
//! Platform notes for Linux `AArch64` consumers:
//! - `vm-aarch64.s` does not emit `bti c` landing pads or `GNU_PROPERTY_AARCH64_FEATURE_1_BTI` notes.
//!   Direct `bl` calls from Rust work; indirect calls under enforced BTI require care.
//! - Statically linked `AArch64` executables whose `.text` exceeds 128 MiB may cause the linker to
//!   insert branch veneers (clobbering `x16`/`x17`). Run `check-linked-elf-vm-arm` (built in
//!   `formal/Proofs/lean_vm_asm`) on final statically linked binaries to verify exact proved bytes.

fn main() {
    let Some(build) = proved_build::Build::new("proved_vm_asm") else {
        return;
    };
    let [asm] = build.pinned(
        "../../formal/Bridge/rustc_vm",
        [&format!("vm/asm/vm-{}.s", build.arch())],
    );
    let object = build.assemble(&asm, "proved_vm_asm.o");

    // Give the VM's local memory routines distinct ELF names so the checker does not pick the
    // signature verifier's private `memcpy` and `memset` from the same binary.
    build.objcopy(
        &object,
        &[
            "--redefine-sym=leanvm_verify=__leanvm_proved_vm_verify",
            "--redefine-sym=memcpy=__leanvm_proved_vm_memcpy",
            "--redefine-sym=memset=__leanvm_proved_vm_memset",
        ],
    );
    // Every other symbol, the object's own `memcpy` and `memset` among them, becomes local.
    build.objcopy(
        &object,
        &[
            "--keep-global-symbol=__leanvm_proved_vm_verify",
            "--set-symbol-visibility=__leanvm_proved_vm_verify=hidden",
        ],
    );

    build.archive("proved_vm", &[&object]);
}
