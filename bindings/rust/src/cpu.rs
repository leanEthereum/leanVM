//! The load-time check of the x86-64 baseline a prebuilt library is compiled for.

/// Checks, when the library that expands it loads, that the CPU reports the x86-64 features the build enables among
/// AVX2 and PCLMULQDQ (`bindings/.cargo/config.toml`), and otherwise prints why on stderr.
///
/// Code compiled with them can use their instructions anywhere, so on a CPU without them the first call, or the load
/// itself, dies of an illegal instruction: the message says why. It does not abort, since a CPU can run them without
/// reporting them: Rosetta 2 hides AVX2 from CPUID. For the same reason it is left out on macOS, where an x86-64
/// library runs under Rosetta on Apple silicon. It runs as a constructor of the library, before any of its calls, and
/// reads CPUID itself: `is_x86_feature_detected!` answers from the compile-time features when they are enabled.
/// Each library a binding loads (the C library, the Python extension, the Node.js addon) expands it once, so that its
/// own object holds the constructor. A build without these features (a source build for its own CPU) expands to
/// nothing.
#[doc(hidden)]
#[macro_export]
macro_rules! __cpu_baseline_check {
    () => {
        #[cfg(all(
            target_arch = "x86_64",
            not(target_vendor = "apple"),
            any(target_feature = "avx2", target_feature = "pclmulqdq")
        ))]
        const _: () = {
            // CPUID leaf 1 ECX: PCLMULQDQ is bit 1, OSXSAVE bit 27, AVX bit 28; leaf 7 EBX: AVX2 is bit 5; XCR0 bits 1
            // and 2: the operating system saves the SSE and AVX registers.
            fn runs_baseline() -> bool {
                use core::arch::x86_64::{__cpuid, __cpuid_count, _xgetbv};
                let leaf1 = __cpuid(1);
                let pclmulqdq = leaf1.ecx & 1 << 1 != 0;
                let avx2 = leaf1.ecx & 1 << 27 != 0
                    && leaf1.ecx & 1 << 28 != 0
                    // SAFETY: OSXSAVE is set, so XGETBV runs.
                    && unsafe { _xgetbv(0) } & 6 == 6
                    && __cpuid(0).eax >= 7
                    && __cpuid_count(7, 0).ebx & 1 << 5 != 0;
                (!cfg!(target_feature = "pclmulqdq") || pclmulqdq) && (!cfg!(target_feature = "avx2") || avx2)
            }

            extern "C" fn check() {
                if !runs_baseline() {
                    let _ = std::io::Write::write_all(
                        &mut std::io::stderr(),
                        b"lean-pq: this CPU does not report AVX2 or PCLMULQDQ, which this build of lean-pq needs: if \
                          the process dies of an illegal instruction, build lean-pq from source with \
                          RUSTFLAGS=\"-C target-cpu=native\" (bindings/README.md)\n",
                    );
                }
            }

            #[used]
            #[cfg_attr(windows, link_section = ".CRT$XCU")]
            #[cfg_attr(not(windows), link_section = ".init_array")]
            static CHECK: extern "C" fn() = check;
        };
    };
}
