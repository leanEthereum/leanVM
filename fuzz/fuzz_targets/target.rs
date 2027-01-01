//! One libFuzzer binary for every target: `LEANVM_FUZZ_TARGET` names the one it runs.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static NAME: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let name = NAME.get_or_init(|| {
        // The pool's size from `LEANVM_NUM_THREADS`, as a campaign's worker sets it, before the first case starts it.
        fuzz::pick::init();
        std::env::var("LEANVM_FUZZ_TARGET").expect("LEANVM_FUZZ_TARGET names a target")
    });
    fuzz::libfuzzer_case(name, data)
});
