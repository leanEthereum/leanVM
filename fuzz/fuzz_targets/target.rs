//! One libFuzzer binary for every target: `LEANVM_FUZZ_TARGET` names the one it runs.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    static NAME: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    let name = NAME.get_or_init(|| std::env::var("LEANVM_FUZZ_TARGET").expect("LEANVM_FUZZ_TARGET names a target"));
    fuzz::libfuzzer_case(name, data)
});
