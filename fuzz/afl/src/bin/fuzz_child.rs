//! The AFL++ harness of the `child` target. Setup runs before `fuzz!`, so the fork server forks after it.

fn main() {
    let target = leanvm_fuzz::Target::Child;
    let codec = leanvm_fuzz::codec::from_env(target);
    let state = leanvm_fuzz::setup(target);
    afl::fuzz!(|data: &[u8]| {
        leanvm_fuzz::targets::child::run(state, codec, data);
    });
}
