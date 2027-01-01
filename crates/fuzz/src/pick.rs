//! The CPU tier and thread count a case proves with: the environment a finding reproduces in.

use dispatch::Tier;

/// The tier proving runs in, in this process: the one `LEANVM_TIER` names, or the fastest here.
pub fn tier() -> Tier {
    dispatch::tier()
}

/// The tiers this build runs on this CPU, fastest first: the values `LEANVM_TIER` may take.
pub fn tiers_here() -> Vec<Tier> {
    dispatch::__tiers_here()
}

/// A tier this build runs here other than this process's, if any.
pub fn other_tier(src: &mut crate::Source) -> Option<Tier> {
    let here = tier();
    let others: Vec<Tier> = tiers_here().into_iter().filter(|&t| t != here).collect();
    (!others.is_empty()).then(|| *src.pick(&others))
}

/// A tier's `LEANVM_TIER` name.
pub fn name(tier: Tier) -> String {
    format!("{tier:?}")
}

/// The prover's thread count in this process.
pub fn threads() -> usize {
    parallel::num_threads()
}

/// What a case's outcome may depend on beside its input, as the environment that reproduces it.
pub fn case_env() -> String {
    format!("LEANVM_TIER={} LEANVM_NUM_THREADS={}", name(tier()), threads())
}

/// Sets the thread pool's size from `LEANVM_NUM_THREADS`, before the pool starts, then starts it.
pub fn init() {
    if let Some(n) = std::env::var("LEANVM_NUM_THREADS").ok().and_then(|n| n.parse().ok()) {
        dispatch::TieredProver::set_num_threads(n);
    }
    dispatch::TieredProver::init().expect("the pool starts its threads");
}
