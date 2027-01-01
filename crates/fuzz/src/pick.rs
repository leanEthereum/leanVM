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

/// The variable that passes the campaign's `--tiers` to its workers.
pub const TIERS_ENV: &str = "LEANVM_FUZZ_TIERS";

/// Whether to prove again in the base tier, the build's baseline: always, but in a campaign that has workers in it
/// when this process is not one of them. Those prove their cases in it and now and then again in another tier, which
/// compares the two: the same comparison made from here would repeat theirs, at the base tier's cost, many times a
/// fast tier's.
pub fn recheck_in_base() -> bool {
    let base = name(Tier::base);
    tier() == Tier::base
        || std::env::var(TIERS_ENV)
            .ok()
            .is_none_or(|tiers| !tiers.split(',').any(|t| t == base))
}

/// The tiers to prove again in: those this build runs here but this process's, and but the base tier unless
/// [`recheck_in_base`].
pub fn recheck_tiers() -> Vec<Tier> {
    let (here, base) = (tier(), recheck_in_base());
    tiers_here()
        .into_iter()
        .filter(|&t| t != here && (base || t != Tier::base))
        .collect()
}

/// One of the [`recheck_tiers`], if any.
pub fn other_tier(src: &mut crate::Source) -> Option<Tier> {
    let others = recheck_tiers();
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
    let tiers = std::env::var(TIERS_ENV).map_or(String::new(), |t| format!(" {TIERS_ENV}={t}"));
    format!("LEANVM_TIER={} LEANVM_NUM_THREADS={}{tiers}", name(tier()), threads())
}

/// Sets the thread pool's size from `LEANVM_NUM_THREADS`, before the pool starts, then starts it.
pub fn init() {
    if let Some(n) = std::env::var("LEANVM_NUM_THREADS").ok().and_then(|n| n.parse().ok()) {
        dispatch::TieredProver::set_num_threads(n);
    }
    dispatch::TieredProver::init().expect("the pool starts its threads");
}
