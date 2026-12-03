//! Picking the prover a case proves on: the campaign exercises both trees.

use crate::Source;
pub use experimental_dispatch::ExperimentalProver;
pub use leanvm_core::StableProver;

/// The compat aggregate on the prover `src` picks: `false` stable, `true` experimental.
pub fn aggregate_pick(
    experimental: bool,
    children: &[rec_aggregation::fuzzing::EthereumProof],
    raw_lean_xmss: Vec<(
        lean_xmss::LeanXmssPublicKey,
        lean_xmss::Message,
        lean_xmss::LeanXmssSignature,
    )>,
    raw_lean_sphincs: Vec<(
        lean_sphincs::LeanSphincsPublicKey,
        lean_sphincs::Message,
        lean_sphincs::LeanSphincsSignature,
    )>,
    blobs: &[u64],
    declare: Option<&rec_aggregation::fuzzing::EthereumClaims>,
    log_inv_rate: usize,
) -> Result<rec_aggregation::fuzzing::EthereumProof, rec_aggregation::fuzzing::AggregationError> {
    if experimental {
        rec_aggregation::fuzzing::aggregate_compat::<ExperimentalProver>(
            children,
            raw_lean_xmss,
            raw_lean_sphincs,
            blobs,
            declare,
            log_inv_rate,
        )
    } else {
        rec_aggregation::fuzzing::aggregate_compat::<StableProver>(
            children,
            raw_lean_xmss,
            raw_lean_sphincs,
            blobs,
            declare,
            log_inv_rate,
        )
    }
}

/// The prover this case proves on, as `src` picks it.
pub fn prover(src: &mut Source) -> bool {
    src.prover()
}

/// The experimental prover's tier in this process, as `LEANVM_TIER` names it.
pub fn tier() -> String {
    format!("{:?}", experimental_dispatch::tier())
}

/// The tiers this build runs on this CPU, fastest first: the values `LEANVM_TIER` may take.
pub fn tiers_here() -> Vec<String> {
    experimental_dispatch::__tiers_here()
        .iter()
        .map(|t| format!("{t:?}"))
        .collect()
}

/// What a case's outcome may depend on beside its input, as the environment that reproduces it.
pub fn case_env() -> String {
    let var = |name: &str| std::env::var(name).unwrap_or_default();
    format!(
        "LEANVM_TIER={} LEANVM_NUM_THREADS={}",
        tier(),
        var("LEANVM_NUM_THREADS")
    )
}
