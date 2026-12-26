//! The prover as the shared crates (`aggregation`, `lean_pcs`, `lean_vm`) run it, through `dispatch::TieredProver`.

use crate::cpu::{self, from_scalar, to_scalar};
use fiat_shamir_prover::ProverState;
use pcs::merkle::Shake256_320;
use pcs::stack_open::{StackClaim, open_points};
use pcs::whir::{ProverData, commit_oracle};
use primitives::field::{F64, F64x8, F192, F192x8, Prod8, Weights8, dot_base};
use primitives::multilinear::mle_eval_par;
use primitives::{cast_slice, cast_vec};
use verifier::{E, WhirConfig};

/// The prover, as compiled for one set of target features: the build's own, or a CPU tier's (`crates/tiers`).
pub struct BaseProver;

/// Words committed in a Merkle tree of SHAKE256-320, which [`BaseProver::open_shake`] opens.
pub struct ShakeOracle(ProverData<40, Shake256_320>);

/// Rows [`BaseProver::combine_rows`] adds into its accumulators between two reads of them.
const GROUP: usize = 8;

impl BaseProver {
    /// Warm up the thread pool, so that no timed work pays for starting it. Idempotent.
    pub fn init() {
        parallel::init();
    }

    /// Fixes the thread pool's size before it starts; `0` keeps the default. Panics if it is already another.
    pub fn set_num_threads(n: usize) {
        parallel::set_num_threads(n)
    }

    /// Sets whether proofs trade proving time for lower peak memory.
    pub fn set_low_memory(on: bool) {
        pcs::whir::set_low_memory(on)
    }

    /// Prove an execution of `program` on `public_input` at the code rate `2^-log_inv_rate`, or say why there is none.
    /// `witness` names the streams of its `hint_witness` calls, each with one entry per call, in the order they are
    /// popped, and no two with one name.
    pub fn prove(
        program: &isa::Program,
        witness: &[(String, Vec<Vec<E>>)],
        public_input: [E; 2],
        log_inv_rate: usize,
    ) -> Result<(Vec<u8>, isa::Stats), String> {
        let witness: Vec<(String, Vec<Vec<F192>>)> = witness
            .iter()
            .map(|(name, entries)| {
                let entries = entries
                    .iter()
                    .map(|entry| entry.iter().copied().map(from_scalar).collect());
                (name.clone(), entries.collect())
            })
            .collect();
        cpu::prove(program, &witness, public_input.map(from_scalar), log_inv_rate).map_err(|e| e.to_string())
    }

    /// `f(i)` for every `i < n`, on the thread pool. `f` must not dispatch to the pool itself.
    pub fn map_collect<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        parallel::map_collect(n, f)
    }

    /// `Σ_r weights[r] · rows[r]`, over the `weights.len()` rows of `K` words that `rows` holds end to end, for the
    /// deferred claims' batching (`aggregation`). The row count and the row width must be multiples of 8.
    pub fn combine_rows(rows: &[u64], weights: &[E]) -> Vec<E> {
        let width = rows.len() / weights.len();
        assert!(
            width.is_multiple_of(8) && weights.len().is_multiple_of(GROUP),
            "whole groups of whole lanes"
        );
        let rows: &[F64] = cast_slice(rows);
        let weights: Vec<F192> = weights.iter().copied().map(from_scalar).collect();
        let (groups, weights) = (
            rows.chunks(GROUP * width).collect::<Vec<_>>(),
            weights.as_chunks::<GROUP>().0,
        );
        let partial = parallel::fold_reduce(
            groups.len(),
            || vec![Prod8::ZERO; width / 8],
            |acc: &mut Vec<Prod8>, g| {
                let splats = weights[g].map(F192x8::splat);
                for (x, acc) in acc.iter_mut().enumerate() {
                    for (splat, row) in splats.iter().zip(groups[g].chunks(width)) {
                        *acc ^= splat.mul_base_unreduced(F64x8::from_array(&row.as_chunks::<8>().0[x]));
                    }
                }
            },
            |mut a, b| {
                a.iter_mut().zip(b).for_each(|(a, b)| *a ^= b);
                a
            },
        );
        partial
            .into_iter()
            .flat_map(|p| p.reduce_lanes().to_array())
            .map(|x| to_scalar(&x))
            .collect()
    }

    /// Each row's dot product with `weights`, over the rows of `weights.len()` `K` words that `rows` holds end to end.
    /// The row width must be a multiple of 8.
    pub fn dot_rows(rows: &[u64], weights: &[E]) -> Vec<E> {
        assert!(weights.len().is_multiple_of(8), "a row is whole groups of eight words");
        let weights: Vec<F192> = weights.iter().copied().map(from_scalar).collect();
        let packed: Vec<Weights8> = weights.as_chunks::<8>().0.iter().map(Weights8::new).collect();
        let rows: &[F64] = cast_slice(rows);
        let rows: Vec<&[F64]> = rows.chunks(weights.len()).collect();
        parallel::map_collect(rows.len(), |i| to_scalar(&dot_base(&packed, rows[i]).reduce()))
    }

    /// Commits to `words`, `2^n` words of `K`, at the code rate `2^-log_inv_rate`, in a Merkle tree of SHAKE256-320.
    /// Returns the oracle and its root.
    ///
    /// # Panics
    ///
    /// If the number of words is not a power of two, or is too small for the first fold.
    pub fn commit_shake(words: &[u64], log_inv_rate: usize) -> (ShakeOracle, [u8; 40]) {
        assert!(words.len().is_power_of_two(), "2^n words");
        let oracle = commit_oracle(cast_slice(words), words.len().ilog2() as usize, log_inv_rate);
        let root = oracle.root();
        (ShakeOracle(oracle), root)
    }

    /// The value at `point` of the multilinear extension of `words`, at most `2^point.len()` words of `K`, zero past
    /// their end.
    ///
    /// # Panics
    ///
    /// If there are more words.
    pub fn evaluate(words: &[u64], point: &[E]) -> E {
        let point: Vec<F192> = point.iter().copied().map(from_scalar).collect();
        to_scalar(&mle_eval_par(cast_slice(words), &point))
    }

    /// Opens `words`, committed in `oracle`, at both `claims`, each a point and the value there, in one WHIR opening
    /// on `config`. The transcript starts from `seed`, its IV then its public input, and its first challenge batches
    /// the second claim. Returns the proof.
    ///
    /// # Panics
    ///
    /// If a grind finds no nonce below [`fiat_shamir_prover::GRIND_TRIES`].
    pub fn open_shake(
        oracle: ShakeOracle,
        words: Vec<u64>,
        config: &WhirConfig,
        seed: [[u64; 4]; 2],
        claims: [(&[E], E); 2],
    ) -> Vec<u8> {
        let mut ps = ProverState::new(seed[0], seed[1]);
        let epsilon = ps.sample();
        let claims = claims.map(|(point, value)| StackClaim::Point {
            offset: 0,
            low_point: point.iter().copied().map(from_scalar).collect(),
            value: from_scalar(value),
        });
        let scalars = [F192::ONE, epsilon];
        open_points(&mut ps, config, oracle.0, cast_vec(words), &claims, &scalars).expect("a grind finds a nonce");
        ps.into_proof()
    }
}
