//! Standalone batch Keccak proving with the GKR protocol, isolated from the VM: witness, commitment, reduction and
//! opening of `n` random permutations, then the proof's verification.
//!
//! ```text
//! BENCH_REPEAT=3 BENCH_COOLDOWN=2 KECCAK_N_LOG=18 cargo bench -p stable_keccak_gkr --bench hash_batch
//! ```
//!
//! `KECCAK_DEPTH` sets the rounds between two committed states (a divisor of 24).
//! `BENCH_TRACING=1` prints the final pass's span tree (`RUST_LOG` adjusts it).

extern crate stable_keccak_gkr as keccak_gkr;
use bench_harness::{Plan, env_usize};
use isa::pretty_integer;
use keccak_gkr::{OutputClaim, Shape, Witness, commit_states};
use primitives::field::{F64, F128Unreduced};
use primitives::hash::STATE_LANES;
use primitives::multilinear::eq_table;
use primitives::transcript::ProverState;
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::MIN_LOG_INV_RATE;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

const LABEL: &[u8] = b"keccak-gkr-batch";

fn main() {
    bench_harness::init_tracing_from_env();
    let n = 1usize << env_usize("KECCAK_N_LOG", 13);
    let shape = Shape::new(n, env_usize("KECCAK_DEPTH", 12));
    let log_inv_rate = MIN_LOG_INV_RATE;
    let plan = Plan::from_env();
    let mut rng = StdRng::seed_from_u64(0x9E37_79B9_7F4A_7C15 ^ n as u64);
    let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| rng.random()).collect();

    let (proof, prove) = plan.warm_then_measure(|final_pass| {
        let _quiet = (!final_pass).then(bench_harness::suppress_tracing);
        let _span = tracing::info_span!("Keccak GKR prove", n).entered();
        let mut committed = vec![F64(0); 1 << shape.stack_log()];
        let witness = tracing::info_span!("Witness").in_scope(|| {
            let states = &mut committed[..shape.slots() * shape.n()];
            commit_states(shape, &inputs, states);
            Witness::from_committed(shape, n, states)
        });
        // The transcript `verifier::verify_keccak_batch` reads: the label, then the shape and the rate.
        let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
        let statement = [shape.n_log(), shape.depth(), log_inv_rate, 0].map(|w| w as u64);
        let mut ps = ProverState::new(iv, statement);
        let commitment = pcs::commit(&mut ps, &committed, shape.stack_log(), log_inv_rate);
        let output = tracing::info_span!("Output claim").in_scope(|| output_claim(&mut ps, shape, &inputs));
        // The output is not committed: a claim on it is bound in the transcript, as the VM's memory bus does.
        ps.add_scalars(&output.lanes);
        let openings = witness.prove(&mut ps, &committed, &output);
        let ring = openings.into_pcs_claims(0);
        pcs::open(&mut ps, commitment, committed, &[], &ring);
        ps.into_proof()
    });

    let iv = primitives::hash::hash(LABEL);
    let (_, verify) = Plan::new(plan.repeat, 0).measure_quiet(|_| {
        verifier::verify_keccak_batch(&iv, shape.n_log(), shape.depth(), log_inv_rate, &proof)
            .expect("the batch proof verifies");
    });

    let permutations = shape.n();
    let prove_s = prove.mean();
    println!(
        "\nKeccak GKR batch proving, {} permutations, a state committed every {} rounds",
        pretty_integer(permutations),
        shape.depth()
    );
    println!(
        "  {:<32}: {:>8.1} ms{}",
        "prove (witness included)",
        prove_s * 1e3,
        prove.spread()
    );
    println!("  {:<32}: {:>8.1} ms", "verify", verify.mean() * 1e3);
    println!(
        "  {:<32}: {:>14} permutations/s{}",
        "throughput",
        pretty_integer((permutations as f64 / prove_s).round() as u64),
        prove.spread()
    );
    let proof_bytes = proof.to_bytes().len();
    let merkle_bytes = proof_bytes - 16 * proof.stream.len();
    println!(
        "  {:<32}: {:>11.1} KiB  ({} scalars, {:.1} KiB of Merkle openings)",
        "proof size",
        proof_bytes as f64 / 1024.0,
        proof.stream.len(),
        merkle_bytes as f64 / 1024.0
    );
}

/// The true claim on the batch of `inputs`, padded with all-zero inputs, at the instance drawn after its grind: the
/// point pins the committed middle states, a multilinear identity of degree `n_log` in it.
fn output_claim(ps: &mut ProverState, shape: Shape, inputs: &[[u64; STATE_LANES]]) -> OutputClaim {
    ps.grind(fiat_shamir::grinding_bits(shape.n_log() as u128));
    let instance = ps.sample_vec(shape.n_log());
    let permute = |mut state: [u64; STATE_LANES]| {
        primitives::hash::keccak_f(&mut state);
        state
    };
    let padding = permute([0; STATE_LANES]);
    let eq = eq_table(&instance);
    let lanes = parallel::fold_reduce(
        shape.n(),
        || [F128Unreduced::ZERO; verifier::layout::KECCAK_OUTPUT_LANES],
        |acc, i| {
            let output = inputs.get(i).map_or(padding, |&x| permute(x));
            for (acc, word) in acc.iter_mut().zip(output) {
                *acc ^= eq[i].mul_base_unreduced(F64(word));
            }
            acc[STATE_LANES] ^= eq[i].mul_base_unreduced(F64(output[2] & 0xffff_ffff));
        },
        |mut a, b| {
            for (a, b) in a.iter_mut().zip(b) {
                *a ^= b;
            }
            a
        },
    );
    OutputClaim {
        instance,
        lanes: lanes.map(F128Unreduced::reduce),
    }
}
