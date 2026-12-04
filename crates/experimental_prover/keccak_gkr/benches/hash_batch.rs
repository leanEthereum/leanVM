//! Standalone batch Keccak proving with the GKR protocol, isolated from the VM: witness, commitment, reduction and
//! opening of `n` random permutations, then the proof's verification.
//!
//! ```text
//! BENCH_REPEAT=3 BENCH_COOLDOWN=2 KECCAK_N_LOG=18 cargo bench -p experimental_keccak_gkr --bench hash_batch
//! ```
//!
//! With `-- --json` it prints, in place of the report, the proving time as Bencher Metric Format, which is what CI
//! compares.
//!
//! `KECCAK_DEPTH` sets the rounds between two committed states (a divisor of 24).
//! `BENCH_TRACING=1` prints the final pass's span tree (`RUST_LOG` adjusts it).

extern crate experimental_keccak_gkr as keccak_gkr;
use std::time::Instant;

use bench_harness::{Metric, Plan, Timing, bencher_json, env_usize};
use isa::pretty_integer;
use keccak_gkr::{OutputClaim, Shape, Witness};
use primitives::field::F64;
use primitives::hash::STATE_LANES;
use primitives::test_rng::Rng;
use primitives::transcript::ProverState;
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
    let mu = shape.stack_log();
    let mut rng = Rng::new(0x9E37_79B9_7F4A_7C15 ^ n as u64);
    let inputs: Vec<[u64; STATE_LANES]> = (0..n).map(|_| std::array::from_fn(|_| rng.next_u64())).collect();
    let config = verifier::derive_config(mu, log_inv_rate).expect("WHIR configuration");

    // Witness, commit, output claim, reduction, opening, whole pass.
    let mut stages: [Timing; 6] = std::array::from_fn(|_| Timing::default());
    let mut warm = true;
    let (proof, _) = plan.warm_then_measure(|final_pass| {
        let _quiet = (!final_pass).then(bench_harness::suppress_tracing);
        let _span = tracing::info_span!("Keccak GKR prove", n).entered();
        let t_pass = Instant::now();
        let t = Instant::now();
        let mut committed = primitives::uninit_vec::<F64>(1 << mu);
        let witness = tracing::info_span!("Witness").in_scope(|| Witness::generate(shape, &inputs, &mut committed));
        // SAFETY: the witness generator writes every word.
        let committed = unsafe { primitives::assume_init_vec(committed) };
        let witness_s = t.elapsed().as_secs_f64();

        // The transcript `verifier::verify_keccak_batch` reads: the label, then the shape and the rate.
        let iv = verifier::Digest(primitives::hash::hash(LABEL)).words();
        let statement = [shape.n_log(), shape.depth(), log_inv_rate, 0].map(|w| w as u64);
        let mut ps = ProverState::new(iv, statement);
        let t = Instant::now();
        let (commitment, prover_data) = pcs::whir::commit(&committed, mu, log_inv_rate);
        ps.add_root(&commitment.root);
        let ood = pcs::ood::ood_sample(&mut ps, &committed, mu);
        let commit_s = t.elapsed().as_secs_f64();

        let t = Instant::now();
        // The instance pins the committed middle states, a multilinear identity of degree `n_log` in it.
        ps.grind(fiat_shamir::grinding_bits(shape.n_log() as u128));
        let instance = ps.sample_vec(shape.n_log());
        let output = tracing::info_span!("Output claim").in_scope(|| OutputClaim::of_inputs(shape, &inputs, instance));
        // The output is not committed: a claim on it is bound in the transcript, as the VM's memory bus does.
        ps.add_scalars(&output.lanes);
        let output_s = t.elapsed().as_secs_f64();

        let t = Instant::now();
        let openings = witness.prove(&mut ps, &committed, &output);
        let gkr_s = t.elapsed().as_secs_f64();

        // The reduction's openings, then the OOD sample's claim.
        let t = Instant::now();
        let (ring, outputs) = openings.into_pcs_claims(0);
        let points: Vec<_> = outputs.into_iter().chain([ood]).collect();
        pcs::stack_open::open_batch_mixed_whir_stacked(&mut ps, mu, committed, prover_data, &config, &points, &ring);
        let open_s = t.elapsed().as_secs_f64();

        let proof = ps.into_proof();
        let secs = [
            witness_s,
            commit_s,
            output_s,
            gkr_s,
            open_s,
            t_pass.elapsed().as_secs_f64(),
        ];
        if !std::mem::take(&mut warm) {
            for (timing, s) in stages.iter_mut().zip(secs) {
                timing.push(s);
            }
        }
        proof
    });

    let iv = primitives::hash::hash(LABEL);
    let (_, verify) = Plan::new(plan.repeat, 0).measure_quiet(|_| {
        verifier::verify_keccak_batch(&iv, shape.n_log(), shape.depth(), log_inv_rate, &proof)
            .expect("the batch proof verifies");
    });

    let [witness, commit, output, gkr, open, pass] = &stages;
    let permutations = shape.n();
    if std::env::args().any(|arg| arg == "--json") {
        let name = format!("keccak-hash-batch-{permutations}");
        println!(
            "{}",
            bencher_json(&[(name, vec![("latency", Metric::nanoseconds(pass))])])
        );
        return;
    }
    let pass_s = pass.mean();
    let line = |name: &str, t: &Timing| {
        println!(
            "  {name:<32}: {:>8.1} ms{} {:>6.1}%",
            t.mean() * 1e3,
            t.spread(),
            100.0 * t.mean() / pass_s
        );
    };
    println!(
        "\nKeccak GKR batch proving, {} permutations, a state committed every {} rounds",
        pretty_integer(permutations),
        shape.depth()
    );
    line("witness", witness);
    line("commit", commit);
    line("output claim", output);
    line("layers and openings", gkr);
    line("pcs opening", open);
    println!("  ------------------------------------------");
    println!(
        "  {:<32}: {:>8.1} ms{}",
        "prove TOTAL (witness included)",
        pass_s * 1e3,
        pass.spread()
    );
    println!("  {:<32}: {:>8.1} ms", "verify", verify.mean() * 1e3);
    println!(
        "  {:<32}: {:>14} permutations/s{}",
        "throughput",
        pretty_integer((permutations as f64 / pass_s).round() as u64),
        pass.spread()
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
