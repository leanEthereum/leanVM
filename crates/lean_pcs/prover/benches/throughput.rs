//! leanPCS throughput: times the commitment of `2^PCS_LOG_N` random words with both out-of-domain values, the opening
//! and the native verification. The throughput is over the input bytes, and the proof size is from the last pass. The
//! passes follow [`bench_harness::Plan::from_env`] (`BENCH_REPEAT`, `BENCH_COOLDOWN`).
//!
//! ```text
//! PCS_LOG_N          number of variables = log2(witness length)   [default 22]
//! PCS_LOG_INV_RATE   rate exponent, rate = 2^-PCS_LOG_INV_RATE     [default: MIN_LOG_INV_RATE]
//! BENCH_TRACING      print the final pass's trace tree (`RUST_LOG` adjusts it)
//!
//! PCS_LOG_N=24 PCS_LOG_INV_RATE=1 BENCH_REPEAT=5 cargo bench -p lean_pcs_prover --bench throughput
//! ```
//!
//! The level-0 codeword is `2^PCS_LOG_INV_RATE` times the input, so a large `PCS_LOG_N` needs much memory.

use std::hint::black_box;
use std::time::Instant;

use bench_harness::{Plan, Timing, env_usize};
use isa::pretty_integer;
use lean_pcs_prover::{commit_at_rate, open};
use lean_pcs_verifier::{ladder, verify_at_rate};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::{E, MIN_LOG_INV_RATE};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn main() {
    bench_harness::init_tracing_from_env();

    let n = env_usize("PCS_LOG_N", 22);
    let log_inv_rate = env_usize("PCS_LOG_INV_RATE", MIN_LOG_INV_RATE);
    ladder(n, log_inv_rate).expect("a supported PCS size and rate");
    let plan = Plan::from_env();
    let trace_span = tracing::info_span!("PCS throughput", n, log_inv_rate).entered();

    let mut rng = StdRng::seed_from_u64(0x0192_0000 ^ n as u64);
    let word_count = 1usize << n;
    let witness: Vec<F64> = (0..word_count).map(|_| rng.random()).collect();
    let point: Vec<E> = (0..n).map(|_| E::from(rng.random::<F192>())).collect();

    let (mut commit_t, mut open_t, mut verify_t) = (Timing::default(), Timing::default(), Timing::default());
    let mut proof_bytes = 0;
    plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);

        let words = witness.clone();
        let t = Instant::now();
        let committed = commit_at_rate(words, log_inv_rate, &mut rng);
        commit_t.push(t.elapsed().as_secs_f64());

        let t = Instant::now();
        let (claim, proof) = tracing::info_span!("PCS open").in_scope(|| open(committed, &point, &mut rng));
        open_t.push(t.elapsed().as_secs_f64());

        let t = Instant::now();
        verify_at_rate(&claim, log_inv_rate, &proof).expect("the proof passes");
        verify_t.push(t.elapsed().as_secs_f64());
        proof_bytes = black_box(proof).len();
    });
    // Skip the warmup sample.
    let [commit_t, open_t, verify_t] = [commit_t, open_t, verify_t].map(|t| {
        let mut kept = Timing::default();
        for &s in &t.samples()[1..] {
            kept.push(s);
        }
        kept
    });
    let (commit_s, open_s) = (commit_t.mean(), open_t.mean());

    let data_bytes = (word_count as f64) * 8.0;
    let mib = |bytes: f64| bytes / (1u64 << 20) as f64;
    let gibps = |secs: f64| (data_bytes / (1u64 << 30) as f64) / secs;
    let codeword_bytes = data_bytes * (1u64 << log_inv_rate) as f64;

    // Close the trace before printing.
    drop(trace_span);

    println!(
        "\nleanPCS throughput: 2^{n} words, rate 1/2^{log_inv_rate}, mean of {}",
        pretty_integer(plan.repeat)
    );
    println!(
        "  committed data                  : {:>8.1} MiB  ({:>13} F64)",
        mib(data_bytes),
        pretty_integer(word_count)
    );
    println!("  RS codeword (encoded)           : {:>8.1} MiB", mib(codeword_bytes));
    println!("  ------------------------------------------------------------");
    println!(
        "  commit                          : {:>8.1} ms   ({:>6.2} GiB/s){}",
        commit_s * 1e3,
        gibps(commit_s),
        commit_t.spread()
    );
    println!(
        "  open                            : {:>8.1} ms   ({:>6.2} GiB/s){}",
        open_s * 1e3,
        gibps(open_s),
        open_t.spread()
    );
    println!("  ------------------------------------------------------------");
    println!(
        "  commit + open                   : {:>8.1} ms   ({:>6.2} GiB/s)",
        (commit_s + open_s) * 1e3,
        gibps(commit_s + open_s),
    );
    println!(
        "  verify                          : {:>8.3} ms{}",
        verify_t.mean() * 1e3,
        verify_t.spread()
    );
    println!(
        "  proof size                      : {:>8} B",
        pretty_integer(proof_bytes)
    );
}
