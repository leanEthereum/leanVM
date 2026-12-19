//! leanPCS commitments of a table with zero and sparse lanes, told their shapes and not, and an opening of each by
//! reference. Of the 64 lanes, `PCS_LONG` are zero except one run of `PCS_LONG_RUN` rows in each period of
//! `2^PCS_LONG_LOG_PERIOD`, 36 are zero except a run of `PCS_RUN` rows in each period of `2^PCS_LOG_PERIOD`, 4 are zero,
//! and the rest dense. Each run starts at an offset from the lane's index.
//!
//! ```text
//! PCS_LOG_N             number of variables = log2(table length)      [default 24]
//! PCS_LOG_PERIOD        log2 of the short runs' period                 [default 8]
//! PCS_RUN               rows of a short run                            [default 1]
//! PCS_LONG              lanes of long runs                             [default 0]
//! PCS_LONG_LOG_PERIOD   log2 of the long runs' period                  [default 16]
//! PCS_LONG_RUN          rows of a long run                             [default 4096]
//! BENCH_REPEAT, BENCH_COOLDOWN, BENCH_TRACING   as in `throughput`
//!
//! PCS_LOG_N=28 PCS_LONG=13 BENCH_REPEAT=5 cargo bench -p lean_pcs_prover --bench sparse
//! ```

use std::time::Instant;

use bench_harness::{Plan, Timing, env_usize};
use lean_pcs_prover::{CommitOptions, LaneShape, commit_leading_with, open};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::E;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn main() {
    bench_harness::init_tracing_from_env();
    let n = env_usize("PCS_LOG_N", 24);
    let (log_period, run) = (env_usize("PCS_LOG_PERIOD", 8) as u32, env_usize("PCS_RUN", 1));
    let long = env_usize("PCS_LONG", 0);
    let (long_log_period, long_run) = (
        env_usize("PCS_LONG_LOG_PERIOD", 16) as u32,
        env_usize("PCS_LONG_RUN", 4096),
    );
    let plan = Plan::from_env();
    let lane_rows = 1usize << (n - 6);
    let dense = 64 - 36 - 4 - long;
    let shapes: Vec<LaneShape> = (0..64)
        .map(|lane| match lane {
            l if l < dense => LaneShape::Dense,
            l if l < dense + long => LaneShape::Sparse {
                log_period: long_log_period,
                offset: (lane * 997) % (1 << long_log_period),
                len: long_run,
            },
            l if l < 60 => LaneShape::Sparse {
                log_period,
                offset: lane % (1 << log_period),
                len: run,
            },
            _ => LaneShape::Zero,
        })
        .collect();
    let mut rng = StdRng::seed_from_u64(0x0192_0002 ^ n as u64);
    let table: Vec<F64> = (0..64 * lane_rows)
        .map(|i| {
            if shapes[i / lane_rows].allows(i % lane_rows) {
                rng.random()
            } else {
                F64::ZERO
            }
        })
        .collect();
    let point: Vec<E> = (0..n).map(|_| E::from(rng.random::<F192>())).collect();

    let timings: [[Timing; 2]; 2] = Default::default();
    let mut timings = timings;
    plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        let mut opened = Vec::new();
        for (k, shapes) in [&[][..], &shapes[..]].into_iter().enumerate() {
            let options = CommitOptions {
                shapes,
                ..CommitOptions::default()
            };
            let words = table.clone();
            let t = Instant::now();
            let committed = commit_leading_with(words, n, &options);
            timings[k][0].push(t.elapsed().as_secs_f64());
            let t = Instant::now();
            opened.push(open(&committed, &point));
            timings[k][1].push(t.elapsed().as_secs_f64());
        }
        assert_eq!(opened[0], opened[1], "the shapes leave the bytes unchanged");
    });
    let report = |what: &str, t: &Timing| {
        let samples = &t.samples()[1..];
        let mean = samples.iter().sum::<f64>() / samples.len() as f64;
        let min = samples.iter().copied().fold(f64::INFINITY, f64::min);
        println!("  {what:<32}: {:>8.1} ms (min {:>8.1})", mean * 1e3, min * 1e3);
    };
    println!(
        "\nleanPCS sparse lanes: 2^{n} words, {dense} dense, {long} runs of {long_run} in 2^{long_log_period}, 36 runs of \
         {run} in 2^{log_period}, 4 zero, rate 1/2"
    );
    report("commit without shapes", &timings[0][0]);
    report("open without shapes", &timings[0][1]);
    report("commit with shapes", &timings[1][0]);
    report("open with shapes", &timings[1][1]);
}
