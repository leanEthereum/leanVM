//! leanPCS commitments of a table with zero and sparse lanes, told their shapes and not: 24 dense lanes, 36 lanes
//! nonzero only on a run of `PCS_RUN` rows in each period of `2^PCS_LOG_PERIOD`, from the lane's index, and 4 zero
//! lanes.
//!
//! ```text
//! PCS_LOG_N          number of variables = log2(table length)   [default 24]
//! PCS_LOG_PERIOD     log2 of the sparse lanes' period            [default 8]
//! PCS_RUN            rows of the sparse lanes' run in a period   [default 1]
//! BENCH_REPEAT, BENCH_COOLDOWN, BENCH_TRACING   as in `throughput`
//!
//! PCS_LOG_N=28 PCS_LOG_PERIOD=8 BENCH_REPEAT=5 cargo bench -p lean_pcs_prover --bench sparse
//! ```

use std::time::Instant;

use bench_harness::{Plan, Timing, env_usize};
use lean_pcs_prover::{CommitOptions, LaneShape, commit_leading, commit_leading_with};
use primitives::field::F64;
use rand::{Rng, SeedableRng, rngs::StdRng};

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn main() {
    bench_harness::init_tracing_from_env();
    let n = env_usize("PCS_LOG_N", 24);
    let log_period = env_usize("PCS_LOG_PERIOD", 8) as u32;
    let run = env_usize("PCS_RUN", 1);
    let plan = Plan::from_env();
    let lane_rows = 1usize << (n - 6);
    let shapes: Vec<LaneShape> = (0..64)
        .map(|lane| match lane {
            ..24 => LaneShape::Dense,
            24..60 => LaneShape::Sparse {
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

    let (mut plain, mut shaped) = (Timing::default(), Timing::default());
    plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        let words = table.clone();
        let t = Instant::now();
        let a = tracing::info_span!("Without shapes").in_scope(|| commit_leading(words, n));
        plain.push(t.elapsed().as_secs_f64());
        let words = table.clone();
        let t = Instant::now();
        let options = CommitOptions {
            shapes: &shapes,
            ..CommitOptions::default()
        };
        let b = tracing::info_span!("With shapes").in_scope(|| commit_leading_with(words, n, &options));
        shaped.push(t.elapsed().as_secs_f64());
        assert_eq!(
            a.commitment(),
            b.commitment(),
            "the shapes leave the commitment unchanged"
        );
    });
    let mean = |t: &Timing| t.samples()[1..].iter().sum::<f64>() / (t.samples().len() - 1) as f64;
    let min = |t: &Timing| t.samples()[1..].iter().copied().fold(f64::INFINITY, f64::min);
    println!("\nleanPCS sparse lanes: 2^{n} words, period 2^{log_period}, runs of {run}, rate 1/2");
    println!(
        "  commit without shapes           : {:>8.1} ms (min {:>8.1})",
        mean(&plain) * 1e3,
        min(&plain) * 1e3
    );
    println!(
        "  commit with shapes              : {:>8.1} ms (min {:>8.1})",
        mean(&shaped) * 1e3,
        min(&shaped) * 1e3
    );
}
