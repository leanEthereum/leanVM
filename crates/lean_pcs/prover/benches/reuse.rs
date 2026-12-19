//! leanPCS openings of a commitment made once: one opening by reference, and two and three openings of the same
//! commitment by `open_many`.
//!
//! ```text
//! PCS_LOG_N   number of variables = log2(table length)   [default 24]
//! BENCH_REPEAT, BENCH_COOLDOWN   as in `throughput`
//!
//! PCS_LOG_N=24 BENCH_REPEAT=5 cargo bench -p lean_pcs_prover --bench reuse
//! ```

use std::time::Instant;

use bench_harness::{Plan, Timing, env_usize};
use lean_pcs_prover::{commit, open, open_many};
use primitives::field::{F64, F192};
use rand::{Rng, SeedableRng, rngs::StdRng};
use verifier::E;

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

fn main() {
    bench_harness::init_tracing_from_env();
    let n = env_usize("PCS_LOG_N", 24);
    let plan = Plan::from_env();
    let mut rng = StdRng::seed_from_u64(0x0192_0001 ^ n as u64);
    let table: Vec<F64> = (0..1usize << n).map(|_| rng.random()).collect();
    let points: Vec<Vec<E>> = (0..3)
        .map(|_| (0..n).map(|_| E::from(rng.random::<F192>())).collect())
        .collect();
    let committed = commit(table);

    let (mut one, mut two, mut three) = (Timing::default(), Timing::default(), Timing::default());
    plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        let t = Instant::now();
        std::hint::black_box(open(&committed, &points[0]));
        one.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        std::hint::black_box(open_many(&committed, &points[..2]));
        two.push(t.elapsed().as_secs_f64());
        let t = Instant::now();
        std::hint::black_box(open_many(&committed, &points));
        three.push(t.elapsed().as_secs_f64());
    });
    let mean = |t: &Timing| t.samples()[1..].iter().sum::<f64>() / (t.samples().len() - 1) as f64;
    let min = |t: &Timing| t.samples()[1..].iter().copied().fold(f64::INFINITY, f64::min);
    println!("\nleanPCS reuse: 2^{n} words, rate 1/2");
    println!("  one opening by reference        : {:>8.1} ms (min {:>8.1})", mean(&one) * 1e3, min(&one) * 1e3);
    println!("  two openings by open_many       : {:>8.1} ms (min {:>8.1})", mean(&two) * 1e3, min(&two) * 1e3);
    println!("  three openings by open_many     : {:>8.1} ms (min {:>8.1})", mean(&three) * 1e3, min(&three) * 1e3);
}
