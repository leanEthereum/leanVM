//! Key generation and signing of leanXMSS and leanSPHINCS through the schemes' public API, each key generated and
//! each signature signed as one task of the prover's thread pool. A leanXMSS key is pruned to `LEAN_XMSS_LEAVES`
//! leaf indices, so its key generation is not the specification's.

use bench_harness::{Plan, Timing};
use isa::{Prover, pretty_f64, pretty_integer};
use lean_xmss::LeanXmssExpandedSecretKey;
use rand::{Rng, SeedableRng, rngs::StdRng};

/// The leaf indices of a leanXMSS key: enough that hashing its one-time keys takes most of its key generation. The
/// specification's key (`lean_xmss::key_gen`) hashes all `2^32`, too slow to measure.
const LEAN_XMSS_LEAVES: lean_xmss::LeafIndex = 1 << 10;

/// The message every key signs.
const MESSAGE: lean_xmss::Message = [0x5A; lean_xmss::MESSAGE_LEN];

/// Key `k`'s secret key: fixed per scheme and index.
fn secret_key(scheme: u64, k: usize) -> [u8; 32] {
    StdRng::seed_from_u64(scheme << 32 ^ k as u64).random()
}

/// `n` tasks of `f` on `P`'s pool in each pass of `plan`, and the pass's time over `n`: one task's time on one thread.
fn measure<P: Prover, T: Send>(plan: Plan, n: usize, f: impl Fn(usize) -> T + Sync) -> (Vec<T>, Timing) {
    let (out, pass) = plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        P::map_collect(n, &f)
    });
    let mut per_op = Timing::default();
    for &secs in pass.samples() {
        per_op.push(secs / n as f64);
    }
    (out, per_op)
}

/// One signing benchmark's per-operation time in nanoseconds as Bencher Metric Format JSON.
fn bencher_per_op(name: &str, timing: &Timing) -> String {
    let ns = |secs: f64| (secs * 1e9).round();
    let samples = timing.samples();
    let lo = ns(samples.iter().copied().fold(f64::INFINITY, f64::min));
    let hi = ns(samples.iter().copied().fold(0.0, f64::max));
    let value = ns(timing.mean());
    format!("  \"{name}\": {{\"per-op\": {{\"value\": {value}, \"lower_value\": {lo}, \"upper_value\": {hi}}}}}")
}

/// Generates `n_lean_xmss` leanXMSS keys and signs with each, then the same for `n_lean_sphincs` leanSPHINCS keys, and
/// verifies every signature. Prints the time of one key generation and one signature, or with `json` the same as
/// Bencher Metric Format, which CI compares, each benchmark's name ending in `-<threads>thread` unless `threads` is 0.
pub fn run_signing<P: Prover>(n_lean_xmss: usize, n_lean_sphincs: usize, threads: usize, json: bool, plan: Plan) {
    assert!(n_lean_xmss > 0 || n_lean_sphincs > 0, "nothing to sign");
    let trace_span = tracing::info_span!("signing", n_lean_xmss, n_lean_sphincs).entered();
    let mut times = Vec::new();

    if n_lean_xmss > 0 {
        let (keys, keygen) = tracing::info_span!("leanXMSS key generation").in_scope(|| {
            measure::<P, _>(plan, n_lean_xmss, |k| {
                LeanXmssExpandedSecretKey::pruned(&secret_key(0, k), 0..=LEAN_XMSS_LEAVES - 1)
                    .expect("a range of leaf indices")
            })
        });
        let (signatures, sign) = tracing::info_span!("leanXMSS signing")
            .in_scope(|| measure::<P, _>(plan, n_lean_xmss, |k| lean_xmss::sign(&keys[k], &MESSAGE, 0)));
        for (key, signature) in keys.iter().zip(&signatures) {
            assert!(
                lean_xmss::verify(&key.public_key(), &MESSAGE, signature),
                "the leanXMSS signature verifies"
            );
        }
        let heading = format!(
            "leanXMSS, {} keys of {} leaf indices",
            pretty_integer(n_lean_xmss),
            pretty_integer(LEAN_XMSS_LEAVES as usize)
        );
        times.push(("leanxmss", heading, keygen, sign));
    }

    if n_lean_sphincs > 0 {
        let (keys, keygen) = tracing::info_span!("leanSPHINCS key generation")
            .in_scope(|| measure::<P, _>(plan, n_lean_sphincs, |k| lean_sphincs::key_gen(&secret_key(1, k))));
        let (signatures, sign) = tracing::info_span!("leanSPHINCS signing").in_scope(|| {
            measure::<P, _>(plan, n_lean_sphincs, |k| {
                lean_sphincs::sign(&secret_key(1, k), &MESSAGE)
            })
        });
        for (key, signature) in keys.iter().zip(&signatures) {
            assert!(
                lean_sphincs::verify(key, &MESSAGE, signature),
                "the leanSPHINCS signature verifies"
            );
        }
        times.push((
            "leansphincs",
            format!("leanSPHINCS, {} keys", pretty_integer(n_lean_sphincs)),
            keygen,
            sign,
        ));
    }
    drop(trace_span);

    if json {
        let threads = if threads == 0 {
            String::new()
        } else {
            format!("-{threads}thread")
        };
        let report: Vec<_> = times
            .iter()
            .flat_map(|(id, _, keygen, sign)| {
                [
                    bencher_per_op(&format!("{id}-keygen{threads}"), keygen),
                    bencher_per_op(&format!("{id}-sign{threads}"), sign),
                ]
            })
            .collect();
        println!("{{\n{}\n}}", report.join(",\n"));
        return;
    }
    let line = |what: &str, t: &Timing, unit: &str| {
        println!(
            "  {what:<28}: {} ms{}   {} {unit}/s",
            pretty_f64(t.mean() * 1e3),
            t.spread(),
            pretty_f64(1.0 / t.mean())
        );
    };
    for (_, heading, keygen, sign) in &times {
        println!("\n{heading}");
        line("key generation", keygen, "keys");
        line("signing", sign, "signatures");
    }
}
