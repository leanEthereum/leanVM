//! Key generation and signing of leanXMSS and leanSPHINCS through the schemes' public API, each key generated and
//! each signature signed as one task of the prover's thread pool. leanXMSS keys are pruned at `LEAN_XMSS_PRUNING`.

use bench_harness::{Plan, Timing, bencher_json};
use dispatch::TieredProver;
use isa::{pretty_f64, pretty_integer};
use lean_sphincs::LeanSphincsExpandedSecretKey;
use lean_xmss::LeanXmssExpandedSecretKey;
use rand::{Rng, SeedableRng, rngs::StdRng};

/// `b` of the leanXMSS keys. The full key (`b = 32`) is too slow to generate.
const LEAN_XMSS_PRUNING: u32 = 10;

/// The message every key signs.
const MESSAGE: lean_xmss::Message = [0x5A; lean_xmss::MESSAGE_LEN];

/// Key `k`'s secret key: fixed per scheme and index.
fn secret_key(scheme: u64, k: usize) -> [u8; 32] {
    StdRng::seed_from_u64(scheme << 32 ^ k as u64).random()
}

/// `n` tasks of `f` on the prover's pool in each pass of `plan`, and the pass's time over `n`: one task's time on one
/// thread.
fn measure<T: Send>(plan: Plan, n: usize, f: impl Fn(usize) -> T + Sync) -> (Vec<T>, Timing) {
    let (out, pass) = plan.warm_then_measure(|last| {
        let _quiet = (!last).then(bench_harness::suppress_tracing);
        TieredProver::map_collect(n, &f)
    });
    let mut per_op = Timing::default();
    for &secs in pass.samples() {
        per_op.push(secs / n as f64);
    }
    (out, per_op)
}

/// Generates `n_lean_xmss` leanXMSS keys and signs with each, then the same for `n_lean_sphincs` leanSPHINCS keys, and
/// verifies every signature. Prints the time of one key generation and one signature, or with `json` the same as
/// Bencher Metric Format, which CI compares, each benchmark's name ending in `-<threads>thread` unless `threads` is 0.
pub fn run_signing(n_lean_xmss: usize, n_lean_sphincs: usize, threads: usize, json: bool, plan: Plan) {
    assert!(n_lean_xmss > 0 || n_lean_sphincs > 0, "nothing to sign");
    let trace_span = tracing::info_span!("signing", n_lean_xmss, n_lean_sphincs).entered();
    let mut times = Vec::new();

    if n_lean_xmss > 0 {
        let (keys, keygen) = tracing::info_span!("leanXMSS key generation").in_scope(|| {
            measure(plan, n_lean_xmss, |k| {
                LeanXmssExpandedSecretKey::pruned(&secret_key(0, k), LEAN_XMSS_PRUNING).expect("a pruning up to 32")
            })
        });
        let (signatures, sign) = tracing::info_span!("leanXMSS signing")
            .in_scope(|| measure(plan, n_lean_xmss, |k| lean_xmss::sign(&keys[k], &MESSAGE, 0)));
        for (key, signature) in keys.iter().zip(&signatures) {
            assert!(
                lean_xmss::verify(&key.public_key(), &MESSAGE, signature),
                "the leanXMSS signature verifies"
            );
        }
        let heading = format!(
            "leanXMSS, {} keys of {} leaf indices",
            pretty_integer(n_lean_xmss),
            pretty_integer(1 << LEAN_XMSS_PRUNING)
        );
        times.push(("leanxmss", heading, keygen, sign));
    }

    if n_lean_sphincs > 0 {
        let (keys, keygen) = tracing::info_span!("leanSPHINCS key generation").in_scope(|| {
            measure(plan, n_lean_sphincs, |k| {
                LeanSphincsExpandedSecretKey::new(&secret_key(1, k))
            })
        });
        let (signatures, sign) = tracing::info_span!("leanSPHINCS signing")
            .in_scope(|| measure(plan, n_lean_sphincs, |k| keys[k].sign(&MESSAGE)));
        for (key, signature) in keys.iter().zip(&signatures) {
            assert!(
                lean_sphincs::verify(&key.public_key(), &MESSAGE, signature),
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
                    (format!("{id}-keygen{threads}"), "per-op", keygen),
                    (format!("{id}-sign{threads}"), "per-op", sign),
                ]
            })
            .collect();
        println!("{}", bencher_json(&report));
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
