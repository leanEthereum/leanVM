//! Key generation and signing of leanXMSS (`eth-xmss-vrf`) and leanSPHINCS through the schemes' public API, each key
//! generated and each signature signed as one task of the prover's thread pool. leanXMSS keys are pruned at
//! `LEAN_XMSS_PRUNING`.

use bench_harness::{Plan, Timing};
use dispatch::TieredProver;
use eth_xmss_vrf::KeygenOptions;
use eth_xmss_vrf::xmss::SecretKey as LeanXmssSecretKey;
use isa::{pretty_f64, pretty_integer};
use lean_sphincs::LeanSphincsExpandedSecretKey;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use rand::{Rng, SeedableRng, rngs::StdRng};

/// `b` of the leanXMSS keys. The full key (`b = 32`) is too slow to generate. From the lowest level a key stores, 13,
/// a signature costs what the full key's does.
const LEAN_XMSS_PRUNING: u32 = 13;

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
/// verifies every signature. Prints the time of one key generation and one signature; for leanXMSS, of the first
/// signature in a subtree (a key loaded from its cache builds it) and of the next one (the key keeps it).
pub fn run_signing(n_lean_xmss: usize, n_lean_sphincs: usize, plan: Plan) {
    assert!(n_lean_xmss > 0 || n_lean_sphincs > 0, "nothing to sign");
    let trace_span = tracing::info_span!("signing", n_lean_xmss, n_lean_sphincs).entered();
    let mut times = Vec::new();

    if n_lean_xmss > 0 {
        // One thread per key: each key is a task of the prover's pool.
        let one_thread = || KeygenOptions::new().with_threads(std::num::NonZeroUsize::MIN);
        let seed = |k| secret_key(0, k);
        let (keys, keygen) = tracing::info_span!("leanXMSS key generation").in_scope(|| {
            measure(plan, n_lean_xmss, |k| {
                LeanXmssSecretKey::from_seed_with_options(&seed(k), LEAN_XMSS_PRUNING, one_thread())
                    .expect("a pruning up to 32")
            })
        });
        let caches: Vec<Vec<u8>> = keys.iter().map(LeanXmssSecretKey::cache_to_bytes).collect();
        let (signatures, sign) = tracing::info_span!("leanXMSS signing").in_scope(|| {
            measure(plan, n_lean_xmss, |k| {
                let key = LeanXmssSecretKey::from_cache_bytes(&seed(k), &keys[k].public_key(), &caches[k])
                    .expect("the key's own cache");
                key.sign(&MESSAGE, 0).expect("a leaf index of the key")
            })
        });
        let (_, sign_next) = tracing::info_span!("leanXMSS signing in a kept subtree").in_scope(|| {
            measure(plan, n_lean_xmss, |k| {
                keys[k].sign(&MESSAGE, 1).expect("a leaf index of the key")
            })
        });
        for (key, signature) in keys.iter().zip(&signatures) {
            let pk = LeanXmssPublicKey::from_bytes(&key.public_key().to_bytes());
            let signature = LeanXmssSignature::from_bytes(&signature.to_bytes());
            assert!(
                lean_xmss::verify(&pk, &MESSAGE, &signature),
                "the leanXMSS signature verifies"
            );
        }
        let heading = format!(
            "leanXMSS, {} keys of {} leaf indices",
            pretty_integer(n_lean_xmss),
            pretty_integer(1 << LEAN_XMSS_PRUNING)
        );
        times.push((
            heading,
            vec![
                ("key generation", keygen, "keys"),
                ("signing", sign, "signatures"),
                ("signing in a kept subtree", sign_next, "signatures"),
            ],
        ));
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
            format!("leanSPHINCS, {} keys", pretty_integer(n_lean_sphincs)),
            vec![("key generation", keygen, "keys"), ("signing", sign, "signatures")],
        ));
    }
    drop(trace_span);

    let line = |what: &str, t: &Timing, unit: &str| {
        println!(
            "  {what:<28}: {} ms{}   {} {unit}/s",
            pretty_f64(t.mean() * 1e3),
            t.spread(),
            pretty_f64(1.0 / t.mean())
        );
    };
    for (heading, rows) in &times {
        println!("\n{heading}");
        for (what, t, unit) in rows {
            line(what, t, unit);
        }
    }
}
