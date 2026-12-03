//! Local benchmark (not part of the PR): end-to-end aggregation through `lean_circuit::agg` (the uniform step),
//! raw signatures, then merging two aggregates.
//!
//! `LC_XMSS_CAP` sets the in-node leanXMSS capacity (default 16).

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use std::time::Instant;

use lean_circuit::agg::{OutputClaims, aggregate, setup};

type XSig = (
    lean_xmss::LeanXmssPublicKey,
    lean_xmss::Message,
    lean_xmss::LeanXmssSignature,
);

fn xmss_signers(tag: u8, n: usize) -> Vec<XSig> {
    let keys: Vec<_> = (0..4u8)
        .map(|k| lean_xmss::key_gen(&[k; lean_xmss::SECRET_KEY_LEN]))
        .collect();
    (0..n)
        .map(|i| {
            let (sk, pk) = &keys[i % 4];
            let mut msg = [tag; lean_xmss::MESSAGE_LEN];
            msg[1..3].copy_from_slice(&(i as u16).to_le_bytes());
            (*pk, msg, lean_xmss::sign(sk, &msg, (tag as u32) * 64 + i as u32))
        })
        .collect()
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

fn main() {
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let sizes: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let t = Instant::now();
    setup(0);
    println!("key build {:.2} s", t.elapsed().as_secs_f64());
    for n in sizes {
        let raw = xmss_signers(5, n);
        let mut times = Vec::new();
        let mut last = None;
        for _ in 0..reps {
            let t = Instant::now();
            let out = aggregate(&[], raw.clone(), vec![], None, OutputClaims::All, 2).expect("aggregates");
            times.push(t.elapsed().as_secs_f64());
            last = Some(out);
        }
        let (claims, proof) = last.unwrap();
        let t = Instant::now();
        assert!(proof.verify(&claims));
        println!(
            "RESULT raw aggregate of {n} XMSS: {:.3} s (median of {reps}) | verify {:.1} ms | proof {:.1} KiB",
            median(times),
            t.elapsed().as_secs_f64() * 1e3,
            proof.to_bytes().len() as f64 / 1024.0
        );
    }
}
