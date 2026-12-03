//! Local benchmark (not part of the PR): leanVM recursion nodes on the stable prover, shaped like the uniform step.
//!
//! `vm_node <rate> <leaf rate>`: a node over two 16-signature leaves; two level-1 nodes; then, measured, a node merging
//! both (pure merge) and a node merging both while proving 16 leanXMSS and 4 leanSPHINCS raw signatures.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use std::time::Instant;

use aggregation::{AggregateClaims, AggregateProof, OutputClaims, aggregate};
use stable_lean_vm_core::StableProver;

type XSig = (
    lean_xmss::LeanXmssPublicKey,
    lean_xmss::Message,
    lean_xmss::LeanXmssSignature,
);
type SSig = (
    lean_sphincs::LeanSphincsPublicKey,
    lean_sphincs::Message,
    lean_sphincs::LeanSphincsSignature,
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

fn sphincs_signers(tag: u8, n: usize) -> Vec<SSig> {
    (0..n)
        .map(|i| {
            let sk = [i as u8; lean_sphincs::SECRET_KEY_LEN];
            let pk = lean_sphincs::key_gen(&sk);
            let msg = [tag.wrapping_add(i as u8); lean_sphincs::MESSAGE_LEN];
            (pk, msg, lean_sphincs::sign(&sk, &msg))
        })
        .collect()
}

type Agg = (AggregateClaims, AggregateProof);

fn agg(children: &[Agg], x: Vec<XSig>, s: Vec<SSig>, rate: usize) -> (Agg, f64) {
    let t = Instant::now();
    let (c, p, _) = aggregate::<StableProver>(children, x, s, None, OutputClaims::All, rate).expect("aggregates");
    ((c, p), t.elapsed().as_secs_f64())
}

fn measure(name: &str, reps: usize, f: impl Fn() -> (Agg, f64)) {
    let _ = f();
    let mut times = Vec::new();
    let mut last = None;
    for _ in 0..reps {
        let (a, t) = f();
        times.push(t);
        last = Some(a);
    }
    times.sort_by(f64::total_cmp);
    let (c, p) = last.unwrap();
    let t = Instant::now();
    assert!(p.verify(&c));
    let v = t.elapsed().as_secs_f64();
    println!(
        "RESULT {name}: prove {:.3} s (median of {reps}) | verify {:.1} ms | proof {:.1} KiB",
        times[reps / 2],
        v * 1e3,
        p.to_bytes().len() as f64 / 1024.0
    );
}

fn main() {
    let rate: usize = std::env::args().nth(1).and_then(|v| v.parse().ok()).unwrap_or(2);
    let leaf_rate: usize = std::env::args().nth(2).and_then(|v| v.parse().ok()).unwrap_or(2);
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let _ = aggregation::unified_guest();
    let leaves: Vec<Agg> = (0..4u8)
        .map(|t| agg(&[], xmss_signers(10 + t, 16), vec![], leaf_rate).0)
        .collect();
    measure("node over 2 leaves", reps, || agg(&leaves[..2], vec![], vec![], rate));
    let l1: Vec<Agg> = (0..2)
        .map(|i| agg(&leaves[2 * i..2 * i + 2], vec![], vec![], rate).0)
        .collect();
    measure("node over 2 nodes (pure merge)", reps, || {
        agg(&l1, vec![], vec![], rate)
    });
    let xs = xmss_signers(3, 16);
    let ss = sphincs_signers(3, 4);
    measure("node over 2 nodes + 16 XMSS + 4 SPHINCS", reps, || {
        agg(&l1, xs.clone(), ss.clone(), rate)
    });
    let x128 = xmss_signers(4, 128);
    measure("node over 2 nodes + 128 XMSS + 4 SPHINCS", reps, || {
        agg(&l1, x128.clone(), ss.clone(), rate)
    });
    if std::env::var_os("RAW").is_some() {
        for n in [64usize, 1400] {
            let raw = xmss_signers(5, n);
            measure(&format!("raw aggregate of {n} XMSS"), reps, || {
                agg(&[], raw.clone(), vec![], rate)
            });
        }
    }
}
