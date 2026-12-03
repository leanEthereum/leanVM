//! Local benchmark (not part of the PR): one recursion node of the universal circuit, PR 980's `R` or the uniform step.
//!
//! `bench_u r980 [rate]`: PR 980's default `R`; the measured node verifies two `R` children, each wrapping a
//! 16-signature leanXMSS leaf proof.
//! `bench_u uniform <rate> <claim blocks>`: the uniform step; the measured node verifies two uniform children and
//! computes 16 leanXMSS and 4 leanSPHINCS signatures in its own tables.

#[global_allocator]
static ALLOCATOR: allocator::Jemalloc = allocator::Jemalloc;

use std::time::Instant;

use lean_circuit::programs::common::{CLAIM_LANES, claim_lanes, empty_list_digest, list_digest};
use lean_circuit::recursion::deferred::DeferredWiringClaim;
use lean_circuit::recursion::universal::{
    DaPick, InlineLeaf, LeafChildInput, RecChildInput, UniversalKey, UniversalNodeInput, UniversalProfile,
};
use lean_circuit::{check, prove_with_iv};
use verifier::Proof;
use verifier::circuit::CircuitLayout;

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

fn lanes_x(s: &[XSig]) -> Vec<[u64; CLAIM_LANES]> {
    s.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect()
}
fn lanes_s(s: &[SSig]) -> Vec<[u64; CLAIM_LANES]> {
    s.iter().map(|(pk, m, _)| claim_lanes(&pk.to_bytes(), m)).collect()
}
fn canon(mut v: Vec<[u64; CLAIM_LANES]>) -> Vec<[u64; CLAIM_LANES]> {
    v.sort_unstable();
    v.dedup();
    v
}
fn digest(v: &[[u64; CLAIM_LANES]]) -> [u64; 4] {
    if v.is_empty() {
        empty_list_digest()
    } else {
        list_digest(v)
    }
}

struct Node {
    proof: Proof,
    xmss: Vec<[u64; CLAIM_LANES]>,
    sphincs: Vec<[u64; CLAIM_LANES]>,
    defer: DeferredWiringClaim,
    rate: usize,
}

impl Node {
    fn input(&self) -> RecChildInput<'_> {
        RecChildInput {
            proof: &self.proof,
            log_inv_rate: self.rate,
            xmss_claims: &self.xmss,
            sphincs_claims: &self.sphincs,
            da_digest: [0; 4],
            carried_defer: self.defer.clone(),
        }
    }
}

struct Measure {
    witness: f64,
    prove: f64,
    verify: f64,
    size: usize,
}

fn prove_node(
    key: &UniversalKey,
    input: &UniversalNodeInput,
    rate: usize,
    leaf_witness_s: f64,
    checked: bool,
) -> (Node, Measure) {
    let t = Instant::now();
    let built = key.build_witness(input);
    let witness = t.elapsed().as_secs_f64() + leaf_witness_s;
    assert!(built.failures.is_empty(), "failures: {:?}", built.failures);
    if checked {
        check(&key.circuit, &built.witness, &built.public_input).expect("node checks");
    }
    let _quiet = std::env::var_os("BENCH_TRACING")
        .is_none()
        .then(bench_harness::suppress_tracing);
    let t = Instant::now();
    let (proof, _) = prove_with_iv(&key.circuit, key.iv, &built.witness, &built.public_input, rate).expect("proves");
    let prove = t.elapsed().as_secs_f64();
    let size = proof.to_bytes().len();
    if std::env::var_os("SIZES").is_some() {
        let cols: usize = key
            .circuit
            .tables
            .iter()
            .map(|t| {
                t.columns
                    .iter()
                    .filter(|c| **c == verifier::circuit::Column::Committed)
                    .count()
            })
            .sum();
        let structure: usize = key
            .circuit
            .tables
            .iter()
            .map(|t| {
                t.columns
                    .iter()
                    .filter(|c| matches!(c, verifier::circuit::Column::Structure(_)))
                    .count()
            })
            .sum();
        let reg: usize = key
            .circuit
            .tables
            .iter()
            .map(|t| {
                t.columns
                    .iter()
                    .filter(|c| matches!(c, verifier::circuit::Column::Structure(s) if s.registered.is_some()))
                    .count()
            })
            .sum();
        let mut per: Vec<(String, usize, usize)> = key
            .circuit
            .tables
            .iter()
            .map(|t| {
                (
                    t.name.clone(),
                    t.columns
                        .iter()
                        .filter(|c| **c == verifier::circuit::Column::Committed)
                        .count(),
                    t.columns
                        .iter()
                        .filter(|c| matches!(c, verifier::circuit::Column::Structure(s) if s.registered.is_some()))
                        .count(),
                )
            })
            .collect();
        per.sort_by_key(|x| std::cmp::Reverse(x.1 + x.2));
        for (n, c, r) in per.iter().take(25) {
            eprintln!("COLS {n:<40} committed {c:>4} registered {r:>4}");
        }
        eprintln!("SIZES registered cols {reg}");
        eprintln!(
            "SIZES stream {} scalars ({:.1} KiB), merkle {:.1} KiB, tables {}, committed cols {}, structure cols {}",
            proof.stream.len(),
            proof.stream.len() as f64 * 16.0 / 1024.0,
            (size - proof.stream.len() * 16) as f64 / 1024.0,
            key.circuit.tables.len(),
            cols,
            structure
        );
    }
    let t = Instant::now();
    let ok = key.verify_root(
        digest(input.parent_xmss),
        digest(input.parent_sphincs),
        [0; 4],
        built.deferred.point.clone(),
        &proof,
    );
    let verify = t.elapsed().as_secs_f64();
    assert!(ok, "node verifies");
    if std::env::var_os("VTIME").is_some() {
        let t = Instant::now();
        let _ = key.recompute_defer(built.deferred.point.clone());
        eprintln!("VTIME W(w_point) {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
    }
    (
        Node {
            proof,
            xmss: input.parent_xmss.to_vec(),
            sphincs: input.parent_sphincs.to_vec(),
            defer: built.deferred,
            rate,
        },
        Measure {
            witness,
            prove,
            verify,
            size,
        },
    )
}

fn report(key: &UniversalKey, m: &[Measure]) {
    let c = &key.circuit;
    let l = CircuitLayout::new(c).unwrap();
    let med = |f: &dyn Fn(&Measure) -> f64| {
        let mut v: Vec<f64> = m.iter().map(f).collect();
        v.sort_by(f64::total_cmp);
        v[v.len() / 2]
    };
    println!(
        "RESULT cells 2^{:.2} stack 2^{} keccak {} k_reg {} | witness {:.3} s prove {:.3} s total {:.3} s | verify {:.1} ms | proof {:.1} KiB",
        (l.placed_words as f64).log2(),
        l.stack_log,
        c.tables[c.keccak.table].rows,
        key.reg_stack.vars,
        med(&|x| x.witness),
        med(&|x| x.prove),
        med(&|x| x.witness + x.prove),
        med(&|x| x.verify) * 1e3,
        m[0].size as f64 / 1024.0
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mode = args.get(1).map_or("uniform", String::as_str);
    bench_harness::init_tracing_from_env();
    let reps: usize = std::env::var("REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(3);
    let profile = match mode {
        "r980" => UniversalProfile::default(),
        "narrow" => UniversalProfile {
            rec0_any_rate: false,
            rec1_rate: args.get(2).and_then(|v| v.parse().ok()).unwrap_or(2),
            claim_cap_blocks: args.get(3).and_then(|v| v.parse().ok()).unwrap_or(256),
            ..UniversalProfile::default()
        },
        _ => UniversalProfile {
            xmss_cap: args.get(4).and_then(|v| v.parse().ok()).unwrap_or(16),
            ..UniversalProfile::uniform(
                args.get(2).and_then(|v| v.parse().ok()).unwrap_or(2),
                args.get(3).and_then(|v| v.parse().ok()).unwrap_or(256),
            )
        },
    };
    let rate = match mode {
        "r980" => args.get(2).and_then(|v| v.parse().ok()).unwrap_or(1),
        "narrow" => profile.rec1_rate,
        _ => profile.rec1_rate,
    };
    let t = Instant::now();
    let key = UniversalKey::build(profile);
    println!("key build {:.2} s ({profile:?})", t.elapsed().as_secs_f64());

    let checked = std::env::var_os("CHECK").is_some();
    let mut measures = Vec::new();
    if profile.inline_leaves {
        // Level 1: two nodes computing 16 leanXMSS signatures each.
        let mut level1 = Vec::new();
        for tag in [1u8, 2] {
            let sigs = xmss_signers(tag, profile.xmss_cap);
            let t = Instant::now();
            let leaf = InlineLeaf {
                witness: key.leaves.xmss.witness(&sigs).0,
                claims: lanes_x(&sigs),
            };
            let lw = t.elapsed().as_secs_f64();
            let parent = canon(lanes_x(&sigs));
            let input = UniversalNodeInput {
                rec0: None,
                rec1: None,
                xmss_leaf: None,
                sphincs_leaf: None,
                da_leaf: None,
                parent_xmss: &parent,
                parent_sphincs: &[],
                da_pick: DaPick::None,
                xmss_inline: Some(&leaf),
                sphincs_inline: None,
            };
            level1.push(prove_node(&key, &input, rate, lw, checked).0);
        }
        // Level 2, measured: verify both, and compute 16 leanXMSS and 4 leanSPHINCS signatures.
        let xs = xmss_signers(3, profile.xmss_cap);
        let ss = sphincs_signers(3, profile.sphincs_cap);
        for _ in 0..reps {
            let t = Instant::now();
            let (xw, sw) = (key.leaves.xmss.witness(&xs).0, key.leaves.sphincs.witness(&ss).0);
            let lw = t.elapsed().as_secs_f64();
            let xl = InlineLeaf {
                witness: xw,
                claims: lanes_x(&xs),
            };
            let sl = InlineLeaf {
                witness: sw,
                claims: lanes_s(&ss),
            };
            let mut px = lanes_x(&xs);
            px.extend(level1[0].xmss.iter().chain(&level1[1].xmss));
            let px = canon(px);
            let ps = canon(lanes_s(&ss));
            let input = UniversalNodeInput {
                rec0: Some(level1[0].input()),
                rec1: Some(level1[1].input()),
                xmss_leaf: None,
                sphincs_leaf: None,
                da_leaf: None,
                parent_xmss: &px,
                parent_sphincs: &ps,
                da_pick: DaPick::None,
                xmss_inline: Some(&xl),
                sphincs_inline: Some(&sl),
            };
            measures.push(prove_node(&key, &input, rate, lw, checked).1);
        }
    } else {
        // PR 980: two leaf proofs wrapped in `R` (at rec1's rate), then the measured node over both.
        let mut level1 = Vec::new();
        for tag in [1u8, 2] {
            let sigs = xmss_signers(tag, profile.xmss_cap);
            let (w, pi) = key.leaves.xmss.witness(&sigs);
            let (leaf_proof, _) =
                prove_with_iv(&key.leaves.xmss.circuit, key.leaves.xmss_iv, &w, &pi, profile.leaf_rate).unwrap();
            let leaf_claims = lanes_x(&sigs);
            let parent = canon(leaf_claims.clone());
            let input = UniversalNodeInput {
                rec0: None,
                rec1: None,
                xmss_leaf: Some(LeafChildInput {
                    proof: &leaf_proof,
                    claims: &leaf_claims,
                    da_digest: [0; 4],
                }),
                sphincs_leaf: None,
                da_leaf: None,
                parent_xmss: &parent,
                parent_sphincs: &[],
                da_pick: DaPick::None,
                xmss_inline: None,
                sphincs_inline: None,
            };
            level1.push(prove_node(&key, &input, profile.rec1_rate, 0.0, checked).0);
        }
        for _ in 0..reps {
            let mut px = level1[0].xmss.clone();
            px.extend(&level1[1].xmss);
            let px = canon(px);
            let input = UniversalNodeInput {
                rec0: Some(level1[0].input()),
                rec1: Some(level1[1].input()),
                xmss_leaf: None,
                sphincs_leaf: None,
                da_leaf: None,
                parent_xmss: &px,
                parent_sphincs: &[],
                da_pick: DaPick::None,
                xmss_inline: None,
                sphincs_inline: None,
            };
            measures.push(prove_node(&key, &input, rate, 0.0, checked).1);
        }
    }
    report(&key, &measures);
}
