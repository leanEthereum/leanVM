//! Known answers of the deployed Rust for `Guest/Statement/LeanVmGuest.lean`, at the guest's real shape: the
//! claim lists' digests, the DA list's, the statement's digest under the
//! deployed IV, and a batching of two children with true claims on the guest's stacked
//! bytecode (`aggregate_deferred_claims`, its sumcheck over all `bytecode_vars()` variables), as
//! `tests/GuestTests/Spec/NodeVectors.lean`. The successor of the BLAKE2s-era
//! `node_spec_vectors`; the Lean checks (`#guard`s against the Spec definitions, and the mutations)
//! are hand-written in `tests/GuestTests/Protocol/Typed.lean`'s section `LeanVMTests.Spec.Node`.

use super::*;
use lean_sphincs::LeanSphincsPublicKey;
use lean_xmss::LeanXmssPublicKey;
use lean_vm_core::StableProver;
use lean_vm_core::cpu::{from_scalar, to_scalar};
use primitives::field::F128;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use std::fmt::Write as _;

fn element(rng: &mut StdRng) -> F128 {
    F128::new(rng.random(), rng.random())
}

fn elements(rng: &mut StdRng, len: usize) -> Vec<F128> {
    (0..len).map(|_| element(rng)).collect()
}

fn e(x: F128) -> String {
    format!("e 0x{:x} 0x{:x}", x.c0, x.c1)
}

fn es(xs: &[F128]) -> String {
    format!("[{}]", xs.iter().map(|&x| e(x)).collect::<Vec<_>>().join(",\n    "))
}

/// A 32-byte digest as the Spec's four little-endian lanes.
fn digest(d: &[u8; 32]) -> String {
    let lanes: Vec<String> = (0..4)
        .map(|i| format!("0x{:016x}", u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap())))
        .collect();
    format!("#v[{}]", lanes.join(", "))
}

/// Two cells as a digest (`digestHalves`' inverse).
fn cells_digest(c: &[F128; 2]) -> String {
    format!("#v[0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}]", c[0].c0, c[0].c1, c[1].c0, c[1].c1)
}

/// Bytes as a vector of them.
fn byte_vector(bytes: &[u8]) -> String {
    let bytes: Vec<String> = bytes.iter().map(|b| format!("0x{b:02x}")).collect();
    format!("#v[{}]", bytes.join(", "))
}

/// A claim: its key's bytes, then its message's.
fn claim(pk: &[u8; 36], message: &[u8; 36]) -> String {
    format!("(⟨{}⟩, ⟨{}⟩)", byte_vector(pk), byte_vector(message))
}

fn bytes<const N: usize>(rng: &mut StdRng) -> [u8; N] {
    let mut b = [0u8; N];
    rng.fill(&mut b);
    b
}

pub fn file() -> File {
    let mut rng = StdRng::seed_from_u64(0x6c65_616e_766d);
    let kbcv = bytecode_vars();

    // Claims as raw keys: the root and parameter halves the lists hash.
    let xmss: Vec<([u8; 36], [u8; 36])> = (0..3).map(|_| (bytes(&mut rng), bytes(&mut rng))).collect();
    let sphincs: Vec<([u8; 36], [u8; 36])> = (0..2).map(|_| (bytes(&mut rng), bytes(&mut rng))).collect();
    let xmss_typed: Vec<LeanXmssClaim> = xmss
        .iter()
        .map(|(pk, m)| {
            let key = LeanXmssPublicKey::from_bytes(pk);
            assert_eq!(&key.to_bytes(), pk);
            (key, *m)
        })
        .collect();
    let sphincs_typed: Vec<LeanSphincsClaim> = sphincs
        .iter()
        .map(|(pk, m)| {
            let key = LeanSphincsPublicKey::from_bytes(pk);
            assert_eq!(&key.to_bytes(), pk);
            (key, *m)
        })
        .collect();
    let xmss_digest = claim_list_digest(xmss_typed.iter().map(lean_xmss_claim_cells));
    let sphincs_digest = claim_list_digest(sphincs_typed.iter().map(lean_sphincs_claim_cells));
    // The first claim's cells in each list, and the five cells the list hashes for it.
    let xmss_cells = lean_xmss_claim_input(&xmss_typed[0]);
    let sphincs_cells = lean_sphincs_claim_input(&sphincs_typed[0]);
    let xmss_claim = lean_xmss_claim_cells(&xmss_typed[0]);
    let sphincs_claim = lean_sphincs_claim_cells(&sphincs_typed[0]);
    let root: [u8; 32] = bytes(&mut rng);
    let challenge = from_scalar(verifier::da::membership_challenge(&root));
    let da = verifier::da::digest(Some(root));

    // A deferred claim of the guest's shape, its value arbitrary (the digest does not care).
    let defer = DeferredBytecodeClaim {
        bytecode_point: elements(&mut rng, kbcv),
        bytecode_value: element(&mut rng),
    };
    let iv = fiat_shamir_iv_scalars();
    let claims = AggregateClaims { lean_xmss: xmss_typed, lean_sphincs: sphincs_typed, da_commitment: Some(root) };
    let statement = statement_digest(&claims, &defer);

    // Two children with true claims on the stacked bytecode: each one's public input and fresh claim.
    let subproofs: Vec<([F128; 2], DeferredBytecodeClaim)> = (0..2)
        .map(|_| {
            let point = elements(&mut rng, kbcv);
            let scalars: Vec<_> = point.iter().map(to_scalar).collect();
            let value = from_scalar(unified_guest().bytecode().evaluate(&scalars).unwrap());
            let canonical = |rng: &mut StdRng| F128::new(rng.random(), rng.random());
            let public_input = [canonical(&mut rng), canonical(&mut rng)];
            (public_input, DeferredBytecodeClaim { bytecode_point: point, bytecode_value: value })
        })
        .collect();
    let carried: Vec<DeferredBytecodeClaim> = (0..2)
        .map(|_| DeferredBytecodeClaim::recompute(elements(&mut rng, kbcv)))
        .collect();
    // Each child's fresh claim, then its carried one: the batch's order, which its sums follow.
    let public_inputs: Vec<[F128; 2]> = subproofs.iter().map(|(public_input, _)| *public_input).collect();
    let claims: Vec<DeferredBytecodeClaim> = subproofs
        .iter()
        .zip(&carried)
        .flat_map(|((_, fresh), carried)| [fresh.clone(), carried.clone()])
        .collect();
    let points: Vec<Vec<F128>> = claims.iter().map(|claim| claim.bytecode_point.clone()).collect();
    <StableProver as isa::Prover>::init();
    let sums = bytecode_sums::<StableProver>(&points);
    let (hints, batched) = aggregate_deferred_claims::<StableProver>(&public_inputs, &claims, sums);
    let hint = |name: &str| &hints.iter().find(|(n, _)| *n == name).unwrap().1;
    let msgs = hint("bc_sumcheck_msgs");
    let star = hint("bc_star_hint");
    assert_eq!(star.len(), 1);
    // The batching challenge's grind nonce, then each round's `(g1, g_inf)`: a degree-two round grinds nothing.
    assert!(BATCH_LAM_GRIND_BITS > 0 && fiat_shamir_prover::grinding_bits(2) == 0);
    assert_eq!(msgs.len(), 1 + 2 * kbcv);
    let (nonce, msgs) = (msgs[0], &msgs[1..]);

    let mut out = format!(
        "/-\n  GuestTests.Spec.NodeVectors\n\n  Generated by `guest-export` (apps/aggregation/scripts/guest-export) from leanVM; do not edit.\n  \
         The deployed Rust's encodings and batching on random inputs at the guest's shape\n  \
         (`bytecode_vars = {kbcv}`), which `Node.lean` checks against the Spec.\n-/\n\n\
         import Guest.Statement.LeanVmGuest\nimport LeanXmss.Scheme\nimport Sphincs.Statement.LeanSphincs\nimport LeanDa.Scheme\nimport Spec.Common.Fast.Keccak\nimport Zkvm.Facts.Verifier\n\nnamespace LeanVMTests.Spec.NodeVectors\n\n\
         open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node Common\n  Common.Parameters\n\n\
         /-- A field element from its limbs. -/\n\
         def e (c0 c1 : Nat) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1)\n\n"
    );
    let list = |items: Vec<String>| format!("[{}]", items.join(",\n  "));
    writeln!(out, "/-- The deployed IV (`fiat_shamir_iv`). -/\ndef iv : Digest256 := {}\n", cells_digest(&iv)).unwrap();
    writeln!(
        out,
        "/-- leanXMSS claims. -/\ndef xmss : List LeanXmssClaim :=\n  {}\n",
        list(xmss.iter().map(|(pk, m)| claim(pk, m)).collect())
    )
    .unwrap();
    writeln!(out, "def xmssListDigest : Digest256 := {}\n", cells_digest(&xmss_digest)).unwrap();
    writeln!(out, "/-- The first claim's cells (`lean_xmss_claim_input`). -/\ndef xmssCells : List E :=\n  {}\n", es(&xmss_cells))
        .unwrap();
    writeln!(out, "/-- The first claim as a statement carries it (`lean_xmss_claim_cells`). -/\ndef xmssClaim : List E :=\n  {}\n", es(&xmss_claim))
        .unwrap();
    writeln!(
        out,
        "/-- leanSPHINCS claims. -/\ndef sphincs : List LeanSphincsClaim :=\n  {}\n",
        list(sphincs.iter().map(|(pk, m)| claim(pk, m)).collect())
    )
    .unwrap();
    writeln!(out, "def sphincsListDigest : Digest256 := {}\n", cells_digest(&sphincs_digest)).unwrap();
    writeln!(out, "/-- The first claim's cells (`lean_sphincs_claim_input`). -/\ndef sphincsCells : List E :=\n  {}\n", es(&sphincs_cells))
        .unwrap();
    writeln!(out, "/-- The first claim as a statement carries it (`lean_sphincs_claim_cells`). -/\ndef sphincsClaim : List E :=\n  {}\n", es(&sphincs_claim))
        .unwrap();
    writeln!(
        out,
        "/-- A DA claim: a root with the membership challenge the Rust derives from it. -/\ndef daClaim : DaClaim := ⟨{}, {}⟩\n",
        digest(&root),
        e(challenge)
    )
    .unwrap();
    writeln!(out, "/-- The statement's DA field for it (`verifier::da::digest`). -/\ndef daDigest : Digest256 := {}\n", digest(&da)).unwrap();
    writeln!(out, "/-- The statement's DA field without a root. -/\ndef daNone : Digest256 := {}\n", digest(&verifier::da::digest(None))).unwrap();
    writeln!(
        out,
        "/-- A deferred claim of the guest's shape. -/\ndef defer : BytecodeClaim :=\n  ⟨{},\n   {}⟩\n",
        es(&defer.bytecode_point),
        e(defer.bytecode_value)
    )
    .unwrap();
    writeln!(
        out,
        "/-- `statement_digest` of the claims and `defer` under `iv`. -/\ndef statementDigest : Digest256 := {}\n",
        cells_digest(&statement)
    )
    .unwrap();
    let children: Vec<String> = subproofs
        .iter()
        .zip(&carried)
        .map(|((public_input, s), c)| {
            format!(
                "⟨{},\n   ⟨{},\n    {}⟩,\n   ⟨{},\n    {}⟩⟩",
                cells_digest(public_input),
                es(&s.bytecode_point),
                e(s.bytecode_value),
                es(&c.bytecode_point),
                e(c.bytecode_value)
            )
        })
        .collect();
    writeln!(
        out,
        "/-- Two children, true claims on the guest's stacked bytecode. -/\ndef children : List ChildClaims :=\n  {}\n",
        list(children)
    )
    .unwrap();
    let rounds: Vec<String> = msgs.chunks(2).map(|p| format!("({}, {})", e(p[0]), e(p[1]))).collect();
    writeln!(
        out,
        "/-- The Rust's batching hints (`bc_sumcheck_msgs`, `bc_star_hint`). -/\ndef hints : BatchingHints where\n  lambdaGrindNonce := {}\n  sumcheckMessages :=\n  {}\n  finalBytecodeValue := {}\n",
        e(nonce),
        list(rounds),
        e(star[0])
    )
    .unwrap();
    writeln!(
        out,
        "/-- The claim the batching defers. -/\ndef batched : BytecodeClaim :=\n  ⟨{},\n   {}⟩\n",
        es(&batched.bytecode_point),
        e(batched.bytecode_value)
    )
    .unwrap();
    out.push_str("end LeanVMTests.Spec.NodeVectors\n");
    File {
        path: "tests/GuestTests/Spec/NodeVectors.lean".into(),
        text: out,
    }
}
