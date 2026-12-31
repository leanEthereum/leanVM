//! `aggregate-api`: one adversarial edit of a small valid node. An invalid signature or opening proof gives its error,
//! a malformed request `InvalidInput`, and a forged child an error: an aggregate over anything invalid never verifies.
//! A leaf that lies about its deferred value, which the guest does not check, proves, but its proof never verifies.

use super::fixtures::Fixtures;
use super::{Inputs, Node, distinct, element, fixtures, kind, openings};
use crate::{Ctx, Finding, Outcome, Source};
use aggregation::{AggregateClaims, AggregateError, AggregateProof, MAX_RECURSIONS};

/// What the edited node must give.
enum Expect {
    /// Valid inputs: a proof of the claims they cover.
    Valid,
    /// This error.
    Error(AggregateError),
    /// Any error. `true` when only a child's proof bytes are forged, its claims its own.
    Invalid(bool),
    /// A proof that does not verify, or an error.
    Unverified,
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let f = fixtures(ctx)?;
    let mut inputs = Inputs {
        rate: src.range(aggregation::MIN_LOG_INV_RATE, aggregation::MAX_LOG_INV_RATE),
        ..Default::default()
    };
    let n_xmss = src.size(4);
    inputs.xmss = distinct(src, &f.xmss, n_xmss);
    let n_sphincs = src.size(3);
    inputs.sphincs = distinct(src, &f.sphincs, n_sphincs);
    let n_pcs = if src.chance(1, 3) { src.range(1, 3) } else { 0 };
    inputs.lean_pcs = openings(src, n_pcs);
    for _ in 0..src.size(2) {
        inputs.children.push(f.children[src.below(f.children.len())].clone());
    }
    let (what, expect) = edit(src, f, &mut inputs);
    ctx.note(what.clone());
    judge(ctx, &inputs, &what, expect)
}

fn flip(src: &mut Source, bytes: &mut [u8]) {
    if !bytes.is_empty() {
        let i = src.below(bytes.len());
        bytes[i] ^= 1 << src.below(8);
    }
}

fn signature(valid: bool) -> Expect {
    if valid {
        Expect::Valid
    } else {
        Expect::Error(AggregateError::InvalidSignature)
    }
}

fn invalid_input(why: &'static str) -> Expect {
    Expect::Error(AggregateError::InvalidInput(why))
}

/// Edit `inputs` one way, returning the edit's name and what it must give.
fn edit(src: &mut Source, f: &Fixtures, inputs: &mut Inputs) -> (String, Expect) {
    match src.below(16) {
        0 if !inputs.xmss.is_empty() => {
            let i = src.below(inputs.xmss.len());
            let (pk, message, sig) = &mut inputs.xmss[i];
            let mut bytes = sig.to_bytes();
            flip(src, &mut bytes);
            *sig = lean_xmss::LeanXmssSignature::from_bytes(&bytes);
            (
                "leanXMSS signature bit".into(),
                signature(lean_xmss::verify(pk, message, sig)),
            )
        }
        1 if !inputs.sphincs.is_empty() => {
            let i = src.below(inputs.sphincs.len());
            let (pk, message, sig) = &mut inputs.sphincs[i];
            let mut bytes = sig.to_bytes();
            flip(src, &mut bytes);
            *sig = lean_sphincs::LeanSphincsSignature::from_bytes(&bytes);
            (
                "leanSPHINCS signature bit".into(),
                signature(lean_sphincs::verify(pk, message, sig)),
            )
        }
        2 if !inputs.xmss.is_empty() => {
            let i = src.below(inputs.xmss.len());
            let other = f.xmss[src.below(f.xmss.len())].0;
            let (pk, message, sig) = &mut inputs.xmss[i];
            if src.bool() {
                flip(src, message);
            } else {
                *pk = other;
            }
            let valid = lean_xmss::verify(pk, message, sig);
            let claim = (*pk, *message);
            // Of two signatures on one claim, the first given is used: an earlier valid one makes this one unused.
            let shadowed = inputs.xmss[..i].iter().any(|(pk, m, _)| (*pk, *m) == claim);
            ("leanXMSS key or message".into(), signature(valid || shadowed))
        }
        3 if !inputs.sphincs.is_empty() => {
            let i = src.below(inputs.sphincs.len());
            let other = f.sphincs[src.below(f.sphincs.len())].0;
            let (pk, message, sig) = &mut inputs.sphincs[i];
            if src.bool() {
                flip(src, message);
            } else {
                *pk = other;
            }
            let valid = lean_sphincs::verify(pk, message, sig);
            let claim = (*pk, *message);
            // Of two signatures on one claim, the first given is used: an earlier valid one makes this one unused.
            let shadowed = inputs.sphincs[..i].iter().any(|(pk, m, _)| (*pk, *m) == claim);
            ("leanSPHINCS key or message".into(), signature(valid || shadowed))
        }
        4 | 5 if !inputs.lean_pcs.is_empty() => {
            let i = src.below(inputs.lean_pcs.len());
            let edit = src.below(4);
            let (claim, proof) = &mut inputs.lean_pcs[i];
            let what = match edit {
                0 => {
                    flip(src, proof);
                    "proof bit"
                }
                1 => {
                    claim.value = element(src);
                    "value"
                }
                2 => {
                    let j = src.below(claim.point.len());
                    claim.point[j] = element(src);
                    "point"
                }
                _ => {
                    flip(src, &mut claim.commitment.root.0);
                    "root"
                }
            };
            let expect = if lean_pcs::verify(claim, proof) {
                Expect::Valid
            } else {
                Expect::Error(AggregateError::InvalidOpeningProof)
            };
            (format!("leanPCS opening {what}"), expect)
        }
        6..=8 if !inputs.children.is_empty() => forge_child(src, f, inputs),
        9 => {
            inputs.rate = *src.pick(&[0, 5, 6, usize::MAX]);
            ("rate out of range".into(), invalid_input("log_inv_rate out of range"))
        }
        10 => {
            let child = &f.children[src.below(f.children.len())];
            inputs.children = vec![child.clone(); MAX_RECURSIONS + 1 + src.below(4)];
            (
                "too many children".into(),
                invalid_input("more than MAX_RECURSIONS children"),
            )
        }
        11 => {
            let extra = lean_pcs::MAX_CLAIMS_PER_STATEMENT + 1 - inputs.lean_pcs.len();
            inputs.lean_pcs.extend(openings(src, extra));
            (
                "too many leanPCS claims".into(),
                invalid_input("a leanPCS statement takes at most 64 claims"),
            )
        }
        12 => declare(src, f, inputs),
        13 => {
            inputs.lean_pcs = openings(src, lean_pcs::MAX_CLAIMS_PER_STATEMENT);
            if inputs.xmss.is_empty() && inputs.sphincs.is_empty() && inputs.children.is_empty() {
                inputs.xmss.push(f.xmss[src.below(f.xmss.len())].clone());
            }
            assert!(inputs.weight() > NODE_BUDGET);
            // Were the check gone, the node would only run, not prove.
            aggregation::fuzzing::execute_next();
            (
                "over the size budget".into(),
                invalid_input("the node exceeds the size budget"),
            )
        }
        14 => lying_leaf(src, f, inputs),
        _ => {
            let mut child = f.children[src.below(f.children.len())].clone();
            child.0.lean_xmss.reverse();
            child.0.lean_sphincs.reverse();
            child.0.lean_pcs.reverse();
            let c = &child.0;
            let sorted = c.lean_xmss.len() < 2 && c.lean_sphincs.len() < 2 && c.lean_pcs.len() < 2;
            inputs.children.push(child);
            let expect = if sorted {
                Expect::Valid
            } else {
                Expect::Error(AggregateError::InvalidChild)
            };
            ("an unsorted child".into(), expect)
        }
    }
}

/// `aggregate`'s documented budget.
const NODE_BUDGET: usize = 800_000;

/// A leaf whose deferred value is not the bytecode's: the node itself, or a child of it.
fn lying_leaf(src: &mut Source, f: &Fixtures, inputs: &mut Inputs) -> (String, Expect) {
    let delta = match element(src) {
        verifier::E::ZERO => verifier::E::ONE,
        delta => delta,
    };
    aggregation::fuzzing::lie_in_next_leaf(delta.into());
    if src.bool() {
        inputs.children.clear();
        return ("a leaf's deferred value".into(), Expect::Unverified);
    }
    let leaf = Inputs {
        xmss: vec![f.xmss[src.below(f.xmss.len())].clone()],
        rate: inputs.rate,
        ..Default::default()
    };
    match leaf.aggregate() {
        Ok(node) => {
            inputs.children.push(node);
            (
                "a child's deferred value".into(),
                Expect::Error(AggregateError::InvalidChild),
            )
        }
        // The guest refuses the lie itself: the node is the honest one.
        Err(e) => (format!("a lying leaf: {}", kind(&e)), Expect::Valid),
    }
}

/// A child whose proof, claims or DA root are not its own.
fn forge_child(src: &mut Source, f: &Fixtures, inputs: &mut Inputs) -> (String, Expect) {
    let i = src.below(inputs.children.len());
    let honest = inputs.children[i].0.clone();
    let edit = src.below(9);
    let mut false_claim = false;
    let (claims, proof) = &mut inputs.children[i];
    let what = match edit {
        0 | 1 => {
            let mut bytes = proof.to_bytes();
            for _ in 0..1 + src.size(3) {
                flip(src, &mut bytes);
            }
            *proof = AggregateProof::from_bytes(&bytes).expect("the length is kept");
            "proof bits"
        }
        2 => {
            *proof = f.children[src.below(f.children.len())].1.clone();
            "another child's proof"
        }
        3 => {
            let (pk, message, _) = &f.xmss[src.below(f.xmss.len())];
            claims.lean_xmss.push((*pk, *message));
            "a leanXMSS claim added"
        }
        4 => {
            if !claims.lean_xmss.is_empty() {
                claims.lean_xmss.remove(src.below(claims.lean_xmss.len()));
            } else if !claims.lean_sphincs.is_empty() {
                claims.lean_sphincs.remove(src.below(claims.lean_sphincs.len()));
            } else if !claims.lean_pcs.is_empty() {
                claims.lean_pcs.remove(src.below(claims.lean_pcs.len()));
            }
            "a claim dropped"
        }
        5 => {
            claims.lean_pcs.push(src.array());
            "a leanPCS statement added"
        }
        6 => {
            claims.da_commitment = match claims.da_commitment {
                Some(_) if src.bool() => None,
                _ => Some(src.array()),
            };
            "another DA root"
        }
        7 => {
            if !claims.lean_xmss.is_empty() {
                let j = src.below(claims.lean_xmss.len());
                claims.lean_xmss[j].1[src.below(32)] ^= 1;
            }
            "a leanXMSS claim's message"
        }
        _ => {
            // The deferred claim leads the bytes: each coordinate of its point, then its value, 24 bytes each.
            let vars = aggregation::unified_guest().stacked_bytecode().len().trailing_zeros() as usize;
            let mut bytes = proof.to_bytes();
            let (point, value) = bytes[..(vars + 1) * 24].split_at_mut(vars * 24);
            // An edited point can keep the value: only an edited value is sure to make the claim false.
            false_claim = src.bool();
            flip(src, if false_claim { value } else { point });
            *proof = AggregateProof::from_bytes(&bytes).expect("the length is kept");
            "its deferred claim's bits"
        }
    };
    super::sort(claims);
    let expect = if proof.verify(claims) {
        Expect::Valid
    } else if false_claim {
        // Its value is recomputed from its point before anything is proved.
        Expect::Error(AggregateError::InvalidChild)
    } else {
        Expect::Invalid(*claims == honest)
    };
    (format!("forged child: {what}"), expect)
}

/// An `OutputClaims::Only` the inputs do not back, or not sorted.
fn declare(src: &mut Source, f: &Fixtures, inputs: &mut Inputs) -> (String, Expect) {
    let mut only = inputs.all_claims();
    let edit = src.below(4);
    let (what, expect) = match edit {
        0 if only.lean_xmss.len() >= 2 => {
            only.lean_xmss.reverse();
            (
                "unsorted",
                invalid_input("the requested claim lists are not strictly sorted"),
            )
        }
        1 => {
            match f.xmss.iter().find(|(pk, m, _)| !only.lean_xmss.contains(&(*pk, *m))) {
                Some((pk, m, _)) => only.lean_xmss.push((*pk, *m)),
                None => only.lean_pcs.push(src.array()),
            }
            super::sort(&mut only);
            ("an uncovered claim", Expect::Invalid(false))
        }
        2 if inputs.blobs.is_empty() => {
            only.da_commitment = Some(src.array());
            (
                "an uncovered DA root",
                invalid_input("the requested DA root is not a child's"),
            )
        }
        _ => {
            inputs.blobs = vec![src.u64()];
            only.da_commitment = None;
            (
                "no DA root with blobs",
                invalid_input("a node with blobs publishes their root"),
            )
        }
    };
    inputs.only = Some(only);
    (format!("declared: {what}"), expect)
}

fn judge(ctx: &Ctx, inputs: &Inputs, what: &str, expect: Expect) -> Outcome {
    let result = inputs.aggregate();
    if let Err(e) = &result {
        ctx.note(format!("{what}: {}", kind(e)));
    }
    let detail = || format!("{what}: {}, got {:?}", inputs.describe(), result.as_ref().err());
    match (expect, &result) {
        (Expect::Unverified, Ok((claims, proof))) if proof.verify(claims) => Err(Finding::critical(
            format!("api: {what}: a false deferred claim verifies"),
            detail(),
        )),
        (Expect::Unverified, _) => Ok(()),
        (Expect::Valid, Ok((claims, proof))) if !proof.verify(claims) => Err(Finding::high(
            format!("api: {what}: a valid node does not verify"),
            detail(),
        )),
        (Expect::Valid, Ok(_)) | (Expect::Invalid(_), Err(_)) => Ok(()),
        (Expect::Valid, Err(e)) => Err(Finding::high(
            format!("api: {what}: a valid node fails with {}", kind(e)),
            detail(),
        )),
        (Expect::Error(want), Err(e)) if *e == want => Ok(()),
        (Expect::Error(want), Err(e)) => Err(Finding::medium(
            format!("api: {what}: {} instead of {}", kind(e), kind(&want)),
            detail(),
        )),
        // A child the node should have refused still has its claims.
        (Expect::Error(want), Ok(node)) => accepted(inputs, what, node, want == AggregateError::InvalidChild, detail()),
        (Expect::Invalid(own_claims), Ok(node)) => accepted(inputs, what, node, own_claims, detail()),
    }
}

/// An aggregate over an invalid input: Critical if it verifies, unless only a child's proof bytes were forged (High:
/// the guest and the native verifier disagree on a child, its claims still true) or it answers an invalid
/// `OutputClaims::Only` of valid inputs with claims they cover (Medium: the request should have failed).
fn accepted(inputs: &Inputs, what: &str, (claims, proof): &Node, own_claims: bool, detail: String) -> Outcome {
    if !proof.verify(claims) {
        return Err(Finding::medium(
            format!("api: {what}: an invalid input gives a proof that does not verify"),
            detail,
        ));
    }
    if own_claims {
        return Err(Finding::high(
            format!("api: {what}: the guest accepts a child the native verifier refuses"),
            detail,
        ));
    }
    if let Some(requested) = &inputs.only
        && within(claims, &inputs.all_claims())
    {
        return Err(if within(claims, requested) && count(claims) < count(requested) {
            Finding::medium("api: returned fewer claims than requested", detail)
        } else {
            Finding::medium(format!("api: {what}: an invalid request gives covered claims"), detail)
        });
    }
    Err(Finding::critical(
        format!("api: {what}: an aggregate over an invalid input verifies"),
        detail,
    ))
}

/// Whether every claim of `a` is one of `b`'s, and `a`'s DA root is `b`'s or none.
fn within(a: &AggregateClaims, b: &AggregateClaims) -> bool {
    a.lean_xmss.iter().all(|c| b.lean_xmss.contains(c))
        && a.lean_sphincs.iter().all(|c| b.lean_sphincs.contains(c))
        && a.lean_pcs.iter().all(|c| b.lean_pcs.contains(c))
        && (a.da_commitment.is_none() || a.da_commitment == b.da_commitment)
}

fn count(c: &AggregateClaims) -> usize {
    c.lean_xmss.len() + c.lean_sphincs.len() + c.lean_pcs.len() + usize::from(c.da_commitment.is_some())
}
