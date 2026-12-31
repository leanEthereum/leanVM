//! `decode-aggregate`: aggregate proofs and their claims from bytes. Decoding is canonical; garbage never verifies; and
//! an honest aggregate (a leanXMSS, a leanSPHINCS and a leanPCS claim and a blob, proven once per campaign) checked
//! against edited claims, or with its deferred claim or VM proof edited, is refused (Critical).

use crate::{Ctx, Finding, Outcome, Source, catch};
use aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};
use aggregation::{AggregateClaims, AggregateProof, OutputClaims};
use std::sync::OnceLock;

/// The honest aggregate, read from the campaign directory if it still verifies, else proven and written there.
fn honest(ctx: &Ctx) -> &'static (AggregateClaims, AggregateProof) {
    static HONEST: OnceLock<(AggregateClaims, AggregateProof)> = OnceLock::new();
    HONEST.get_or_init(|| {
        let (claims_path, proof_path) = (
            ctx.path("decoders/aggregate.claims"),
            ctx.path("decoders/aggregate.proof"),
        );
        if let (Ok(claims), Ok(proof)) = (std::fs::read(&claims_path), std::fs::read(&proof_path))
            && let (Some(claims), Some(proof)) =
                (AggregateClaims::from_bytes(&claims), AggregateProof::from_bytes(&proof))
            && proof.verify(&claims)
        {
            return (claims, proof);
        }
        let mut src = Source::from_seed(1);
        let point: Vec<verifier::E> = (0..lean_pcs::MIN_VARIABLES).map(|_| src.scalar()).collect();
        let opening = lean_pcs::open(lean_pcs::commit(src.bulk_u64(1 << lean_pcs::MIN_VARIABLES)), &point);
        let blob: lean_da::Blob = std::array::from_fn(|i| i as u128 * 0x9e37_79b9);
        let blobs = lean_da::BlobMatrix::build(&[blob]).expect("one blob");
        let (claims, proof, _) = aggregation::aggregate(
            &[],
            get_signers(1),
            get_lean_sphincs_signers(1),
            vec![opening],
            Some(&blobs),
            OutputClaims::All,
            verifier::MIN_LOG_INV_RATE,
        )
        .expect("an honest aggregate");
        assert!(proof.verify(&claims), "the honest aggregate verifies");
        let _ = std::fs::write(&claims_path, claims.to_bytes());
        let _ = std::fs::write(&proof_path, proof.to_bytes());
        (claims, proof)
    })
}

fn flip(bytes: &mut [u8], src: &mut Source) {
    if !bytes.is_empty() {
        let at = src.below(bytes.len());
        bytes[at] ^= 1 << src.below(8);
    }
}

/// Decodes claims, which must give back exactly their bytes.
fn decode_claims(bytes: &[u8]) -> Result<Option<AggregateClaims>, Finding> {
    let claims = catch(|| AggregateClaims::from_bytes(bytes)).map_err(|(m, l)| Finding::panic(&m, &l))?;
    if claims.as_ref().is_some_and(|c| c.to_bytes() != bytes) {
        return Err(Finding::medium(
            "decode: aggregate claims decode non-canonically",
            format!("{} bytes", bytes.len()),
        ));
    }
    Ok(claims)
}

/// Decodes a proof, which must give back exactly its bytes.
fn decode_proof(bytes: &[u8]) -> Result<Option<AggregateProof>, Finding> {
    let proof = catch(|| AggregateProof::from_bytes(bytes)).map_err(|(m, l)| Finding::panic(&m, &l))?;
    if proof.as_ref().is_some_and(|p| p.to_bytes() != bytes) {
        return Err(Finding::medium(
            "decode: an aggregate proof decodes non-canonically",
            format!("{} bytes", bytes.len()),
        ));
    }
    Ok(proof)
}

/// Whether `proof` proves `claims`, which a forgery must not.
fn refused(proof: &AggregateProof, claims: &AggregateClaims, what: &str, ctx: &Ctx) -> Outcome {
    let accepted = catch(|| proof.verify(claims)).map_err(|(m, l)| Finding::panic(&m, &l).in_context(what))?;
    if accepted {
        return Err(Finding::critical(
            format!("soundness: an aggregate verifies with {what}"),
            format!("{claims:?}"),
        ));
    }
    ctx.note(format!("{what} refused"));
    Ok(())
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if src.chance(1, 4) {
        let len = src.edgy_usize(1 << 16);
        let bytes = src.bulk(len);
        let claims = decode_claims(&bytes)?;
        let len = src.edgy_usize(1 << 16);
        let proof_bytes = src.bulk(len);
        if let (Some(claims), Some(proof)) = (
            claims.or_else(|| Some(honest(ctx).0.clone())),
            decode_proof(&proof_bytes)?,
        ) {
            refused(&proof, &claims, "a garbage proof", ctx)?;
        }
        return Ok(());
    }
    let (claims, proof) = honest(ctx);
    match src.below(3) {
        0 => {
            let mut edited = claims.clone();
            let what = match src.below(7) {
                0 if !edited.lean_xmss.is_empty() => {
                    let mut message = edited.lean_xmss[0].1;
                    flip(&mut message, src);
                    edited.lean_xmss[0].1 = message;
                    "a leanXMSS message edited"
                }
                1 if !edited.lean_sphincs.is_empty() => {
                    let mut key = edited.lean_sphincs[0].0.to_bytes();
                    flip(&mut key, src);
                    edited.lean_sphincs[0].0 = lean_sphincs::LeanSphincsPublicKey::from_bytes(&key);
                    "a leanSPHINCS key edited"
                }
                2 if !edited.lean_pcs.is_empty() => {
                    flip(&mut edited.lean_pcs[0], src);
                    "a leanPCS statement edited"
                }
                3 => {
                    match &mut edited.da_commitment {
                        Some(root) if src.bool() => flip(root, src),
                        _ => edited.da_commitment = None,
                    }
                    "the DA root edited"
                }
                4 => {
                    match src.below(3) {
                        0 => drop(edited.lean_xmss.pop()),
                        1 => drop(edited.lean_sphincs.pop()),
                        _ => drop(edited.lean_pcs.pop()),
                    }
                    "a claim dropped"
                }
                5 => {
                    if let Some(first) = edited.lean_sphincs.first().copied() {
                        edited.lean_sphincs.push(first);
                    }
                    "a claim repeated"
                }
                _ => {
                    // A claim of a key that signed nothing, in a list's order.
                    let key: [u8; lean_xmss::PUB_KEY_SIZE] = src.bulk(lean_xmss::PUB_KEY_SIZE).try_into().unwrap();
                    edited.lean_xmss.push((
                        lean_xmss::LeanXmssPublicKey::from_bytes(&key),
                        [0; lean_xmss::MESSAGE_LEN],
                    ));
                    edited.lean_xmss.sort();
                    "a foreign claim added"
                }
            };
            if &edited == claims {
                return Ok(());
            }
            let decoded = decode_claims(&edited.to_bytes())?;
            if decoded.as_ref() != Some(&edited) {
                return Err(Finding::high(
                    "decode: aggregate claims do not round-trip",
                    format!("{edited:?}"),
                ));
            }
            refused(proof, &edited, what, ctx)
        }
        _ => {
            let mut bytes = proof.to_bytes();
            // The deferred claim leads, its point and value: the shortest prefix that decodes.
            let deferred = (0..=bytes.len())
                .find(|&k| AggregateProof::from_bytes(&bytes[..k]).is_some())
                .expect("the bytes decode");
            let what = if src.bool() {
                let at = src.below(deferred);
                bytes[at] ^= 1 << src.below(8);
                "an edited deferred claim"
            } else if src.chance(3, 4) {
                let at = deferred + src.below(bytes.len() - deferred);
                bytes[at] ^= 1 << src.below(8);
                "an edited VM proof bit"
            } else {
                let mut rng = src.rng();
                bytes = crate::source::mutate(&bytes, &mut rng, None);
                "a havoc-edited proof"
            };
            match decode_proof(&bytes)? {
                Some(edited) if edited.to_bytes() != proof.to_bytes() => refused(&edited, claims, what, ctx),
                Some(_) => Ok(()),
                None => {
                    ctx.note("edited proof does not decode");
                    Ok(())
                }
            }
        }
    }
}
