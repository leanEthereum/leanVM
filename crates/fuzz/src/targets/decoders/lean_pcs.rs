//! `decode-lean-pcs`: leanPCS claims and opening proofs from bytes. A decoded claim encodes to its bytes, and an
//! honest opening proof with one token edited, or checked against an edited claim, is refused.

use crate::mutate_proof::{Token, mutate, queries, tokens};
use crate::{Ctx, Finding, Outcome, Source, catch};
use lean_pcs::{DIGEST_BYTES, LeanPcsClaim};
use std::sync::OnceLock;

/// A claim, its opening proof and the proof's tokens.
type Opening = (LeanPcsClaim, Vec<u8>, Vec<Token>);

/// An honest opening of `2^n` words at a point, `n` the smallest two sizes, and its proof's tokens.
fn honest(n: usize) -> &'static Opening {
    static HONEST: [OnceLock<Opening>; 2] = [OnceLock::new(), OnceLock::new()];
    HONEST[n - lean_pcs::MIN_VARIABLES].get_or_init(|| {
        let mut src = Source::from_seed(n as u64);
        let words = src.bulk_u64(1 << n);
        let point: Vec<verifier::E> = (0..n).map(|_| src.scalar()).collect();
        let (claim, proof) = lean_pcs::open(lean_pcs::commit(words), &point);
        let replay = lean_pcs::replay(&claim, &proof).expect("an honest leanPCS opening verifies");
        let openings: Vec<_> = replay.paths.iter().map(|paths| queries(paths)).collect();
        let tokens = tokens(&proof, &replay.scalars, 0, &openings, DIGEST_BYTES).expect("an honest opening tokenizes");
        (claim, proof, tokens)
    })
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    if src.chance(1, 4) {
        // Garbage claims: canonical decoding, and verification without a panic.
        let bytes = if src.bool() {
            let n = src.edgy_usize(40);
            let mut bytes = vec![lean_pcs::VERSION, n as u8];
            let len = DIGEST_BYTES + 24 * (n + src.below(2));
            bytes.extend(src.bulk(len));
            bytes
        } else {
            let len = src.size(2000);
            src.bytes(len)
        };
        let Some(claim) = decode(&bytes)? else {
            ctx.note("garbage claim refused");
            return Ok(());
        };
        let len = src.edgy_usize(1 << 14);
        let proof = src.bulk(len);
        if catch(|| lean_pcs::verify(&claim, &proof)).map_err(|(m, l)| Finding::panic(&m, &l))? {
            return Err(Finding::critical(
                "soundness: a garbage leanPCS opening verifies",
                format!("{claim:?}"),
            ));
        }
        ctx.note("garbage claim decodes, its garbage proof refused");
        return Ok(());
    }
    let n = lean_pcs::MIN_VARIABLES + src.below(2);
    let (claim, proof, tokens) = honest(n);
    let (claim, proof, what) = if src.bool() {
        let (edited, what) = mutate(proof, tokens, src, None);
        (claim.clone(), edited, what)
    } else {
        let mut bytes = claim.encode();
        let at = src.below(bytes.len());
        match src.below(3) {
            0 => bytes[at] ^= 1 << src.below(8),
            1 => bytes[at] = src.u8(),
            _ => bytes.truncate(at),
        }
        let Some(edited) = decode(&bytes)? else {
            ctx.note("edited claim refused");
            return Ok(());
        };
        (edited, proof.clone(), "claim".into())
    };
    if (&claim, &proof) == (&honest(n).0, &honest(n).1) {
        return Ok(());
    }
    let context = format!("2^{n} words, edit {what}");
    if catch(|| lean_pcs::verify(&claim, &proof)).map_err(|(m, l)| Finding::panic(&m, &l).in_context(&context))? {
        return Err(Finding::critical(
            "soundness: an edited leanPCS opening verifies",
            context,
        ));
    }
    ctx.note(format!("edit {what} refused"));
    Ok(())
}

/// `LeanPcsClaim::decode`, which must not panic, and must give back the claim of exactly these bytes.
fn decode(bytes: &[u8]) -> Result<Option<LeanPcsClaim>, Finding> {
    let claim = catch(|| LeanPcsClaim::decode(bytes)).map_err(|(m, l)| Finding::panic(&m, &l))?;
    if let Some(claim) = &claim
        && claim.encode() != bytes
    {
        return Err(Finding::medium(
            "decode: a leanPCS claim decodes non-canonically",
            format!("{bytes:02x?}"),
        ));
    }
    Ok(claim)
}
