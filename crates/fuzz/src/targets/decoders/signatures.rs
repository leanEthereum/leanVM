//! `decode-signatures`: leanXMSS and leanSPHINCS keys and signatures from bytes. Decoding a fixed-size encoding is a
//! bijection, verifying garbage never panics nor accepts, and an honest signature verifies while one edited byte of
//! it, its key or its message is refused: Critical for the key or message, High (malleability) for the signature.

use crate::{Ctx, Finding, Outcome, Source, catch};
use aggregation::signers_cache::{get_lean_sphincs_signers, get_signers};

/// One edit of `bytes`: a bit flipped, or a byte set.
fn edit(bytes: &mut [u8], src: &mut Source) -> usize {
    let at = src.below(bytes.len());
    if src.bool() {
        bytes[at] ^= 1 << src.below(8);
    } else {
        bytes[at] = bytes[at].wrapping_add(src.range(1, 255) as u8);
    }
    at
}

/// The verdict of a scheme on edited bytes: `part` 0 the key, 1 the message, 2 the signature.
fn judge(accepted: bool, honest: bool, scheme: &str, part: usize, at: usize, ctx: &Ctx) -> Outcome {
    let name = ["key", "message", "signature"][part];
    if !honest {
        return Err(Finding::high(
            format!("{scheme}: an honest signature is refused"),
            String::new(),
        ));
    }
    if accepted {
        let finding = if part == 2 { Finding::high } else { Finding::critical };
        return Err(finding(
            format!("{scheme}: a signature verifies with an edited {name}"),
            format!("byte {at}"),
        ));
    }
    ctx.note(format!("{scheme} edited {name} refused"));
    Ok(())
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let panic = |(m, l): (String, String)| Finding::panic(&m, &l);
    let part = src.below(3);
    if src.bool() {
        let (pk, message, signature) = src.pick(&get_signers(2)).clone();
        let mut bytes = (pk.to_bytes().to_vec(), message.to_vec(), signature.to_bytes().to_vec());
        if src.chance(1, 4) {
            // Garbage: bijective decoding, no panic, refused.
            let pk_bytes: [u8; lean_xmss::PUB_KEY_SIZE] = src.bulk(lean_xmss::PUB_KEY_SIZE).try_into().unwrap();
            let sig_bytes: [u8; lean_xmss::SIG_SIZE] = src.bulk(lean_xmss::SIG_SIZE).try_into().unwrap();
            let (pk, sig) = catch(|| {
                (
                    lean_xmss::LeanXmssPublicKey::from_bytes(&pk_bytes),
                    lean_xmss::LeanXmssSignature::from_bytes(&sig_bytes),
                )
            })
            .map_err(panic)?;
            if pk.to_bytes() != pk_bytes || sig.to_bytes() != sig_bytes {
                return Err(Finding::medium(
                    "decode: a leanXMSS key or signature decodes non-canonically",
                    "",
                ));
            }
            if catch(|| lean_xmss::verify(&pk, &message, &sig)).map_err(panic)? {
                return Err(Finding::critical("leanXMSS: a garbage signature verifies", ""));
            }
            ctx.note("leanXMSS garbage refused");
            return Ok(());
        }
        let honest = lean_xmss::verify(&pk, &message, &signature);
        let at = edit([&mut bytes.0, &mut bytes.1, &mut bytes.2][part], src);
        let accepted = catch(|| {
            let pk = lean_xmss::LeanXmssPublicKey::from_bytes(&bytes.0.clone().try_into().unwrap());
            let sig = lean_xmss::LeanXmssSignature::from_bytes(&bytes.2.clone().try_into().unwrap());
            lean_xmss::verify(&pk, &bytes.1.clone().try_into().unwrap(), &sig)
        })
        .map_err(panic)?;
        judge(accepted, honest, "leanXMSS", part, at, ctx)
    } else {
        let (pk, message, signature) = src.pick(&get_lean_sphincs_signers(2)).clone();
        let mut bytes = (pk.to_bytes().to_vec(), message.to_vec(), signature.to_bytes().to_vec());
        if src.chance(1, 4) {
            let pk_bytes: [u8; lean_sphincs::PUB_KEY_SIZE] = src.bulk(lean_sphincs::PUB_KEY_SIZE).try_into().unwrap();
            let sig_bytes: [u8; lean_sphincs::SIG_SIZE] = src.bulk(lean_sphincs::SIG_SIZE).try_into().unwrap();
            let (pk, sig) = catch(|| {
                (
                    lean_sphincs::LeanSphincsPublicKey::from_bytes(&pk_bytes),
                    lean_sphincs::LeanSphincsSignature::from_bytes(&sig_bytes),
                )
            })
            .map_err(panic)?;
            if pk.to_bytes() != pk_bytes || sig.to_bytes() != sig_bytes {
                return Err(Finding::medium(
                    "decode: a leanSPHINCS key or signature decodes non-canonically",
                    "",
                ));
            }
            if catch(|| lean_sphincs::verify(&pk, &message, &sig)).map_err(panic)? {
                return Err(Finding::critical("leanSPHINCS: a garbage signature verifies", ""));
            }
            ctx.note("leanSPHINCS garbage refused");
            return Ok(());
        }
        let honest = lean_sphincs::verify(&pk, &message, &signature);
        let at = edit([&mut bytes.0, &mut bytes.1, &mut bytes.2][part], src);
        let accepted = catch(|| {
            let pk = lean_sphincs::LeanSphincsPublicKey::from_bytes(&bytes.0.clone().try_into().unwrap());
            let sig = lean_sphincs::LeanSphincsSignature::from_bytes(&bytes.2.clone().try_into().unwrap());
            lean_sphincs::verify(&pk, &bytes.1.clone().try_into().unwrap(), &sig)
        })
        .map_err(panic)?;
        judge(accepted, honest, "leanSPHINCS", part, at, ctx)
    }
}
