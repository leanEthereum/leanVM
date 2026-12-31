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
    let part = src.below(3);
    // One case against a scheme's module, its key and signature types, its name and its honest signatures.
    macro_rules! case {
        ($scheme:ident, $pk:ident, $sig:ident, $name:literal, $signers:expr) => {{
            let (pk, message, signature) = src.pick(&$signers).clone();
            let mut bytes = (pk.to_bytes(), message, signature.to_bytes());
            if src.chance(1, 4) {
                // Garbage: bijective decoding, no panic, refused.
                let pk_bytes: [u8; $scheme::PUB_KEY_SIZE] = src.bulk($scheme::PUB_KEY_SIZE).try_into().unwrap();
                let sig_bytes: [u8; $scheme::SIG_SIZE] = src.bulk($scheme::SIG_SIZE).try_into().unwrap();
                let (pk, sig) = catch(|| {
                    (
                        $scheme::$pk::from_bytes(&pk_bytes),
                        $scheme::$sig::from_bytes(&sig_bytes),
                    )
                })?;
                if pk.to_bytes() != pk_bytes || sig.to_bytes() != sig_bytes {
                    return Err(Finding::medium(
                        concat!("decode: a ", $name, " key or signature decodes non-canonically"),
                        "",
                    ));
                }
                if catch(|| $scheme::verify(&pk, &message, &sig))? {
                    return Err(Finding::critical(concat!($name, ": a garbage signature verifies"), ""));
                }
                ctx.note(concat!($name, " garbage refused"));
                return Ok(());
            }
            let honest = $scheme::verify(&pk, &message, &signature);
            let at = edit([&mut bytes.0[..], &mut bytes.1[..], &mut bytes.2[..]][part], src);
            let accepted = catch(|| {
                let (pk, sig) = ($scheme::$pk::from_bytes(&bytes.0), $scheme::$sig::from_bytes(&bytes.2));
                $scheme::verify(&pk, &bytes.1, &sig)
            })?;
            judge(accepted, honest, $name, part, at, ctx)
        }};
    }
    if src.bool() {
        case! { lean_xmss, LeanXmssPublicKey, LeanXmssSignature, "leanXMSS", get_signers(2) }
    } else {
        case! { lean_sphincs, LeanSphincsPublicKey, LeanSphincsSignature, "leanSPHINCS", get_lean_sphincs_signers(2) }
    }
}
