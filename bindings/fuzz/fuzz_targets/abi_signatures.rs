//! `lpq_xmss_verify` and `lpq_sphincs_verify`, the proved assembly on Linux, against the Rust verifiers
//! (`lean_xmss::verify`, `lean_sphincs::verify`) on honest signatures edited, mixed with another's key or message, and
//! passed between guard pages, with wrong lengths and null pointers now and then. The two must agree: the assembly
//! accepting what Rust refuses is critical, the reverse high.
#![no_main]

use lean_pq_abi_fuzz::*;
use lean_pq_native::{lpq_sphincs_verify, lpq_xmss_verify};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let fixtures = fixtures();
    let mut input = Input::new(data);
    let sphincs = input.chance(96);
    let list = if sphincs {
        &fixtures.sphincs
    } else {
        &fixtures.xmss
    };
    let base = &list[input.below(list.len())];
    let other = &list[input.below(list.len())];
    let (mut public_key, mut message, mut signature) = (
        base.public_key.to_vec(),
        base.message.to_vec(),
        base.signature.clone(),
    );
    match input.below(6) {
        0 => message = other.message.to_vec(),
        1 => signature = other.signature.clone(),
        // leanXMSS: the leaf index, first 4 bytes, moved.
        2 if !sphincs => signature[..4].copy_from_slice(&input.u32().to_be_bytes()),
        _ => {}
    }
    for _ in 0..input.below(3) {
        match input.below(3) {
            0 => mutate(&mut input, &mut public_key, &other.public_key),
            1 => mutate(&mut input, &mut message, &other.message),
            _ => mutate(&mut input, &mut signature, &other.signature),
        }
    }
    let lengths = (public_key.len(), message.len(), signature.len());
    let (pk, msg, sig) = (
        Arg::draw(&mut input, &public_key),
        Arg::draw(&mut input, &message),
        Arg::draw(&mut input, &signature),
    );
    let call = if sphincs {
        "lpq_sphincs_verify"
    } else {
        "lpq_xmss_verify"
    };
    // SAFETY: each non-null argument points at its length of readable bytes.
    let rc = unsafe {
        if sphincs {
            lpq_sphincs_verify(pk.ptr, pk.len, msg.ptr, msg.len, sig.ptr, sig.len)
        } else {
            lpq_xmss_verify(pk.ptr, pk.len, msg.ptr, msg.len, sig.ptr, sig.len)
        }
    };
    let error = check(rc, call);
    let well_formed = [&pk, &msg, &sig].iter().all(|a| !a.is_null_with_bytes())
        && lengths == (40, 40, if sphincs { 6772 } else { 2264 });
    let reference = well_formed
        && if sphincs {
            lean_sphincs::verify(
                &lean_sphincs::LeanSphincsPublicKey::from_bytes(
                    &public_key.clone().try_into().unwrap(),
                ),
                &message.clone().try_into().unwrap(),
                &lean_sphincs::LeanSphincsSignature::from_bytes(
                    &signature.clone().try_into().unwrap(),
                ),
            )
        } else {
            lean_xmss::verify(
                &lean_xmss::LeanXmssPublicKey::from_bytes(&public_key.clone().try_into().unwrap()),
                &message.clone().try_into().unwrap(),
                &lean_xmss::LeanXmssSignature::from_bytes(&signature.clone().try_into().unwrap()),
            )
        };
    let edited = !list.iter().any(|s| {
        (
            public_key.as_slice(),
            message.as_slice(),
            signature.as_slice(),
        ) == (&s.public_key[..], &s.message[..], &s.signature[..])
    });
    match (rc == 0, reference) {
        (true, false) => finding(
            "critical",
            format!("{call} accepts what Rust refuses (lengths {lengths:?})"),
        ),
        (false, true) => finding("high", format!("{call} refuses what Rust accepts: {error}")),
        (true, true) if edited => finding(
            "low",
            format!("{call} accepts an edited signature, as Rust does"),
        ),
        _ => {}
    }
});
