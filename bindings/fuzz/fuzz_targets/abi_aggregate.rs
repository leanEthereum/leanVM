//! `lpq_aggregate_from_bytes` (the proved verifier assembly on Linux, behind the bindings' claim decoding, sorting and
//! DA commitment) against `lean_vm`'s `AggregateProof::verify` (`crates/verifier`), on honest aggregates whose bytes,
//! claims, statements and DA commitment are edited. The two must agree, a handle must return exactly the sorted
//! claims it was given and the bytes it was read from, and no edit to what it proves may verify.
#![no_main]

use lean_pq_abi_fuzz::*;
use lean_pq_native::*;
use lean_vm::{AggregateClaims, AggregateProof};
use libfuzzer_sys::fuzz_target;

/// Edits a list of records: drops, repeats, reorders, flips a byte, adds one.
fn edit<const N: usize>(input: &mut Input, list: &mut Vec<[u8; N]>, spare: &[[u8; N]]) {
    match input.below(8) {
        0 if !list.is_empty() => {
            let at = input.below(list.len());
            list.remove(at);
        }
        1 if !list.is_empty() => {
            let at = input.below(list.len());
            list.push(list[at]);
        }
        2 => list.reverse(),
        3 if !list.is_empty() => {
            let at = input.below(list.len());
            let byte = input.below(N);
            list[at][byte] ^= 1 << input.below(8);
        }
        4 if !spare.is_empty() => list.push(spare[input.below(spare.len())]),
        5 => {
            let record = input.bytes(N).try_into().unwrap();
            list.push(record)
        }
        _ => {}
    }
}

fn sorted<T: Ord + Clone>(list: &[T]) -> Vec<T> {
    let mut list = list.to_vec();
    list.sort_unstable();
    list.dedup();
    list
}

/// Claims as `lean_vm` takes them, from 80-byte records, each key decoded by `key`.
fn split<K: Ord>(records: &[[u8; 80]], key: fn(&[u8; 40]) -> K) -> Vec<(K, [u8; 40])> {
    let mut claims: Vec<_> = records
        .iter()
        .map(|r| {
            (
                key(r[..40].try_into().unwrap()),
                r[40..].try_into().unwrap(),
            )
        })
        .collect();
    claims.sort();
    claims.dedup();
    claims
}

fuzz_target!(|data: &[u8]| {
    let fixtures = fixtures();
    let mut input = Input::new(data);
    let honest = &fixtures.aggregates[input.below(fixtures.aggregates.len())];
    let other = &fixtures.aggregates[input.below(fixtures.aggregates.len())];
    let mut bytes = if input.chance(16) {
        other.bytes.clone()
    } else {
        honest.bytes.clone()
    };
    if input.chance(160) {
        mutate(&mut input, &mut bytes, &other.bytes);
    }
    let (mut xmss, mut sphincs, mut statements) = (
        honest.xmss.clone(),
        honest.sphincs.clone(),
        honest.statements.clone(),
    );
    let mut da: Vec<u8> = honest.da.map_or_else(Vec::new, |d| d.to_vec());
    for _ in 0..input.below(3) {
        match input.below(5) {
            0 => edit(&mut input, &mut xmss, &other.xmss),
            1 => edit(&mut input, &mut sphincs, &other.sphincs),
            2 => edit(&mut input, &mut statements, &other.statements),
            3 => std::mem::swap(&mut xmss, &mut sphincs),
            _ => match input.below(4) {
                0 => da.clear(),
                1 => da = other.da.map_or_else(|| input.bytes(40), |d| d.to_vec()),
                2 if !da.is_empty() => {
                    let at = input.below(da.len());
                    da[at] ^= 1;
                }
                _ => {
                    let len = input.pick(&[39, 41, 40]);
                    da = input.bytes(len)
                }
            },
        }
    }
    let args = (
        Arg::draw(&mut input, &bytes),
        Arg::draw(&mut input, &xmss.concat()),
        Arg::draw(&mut input, &sphincs.concat()),
        Arg::draw(&mut input, &statements.concat()),
        Arg::draw(&mut input, &da),
    );
    let mut out = std::ptr::null_mut();
    // SAFETY: each non-null argument points at its length of readable bytes, each count of records matching it.
    let rc = unsafe {
        lpq_aggregate_from_bytes(
            args.0.ptr,
            args.0.len,
            args.1.ptr,
            xmss.len(),
            args.2.ptr,
            sphincs.len(),
            args.3.ptr,
            statements.len(),
            args.4.ptr,
            args.4.len,
            &mut out,
        )
    };
    let error = check(rc, "lpq_aggregate_from_bytes");
    let nulls = [&args.0, &args.1, &args.2, &args.3, &args.4]
        .iter()
        .any(|a| a.is_null_with_bytes());
    let claims = AggregateClaims {
        lean_xmss: split(&xmss, lean_xmss::LeanXmssPublicKey::from_bytes),
        lean_sphincs: split(&sphincs, lean_sphincs::LeanSphincsPublicKey::from_bytes),
        lean_pcs: sorted(&statements),
        da_commitment: da.clone().try_into().ok(),
    };
    let reference = !nulls
        && (da.is_empty() || da.len() == 40)
        && AggregateProof::from_bytes(&bytes).is_some_and(|proof| proof.verify(&claims));
    let what = || format!("{} bytes, edited {}", bytes.len(), bytes != honest.bytes);
    match (rc == 0, reference) {
        (true, false) => finding(
            "critical",
            format!("the ABI accepts what crates/verifier refuses: {}", what()),
        ),
        (false, true) => finding(
            "high",
            format!(
                "the ABI refuses what crates/verifier accepts: {error}; {}",
                what()
            ),
        ),
        _ => {}
    }
    if rc != 0 {
        return;
    }
    // Accepted: it must be an honest aggregate, read back as given.
    let proved = (
        sorted(&xmss),
        sorted(&sphincs),
        sorted(&statements),
        claims.da_commitment,
    );
    let same_statement = |h: &Honest| {
        (
            h.xmss.clone(),
            h.sphincs.clone(),
            h.statements.clone(),
            h.da,
        ) == proved
    };
    if !fixtures.aggregates.iter().any(same_statement) {
        finding(
            "critical",
            format!(
                "an aggregate verifies for claims no honest aggregate proves: {}",
                what()
            ),
        );
    }
    if !fixtures.aggregates.iter().any(|h| h.bytes == bytes) {
        finding("medium", format!("edited bytes verify: {}", what()));
    }
    let read = |f: unsafe extern "C" fn(*mut AggregateHandle, *mut LpqBuffer) -> i32,
                name: &str| {
        let mut buffer = out_buffer();
        // SAFETY: `out` is a live handle and `buffer` writable.
        check(unsafe { f(out, &mut buffer) }, name);
        unsafe { take(buffer) }
    };
    let got = (
        read(lpq_aggregate_xmss_claims, "lpq_aggregate_xmss_claims"),
        read(lpq_aggregate_sphincs_claims, "lpq_aggregate_sphincs_claims"),
        read(
            lpq_aggregate_leanpcs_statements,
            "lpq_aggregate_leanpcs_statements",
        ),
        read(lpq_aggregate_da_commitment, "lpq_aggregate_da_commitment"),
        read(lpq_aggregate_to_bytes, "lpq_aggregate_to_bytes"),
    );
    let want = (
        proved.0.concat(),
        proved.1.concat(),
        proved.2.concat(),
        da.clone(),
        bytes.clone(),
    );
    if got != want {
        finding(
            "high",
            "an accepted aggregate reads back other claims or bytes than it was given",
        );
    }
    // SAFETY: the handle the call returned, destroyed once.
    unsafe { lpq_aggregate_destroy(out) };
});
