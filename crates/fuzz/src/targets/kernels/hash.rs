//! Keccak-256 and SHAKE256: the `keccak256` crate's one-shot, streaming, batched and secret-input hashes, the
//! verifier's sponge and leanPCS's digest against `sha3`; the batched permutation and the grind against the single.

use super::reference::{keccak256, shake256};
use super::{all, words};
use crate::{Ctx, Outcome, Source};
use keccak256::RATE;

/// A length, often at a block boundary.
fn len(src: &mut Source, max: usize) -> usize {
    match src.below(3) {
        0 => (src.range(0, 3) * RATE + src.range(0, 2)).saturating_sub(1).min(max),
        _ => src.size(max),
    }
}

/// Whether `batch` writes the `out_len`-byte `one` of each `each`-byte input of `data`.
fn batched(
    data: &[u8],
    each: usize,
    out_len: usize,
    batch: impl Fn(&mut [u8]),
    one: impl Fn(&[u8]) -> Vec<u8>,
) -> bool {
    let count = data.len().checked_div(each).unwrap_or(0);
    let mut out = vec![0; out_len * count];
    batch(&mut out);
    (0..count).all(|i| out[out_len * i..][..out_len] == one(&data[each * i..][..each]))
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = len(src, 4 * RATE);
    ctx.note(format!("{} blocks", n / RATE));
    let data = src.bulk(n);
    let want = keccak256(&data);
    let mut cuts: Vec<usize> = (0..src.below(4)).map(|_| src.below(n + 1)).collect();
    cuts.sort_unstable();
    let ends = || cuts.iter().copied().chain([n]);
    let parts: Vec<&[u8]> = [0]
        .into_iter()
        .chain(cuts.iter().copied())
        .zip(ends())
        .map(|(a, b)| &data[a..b])
        .collect();
    let mut hasher = keccak256::Hasher::new();
    let mut midway = true;
    for (part, end) in parts.iter().zip(ends()) {
        hasher.update(part);
        midway &= hasher.finalize() == keccak256(&data[..end]);
    }
    let mut padded = data.clone();
    padded.push(0x01);
    padded.resize(padded.len().next_multiple_of(RATE), 0);
    *padded.last_mut().unwrap() ^= 0x80;
    let out_len = len(src, 3 * RATE);
    let mut out = vec![0; out_len];
    keccak256::shake256(&parts, &mut out);
    let shake40 = shake256(&data, 40);

    // The batched hashes, across the backend's lane count.
    let (count, each) = (src.size(2 * keccak256::lanes() + 3), len(src, 2 * RATE + 1));
    let inputs = src.bulk(count * each);
    let (count, short, squeeze) = (src.size(70), src.size(RATE - 1), len(src, 2 * RATE + 1));
    let shorts = src.bulk(count * short);
    let many = |o: &mut [u8]| keccak256::hash_many(&inputs, each, o);
    let many = batched(&inputs, each, 32, many, |i| keccak256(i).to_vec());
    let many_320 = |o: &mut [u8]| keccak256::shake256_320_hash_many(&inputs, each, o);
    let many_320 = batched(&inputs, each, 40, many_320, |i| shake256(i, 40));
    let many_shake = |o: &mut [u8]| keccak256::shake256_many(&shorts, short, o, squeeze);
    let many_shake = batched(&shorts, short, squeeze, many_shake, |i| shake256(i, squeeze));
    all(
        &[
            ("keccak256::hash", keccak256::hash(&data) == want),
            ("verifier::keccak_hash", verifier::keccak_hash(&data).0 == want),
            ("verifier::sponge", verifier::sponge::<32>(&data, 0x01) == want),
            ("keccak256::Hasher", midway),
            ("keccak256::hash_secret", keccak256::hash_secret(&parts) == want),
            ("keccak256::pad", keccak256::pad(&data).eq(padded)),
            ("keccak256::shake256", out == shake256(&data, out_len)),
            ("lean_pcs::shake256_320", lean_pcs::shake256_320(&data).0[..] == shake40),
            ("verifier::sponge", verifier::sponge::<40>(&data, 0x1F)[..] == shake40),
            ("keccak256::hash_many", many),
            ("keccak256::shake256_320_hash_many", many_320),
            ("keccak256::shake256_many", many_shake),
        ],
        || format!("{parts:x?} to {out_len}; {each} each: {inputs:x?}; {short} to {squeeze}: {shorts:x?}"),
    )?;

    // The batched permutation and the grind's first nonce, against the single permutation the hashes above run.
    let count = src.size(2 * keccak256::lanes() + 3);
    let states: Vec<[u64; 25]> = (0..count).map(|_| words(src, 25).try_into().unwrap()).collect();
    let mut want = states.clone();
    want.iter_mut().for_each(keccak256::keccak_f);
    let mut got = states.clone();
    keccak256::keccak_f_many(&mut got);
    let state = states.first().copied().unwrap_or_default();
    let (at, out, bits) = (src.below(25), src.below(5), src.range(1, 6));
    let mask = (0..bits).fold(0u64, |m, _| m | 1 << src.below(64));
    let start = src.edgy_u64() >> src.below(64);
    let nonces = start..start.saturating_add(src.range(0, 300) as u64);
    let first = nonces.clone().find(|&nonce| {
        let mut s = state;
        s[at] ^= nonce;
        keccak256::keccak_f(&mut s);
        s[out] & mask == 0
    });
    let grind = keccak256::first_nonce(&state, at, nonces.clone(), out, mask);
    all(
        &[
            ("keccak256::keccak_f_many", got == want),
            ("keccak256::first_nonce", grind == first),
        ],
        || format!("{states:x?}; lane {at} {nonces:?} out {out} mask {mask:x}"),
    )
}
