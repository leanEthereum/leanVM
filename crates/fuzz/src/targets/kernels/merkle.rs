//! Commitments and openings: `pcs::whir::commit` (Keccak-256) and `commit_shake` in every tier (SHAKE256-320) against
//! the scalar transform and a tree hashed here, on both sides of the cut (`merkle::CUT_FROM`, 2^12 leaves) and with
//! no codeword kept; openings from `fiat_shamir_prover::merkle::open` read back by `verifier::Transcript`, refused once
//! edited.

use super::reference::{keccak256, shake_root, shake40};
use super::{all, in_tiers, refuse, words};
use crate::{Ctx, Outcome, Source};
use dispatch::TieredProver;
use fiat_shamir_prover::ProverState;
use pcs::ntt::AdditiveNttF64;
use primitives::field::F64;
use verifier::{Digest, INITIAL_FOLDING_FACTOR, K, Transcript};

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    match src.below(3) {
        0 => keccak_commit(src, ctx),
        1 => shake_commit(src, ctx),
        _ => openings(src, ctx),
    }
}

/// A codeword's height: often around the cut.
fn k_code(src: &mut Source, ctx: &Ctx) -> usize {
    let k = if src.chance(1, 2) {
        src.range(11, 13)
    } else {
        src.range(1, 14)
    };
    ctx.note(format!("{} the cut", if k >= 12 { "above" } else { "below" }));
    k
}

/// The leaves of a commitment by definition: lane `t` is block `t` of `message`, `2^log_rows` novel-basis
/// coefficients, by the scalar transform on `2^k_code` points; leaf `x` is the lanes at `x`, lane 0 first.
fn leaves(message: &[u64], log_rows: usize, k_code: usize) -> Vec<Vec<u64>> {
    let lanes = message.len() >> log_rows;
    let mut data = vec![F64(0); lanes << k_code];
    for (i, &w) in message.iter().enumerate() {
        data[(i % (1 << log_rows)) * lanes + (i >> log_rows)] = F64(w);
    }
    AdditiveNttF64::standard(k_code).forward_transform(&mut data, lanes);
    data.chunks(lanes)
        .map(|row| row.iter().map(|w| w.0).collect())
        .collect()
}

fn le(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

fn keccak_root(mut level: Vec<[u8; 32]>) -> [u8; 32] {
    while level.len() > 1 {
        level = level.chunks(2).map(|p| keccak256(&[p[0], p[1]].concat())).collect();
    }
    level[0]
}

/// Restores `pcs::whir`'s bound on a kept codeword, by a panic too.
struct Restore;

impl Drop for Restore {
    fn drop(&mut self) {
        pcs::whir::__set_keep_codeword_max_bytes(1 << 32);
    }
}

/// `whir::commit` of some lanes, in the build's own tier, keeping the codeword or not.
fn keccak_commit(src: &mut Source, ctx: &Ctx) -> Outcome {
    let k = k_code(src, ctx).max(2);
    let rate = src.range(1, (k - 1).min(4));
    let log_rows = k - rate;
    let lanes = match src.below(3) {
        0 => 1 << INITIAL_FOLDING_FACTOR,
        1 => 1,
        _ => src.range(1, 1 << INITIAL_FOLDING_FACTOR),
    };
    let message = words(src, lanes << log_rows);
    let keep = *src.pick(&[1 << 32, 0, 1 << 12]);
    ctx.note(format!("keep {keep}"));
    let root = {
        let _restore = Restore;
        pcs::whir::__set_keep_codeword_max_bytes(keep);
        let message: Vec<F64> = message.iter().copied().map(F64).collect();
        pcs::whir::commit(&message, log_rows + INITIAL_FOLDING_FACTOR, rate)
            .0
            .root
    };
    let want = keccak_root(
        leaves(&message, log_rows, k)
            .iter()
            .map(|leaf| keccak256(&le(leaf)))
            .collect(),
    );
    all(&[("pcs::whir::commit", root == want)], || {
        format!("2^{log_rows} rows of {lanes} lanes at rate {rate}, keeping {keep} bytes: {message:x?}")
    })
}

/// `commit_shake` of `2^n` words in every tier.
fn shake_commit(src: &mut Source, ctx: &Ctx) -> Outcome {
    let k = k_code(src, ctx).max(2);
    let rate = src.range(1, (k - 1).min(3));
    let log_rows = k - rate;
    let w = words(src, 1 << (log_rows + INITIAL_FOLDING_FACTOR));
    let want = shake_root(leaves(&w, log_rows, k).iter().map(|leaf| shake40(&le(leaf))).collect());
    let detail = format!("2^{log_rows} rows at rate {rate}: {w:x?}");
    in_tiers("commit_shake", &want, &detail, || {
        TieredProver::commit_shake(&w, rate).1
    })
}

/// A tree of `2^height` random leaves, opened at random queries after a few scalars, read back by the verifier's
/// transcript; then one byte of the opening edited, or the proof cut or extended, and refused.
fn openings(src: &mut Source, ctx: &Ctx) -> Outcome {
    let (height, leaf_words, shake) = (src.range(0, 12), src.range(1, 20), src.bool());
    let rows: Vec<Vec<u64>> = (0..1usize << height).map(|_| words(src, leaf_words)).collect();
    let n = 1usize << height;
    let queries: Vec<usize> = (0..src.range(1, 40)).map(|_| src.below(n)).collect();
    ctx.note(format!(
        "open {} height {}",
        ["keccak", "shake"][usize::from(shake)],
        height.min(4)
    ));
    // Each level of the tree, leaves first, as byte digests.
    let pair = |a: &[u8], b: &[u8]| {
        if shake {
            shake40(&[a, b].concat()).to_vec()
        } else {
            keccak256(&[a, b].concat()).to_vec()
        }
    };
    let mut levels = vec![
        rows.iter()
            .map(|r| {
                if shake {
                    shake40(&le(r)).to_vec()
                } else {
                    keccak256(&le(r)).to_vec()
                }
            })
            .collect::<Vec<_>>(),
    ];
    while levels.last().unwrap().len() > 1 {
        let up = levels.last().unwrap().chunks(2).map(|p| pair(&p[0], &p[1])).collect();
        levels.push(up);
    }
    let root = levels[height][0].clone();
    let opening = fiat_shamir_prover::merkle::open(n, &queries, |l, i| levels[l][i].clone(), |q| rows[q].clone());

    let (iv, scalars) = (Digest(src.array()), src.below(4));
    let mut ps = ProverState::new(iv.words(), [0; 4]);
    (0..scalars).for_each(|_| ps.add_scalar(src.f192()));
    ps.add_merkle_opening(opening);
    let proof = ps.into_proof();
    let q64: Vec<u64> = queries.iter().map(|&q| q as u64).collect();
    let read = |proof: &[u8]| -> Option<Vec<Vec<K>>> {
        let mut t = Transcript::new(proof, iv, Digest([0; 32]), true);
        t.next_scalars(scalars).ok()?;
        let rows = if shake {
            let root: [u8; 40] = root.as_slice().try_into().unwrap();
            let leaf = |l: &[K]| shake40(&le(&l.iter().map(|k| k.0).collect::<Vec<_>>()));
            let opening = t
                .open_merkle(root, height, &q64, leaf_words, leaf, |a: &[u8; 40], b: &[u8; 40]| {
                    shake40(&[*a, *b].concat())
                })
                .ok()?;
            opening.rows(&q64)
        } else {
            t.merkle(Digest(root.as_slice().try_into().unwrap()), height, &q64, leaf_words)
                .ok()?
        };
        t.finish().ok()?;
        Some(rows)
    };
    let want: Vec<Vec<K>> = queries
        .iter()
        .map(|&q| rows[q].iter().copied().map(K).collect())
        .collect();
    let detail = || format!("height {height}, {leaf_words} words a leaf, queries {queries:?}");
    all(
        &[(
            "fiat_shamir_prover::merkle::open read by verifier::Transcript",
            read(&proof) == Some(want),
        )],
        detail,
    )?;

    // The opening is the proof past the scalars.
    let mut bad = proof.clone();
    let at = 24 * scalars + src.below(bad.len() - 24 * scalars);
    let what = match src.below(4) {
        0 => {
            bad.truncate(bad.len() - src.range(1, 8).min(bad.len() - 24 * scalars));
            "cut"
        }
        1 => {
            bad.push(src.u8());
            "extended"
        }
        _ => {
            bad[at] ^= 1 << src.below(8);
            "edited"
        }
    };
    refuse(read(&bad).is_some(), "a Merkle opening", || {
        format!("{what} at byte {at}; {}", detail())
    })
}
