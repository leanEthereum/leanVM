//! The 64-byte bit transpose, the bit fold (subset-sum tables, GFNI byte matrices, nibble shuffles) and the streaming
//! copy against bit loops.

use super::{all, e, ve};
use crate::{Ctx, Outcome, Source};
use primitives::bit_fold::{BLOCK, BitFold};
use primitives::bits::bit_transpose_64bytes;
use primitives::field::F192;
use primitives::stream::Stream;
use std::mem::MaybeUninit;
use verifier::E;

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    match src.below(4) {
        0 => transpose(src, ctx),
        1 => pair_shape(src, ctx),
        2 => columns_shape(src, ctx),
        _ => stream(src, ctx),
    }
}

fn transpose(src: &mut Source, ctx: &Ctx) -> Outcome {
    ctx.note("transpose");
    let input: [u8; 64] = rows::<64>(src, 1)[0];
    let mut out = [0u8; 64];
    bit_transpose_64bytes(&input, &mut out);
    let want: [u8; 64] = std::array::from_fn(|o| {
        let (b, t) = (o / 8, o % 8);
        (0..8).fold(0, |acc, x| acc | (input[x * 8 + b] >> t & 1) << x)
    });
    all(&[("bit_transpose_64bytes", out == want)], || format!("{input:02x?}"))
}

/// `sum_(bit s of row set) w_s`, bit `b` of byte `j` being bit `8j + b`.
fn fold(weights: &[E], row: &[u8]) -> E {
    (0..8 * row.len())
        .filter(|s| row[s / 8] >> (s % 8) & 1 == 1)
        .map(|s| weights[s])
        .sum()
}

/// `n` rows of `N` bytes, often of all-zero, all-one and single-bit bytes.
fn rows<const N: usize>(src: &mut Source, n: usize) -> Vec<[u8; N]> {
    let mut out: Vec<[u8; N]> = src.bulk(n * N).as_chunks::<N>().0.to_vec();
    if src.chance(1, 4) {
        for b in out.iter_mut().flatten() {
            *b = match *b % 4 {
                0 => 0,
                1 => 0xff,
                2 => 1 << (*b >> 5),
                _ => *b,
            };
        }
    }
    out
}

fn weights(src: &mut Source, n: usize) -> (Vec<E>, BitFold) {
    let w: Vec<E> = (0..n).map(|_| ve(e(src))).collect();
    let fold = BitFold::new(&w.iter().map(|&x| F192::from(x)).collect::<Vec<_>>());
    (w, fold)
}

fn pair<const A: usize, const B: usize>(src: &mut Source) -> Outcome {
    let ((wa, fa), (wb, fb)) = (weights(src, 8 * A), weights(src, 8 * B));
    let n = match src.below(3) {
        0 => BLOCK,
        1 => src.below(4),
        _ => src.below(BLOCK + 1),
    };
    let (head, tail) = (rows::<A>(src, n), rows::<B>(src, n));
    let mut out = [F192::new(9, 9, 9); BLOCK];
    fa.fold_block_pair(&fb, &head, &tail, &mut out);
    let want: Vec<E> = (0..BLOCK)
        .map(|p| {
            if p < n {
                fold(&wa, &head[p]) + fold(&wb, &tail[p])
            } else {
                E::ZERO
            }
        })
        .collect();
    let got: Vec<E> = out.iter().map(|&x| x.into()).collect();
    all(&[("BitFold::fold_block_pair", got == want)], || {
        format!("{A} + {B} bytes, {n} rows: {head:02x?} {tail:02x?}")
    })
}

fn pair_shape(src: &mut Source, ctx: &Ctx) -> Outcome {
    let shape = src.below(8);
    ctx.note(format!("fold pair shape {shape}"));
    match shape {
        0 => pair::<8, 8>(src),
        1 => pair::<16, 8>(src),
        2 => pair::<8, 16>(src),
        3 => pair::<16, 16>(src),
        4 => pair::<32, 8>(src),
        5 => pair::<64, 16>(src),
        6 => pair::<128, 8>(src),
        _ => pair::<32, 32>(src),
    }
}

fn columns<const C: usize>(src: &mut Source) -> Outcome {
    let (w, f) = weights(src, 8 * C);
    let rows = rows::<C>(src, BLOCK);
    let cols: [[u8; BLOCK]; C] = std::array::from_fn(|j| std::array::from_fn(|p| rows[p][j]));
    let mut out = [F192::ZERO; BLOCK];
    f.fold_columns(&cols, &mut out);
    let got: Vec<E> = out.iter().map(|&x| x.into()).collect();
    let want: Vec<E> = rows.iter().map(|row| fold(&w, row)).collect();
    all(&[("BitFold::fold_columns", got == want)], || {
        format!("{C} bytes: {rows:02x?}")
    })
}

fn columns_shape(src: &mut Source, ctx: &Ctx) -> Outcome {
    let c = src.below(5);
    ctx.note(format!("fold columns {c}"));
    match c {
        0 => columns::<8>(src),
        1 => columns::<16>(src),
        2 => columns::<32>(src),
        3 => columns::<64>(src),
        _ => columns::<128>(src),
    }
}

/// `Stream::copy` in a region of its own, closed before anything reads `dst`.
fn copy<T: primitives::Plain>(dst: &mut [MaybeUninit<T>], src: &[T]) {
    // SAFETY: the region drops at the end of this function, before anything reads `dst`.
    let region = unsafe { Stream::new() };
    region.copy(dst, src);
}

/// Streaming copies at every alignment and length: whole lines stream, a ragged head and tail do not.
fn stream(src: &mut Source, ctx: &Ctx) -> Outcome {
    let len = match src.below(3) {
        0 => src.below(8),
        1 => src.below(300),
        _ => src.below(1 << 16),
    };
    let (from, to) = (src.below(64), src.below(64));
    ctx.note(format!("stream offsets {} {}", from % 8, to % 8));
    let data = src.bulk(len + from);
    let mut dst = vec![MaybeUninit::new(0xa5u8); len + to + 3];
    copy(&mut dst[to..to + len], &data[from..]);
    // SAFETY: every byte was written when the buffer was made.
    let dst = unsafe { primitives::assume_init_vec(dst) };
    let words: Vec<F192> = src
        .bulk_u64(3 * (len / 24 + 1))
        .as_chunks::<3>()
        .0
        .iter()
        .map(|&w| F192::from_limbs(w))
        .collect();
    let mut wdst = vec![MaybeUninit::new(F192::ZERO); words.len()];
    copy(&mut wdst, &words);
    // SAFETY: as above.
    let wdst = unsafe { primitives::assume_init_vec(wdst) };
    all(
        &[
            ("Stream::copy of bytes", dst[to..to + len] == data[from..]),
            (
                "Stream::copy wrote outside its destination",
                dst[..to].iter().chain(&dst[to + len..]).all(|&b| b == 0xa5),
            ),
            ("Stream::copy of F192", wdst == words),
        ],
        || format!("{len} bytes, offsets {from} {to}"),
    )
}
