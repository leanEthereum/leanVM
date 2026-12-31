//! The additive NTT: the twiddles, the scalar transforms and the in-place encode against a naive novel-basis
//! evaluation on small domains, and the encode's planned passes against the scalar transform on larger ones.

use super::reference::{DIM, Novel, evaluate};
use super::{all, words};
use crate::{Ctx, Outcome, Source};
use pcs::ntt::AdditiveNttF64;
use primitives::field::F64;
use verifier::K;

/// Interleaved lanes of `n` words a row, against one evaluation per lane.
fn lanes_are(data: &[F64], n: usize, want: &[Vec<u64>]) -> bool {
    data.iter().enumerate().all(|(i, x)| x.0 == want[i % n][i / n])
}

/// The naive evaluations on `2^d` points of the `n` interleaved lanes of `coeffs`.
fn naive(coeffs: &[u64], n: usize, d: usize) -> Vec<Vec<u64>> {
    let lanes: Vec<Vec<u64>> = (0..n)
        .map(|l| coeffs.iter().skip(l).step_by(n).copied().collect())
        .collect();
    evaluate(&lanes, d)
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    // A twiddle: the normalized subspace polynomial at its block's offset.
    let d = src.range(1, DIM);
    let layer = src.below(d);
    let (i, block) = (d - layer - 1, src.below(1 << layer));
    let twiddle = AdditiveNttF64::standard(d).twiddle(layer, block).0 == Novel::get().w(i, block << (i + 1));

    // Small domains: every word against the naive evaluation.
    let (d, n) = (src.range(1, 7), src.range(1, 4));
    let r = src.range(0, d.min(3));
    let ntt = AdditiveNttF64::standard(d);
    let coeffs = words(src, n << d);
    let mut data: Vec<F64> = coeffs.iter().copied().map(F64).collect();
    ntt.forward_transform(&mut data, n);
    let forward = lanes_are(&data, n, &naive(&coeffs, n, d));
    ntt.inverse_transform(&mut data, n);
    let inverse = data.iter().zip(&coeffs).all(|(x, &c)| x.0 == c);
    // The buffer past the message is garbage the encode overwrites.
    let mut data: Vec<F64> = coeffs.iter().copied().map(F64).collect();
    ntt.encode_interleaved_in_place(&mut data, n, r);
    let encode = lanes_are(&data, n, &naive(&coeffs[..n << (d - r)], n, d));
    all(
        &[
            ("AdditiveNttF64::twiddle", twiddle),
            ("AdditiveNttF64::forward_transform", forward),
            ("AdditiveNttF64::inverse_transform", inverse),
            ("AdditiveNttF64::encode_interleaved_in_place", encode),
        ],
        || format!("dim {d}, rate {r}, {n} lanes: {coeffs:x?}; twiddle of layer {layer} block {block}"),
    )?;

    // Large domains: the scalar transform at a few points against the naive evaluation, edges included.
    if src.chance(1, 2) {
        let (d, n) = (src.range(8, DIM), *src.pick(&[1, 2, 3, 8]));
        ctx.note(format!("transform, dim {d}"));
        let coeffs = words(src, n << d);
        let mut data: Vec<F64> = coeffs.iter().copied().map(F64).collect();
        AdditiveNttF64::standard(d).forward_transform(&mut data, n);
        let novel = Novel::get();
        let points: Vec<usize> = [0, 1, (1 << d) - 1]
            .into_iter()
            .chain((0..4).map(|_| src.below(1 << d)))
            .collect();
        let wrong = points.iter().copied().find(|&x| {
            let basis = novel.basis_at(x, 1 << d);
            (0..n).any(|l| {
                let want = (0..1 << d).fold(K::ZERO, |acc, i| acc + K(coeffs[i * n + l]) * basis[i]);
                data[x * n + l].0 != want.0
            })
        });
        all(&[("AdditiveNttF64::forward_transform", wrong.is_none())], || {
            format!("dim {d}, {n} lanes, at point {wrong:?}")
        })?;
    }

    // Large enough for the gathered passes: the encode against the scalar transform of the padded message.
    if src.chance(1, 2) {
        let n: usize = *src.pick(&[1, 2, 3, 8, 16, 64]);
        let (d, r) = (src.range(9, 13).min(17 - n.ilog2() as usize), src.range(1, 3));
        ctx.note(format!("planned encode, dim {d}"));
        let ntt = AdditiveNttF64::standard(d);
        let mut data: Vec<F64> = words(src, n << d).into_iter().map(F64).collect();
        let mut msg = data[..n << (d - r)].to_vec();
        ntt.encode_interleaved_in_place(&mut data, n, r);
        msg.resize(n << d, F64(0));
        ntt.forward_transform(&mut msg, n);
        let planned = data == msg;
        all(&[("AdditiveNttF64::encode_interleaved_in_place", planned)], || {
            format!("planned: dim {d}, rate {r}, {n} lanes")
        })?;
    }
    Ok(())
}
