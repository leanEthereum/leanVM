//! The additive NTT: the scalar transforms and the in-place encode against a naive novel-basis evaluation on small
//! domains, and the encode's planned passes against the scalar transform on domains large enough to gather.

use super::reference::{DIM, Novel, evaluate};
use super::{check, words};
use crate::{Ctx, Outcome, Source};
use pcs::ntt::AdditiveNttF64;
use primitives::field::F64;

fn f64s(w: &[u64]) -> Vec<F64> {
    w.iter().copied().map(F64).collect()
}

/// Lane `l` of `n` interleaved lanes.
fn lane(data: &[u64], n: usize, l: usize) -> Vec<u64> {
    data.iter().skip(l).step_by(n).copied().collect()
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    // The twiddle of a block at a layer: the normalized subspace polynomial at the block's offset.
    let d = src.range(1, DIM);
    let (layer, ntt) = (src.below(d), AdditiveNttF64::standard(d));
    let i = d - layer - 1;
    let block = src.below(1 << layer);
    let want = Novel::get().w(i, block << (i + 1));
    check!(
        ntt.twiddle(layer, block).0 == want,
        "AdditiveNttF64::twiddle",
        "dim {d} layer {layer} block {block}"
    );

    // Small: every word against the naive evaluation.
    let (d, n) = (src.range(1, 7), src.range(1, 4));
    let ntt = AdditiveNttF64::standard(d);
    let coeffs = words(src, n << d);
    let want = evaluate(&(0..n).map(|l| lane(&coeffs, n, l)).collect::<Vec<_>>(), d);
    let mut data = f64s(&coeffs);
    ntt.forward_transform(&mut data, n);
    let ok = (0..n).all(|l| lane(&data.iter().map(|x| x.0).collect::<Vec<_>>(), n, l) == want[l]);
    check!(
        ok,
        "AdditiveNttF64::forward_transform",
        "dim {d}, {n} lanes: {coeffs:x?}"
    );
    ntt.inverse_transform(&mut data, n);
    check!(
        data == f64s(&coeffs),
        "AdditiveNttF64::inverse_transform",
        "dim {d}, {n} lanes: {coeffs:x?}"
    );

    let r = src.range(0, d.min(3));
    let msg = &coeffs[..n << (d - r)];
    let want = evaluate(&(0..n).map(|l| lane(msg, n, l)).collect::<Vec<_>>(), d);
    let mut data = f64s(&coeffs);
    ntt.encode_interleaved_in_place(&mut data, n, r);
    let ok = (0..n).all(|l| lane(&data.iter().map(|x| x.0).collect::<Vec<_>>(), n, l) == want[l]);
    check!(
        ok,
        "AdditiveNttF64::encode_interleaved_in_place",
        "dim {d}, rate {r}, {n} lanes: {msg:x?}"
    );

    // Large enough for the gathered passes: the encode against the scalar transform of the padded message.
    if src.chance(1, 2) {
        let n: usize = *src.pick(&[1, 2, 3, 8, 16, 64]);
        let d = src.range(9, 13).min(17 - n.ilog2() as usize);
        let r = src.range(1, 3);
        ctx.note(format!("planned encode, dim {d}"));
        let ntt = AdditiveNttF64::standard(d);
        let mut data = f64s(&words(src, n << d));
        let mut msg = data[..n << (d - r)].to_vec();
        ntt.encode_interleaved_in_place(&mut data, n, r);
        msg.resize(n << d, F64(0));
        ntt.forward_transform(&mut msg, n);
        check!(
            data == msg,
            "AdditiveNttF64::encode_interleaved_in_place",
            "dim {d}, rate {r}, {n} lanes, planned"
        );
    }
    Ok(())
}
