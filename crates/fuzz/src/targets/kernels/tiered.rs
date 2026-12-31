//! The kernels the shared crates dispatch through `TieredProver`, in every CPU tier this machine runs, each against a
//! reference (`commit_shake` is `kernel-merkle`'s); the multilinear kernels of `primitives`; and leanPCS's commit, open
//! and verify.

use super::{all, e, in_tiers, ve, words};
use crate::refuse;
use crate::{Ctx, Outcome, Source};
use dispatch::TieredProver;
use primitives::field::{F64, F192};
use primitives::multilinear::{eq_eval, eq_table, eq_table_serial, mle_eval, mle_eval_par};
use verifier::{E, K};

/// The multilinear extension of `words`, zero past their end, at `point`, variable `k` an index's bit `k`: the table
/// folded one variable at a time, lowest first.
fn mle(words: &[u64], point: &[E]) -> E {
    let mut table: Vec<E> = words.iter().map(|&w| E::from(K(w))).collect();
    table.resize(1 << point.len(), E::ZERO);
    for &p in point {
        table = table.chunks(2).map(|c| c[0] + p * (c[0] + c[1])).collect();
    }
    table[0]
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    ctx.note(format!("tiers {:?}", crate::pick::tiers_here()));
    multilinear(src, ctx)?;

    // Rows of K words against E weights, both ways.
    let (r, w) = (8 * src.range(1, 4), 8 * src.range(1, 5));
    let rows = words(src, r * w);
    let weights: Vec<E> = (0..r).map(|_| ve(e(src))).collect();
    let want: Vec<E> = (0..w)
        .map(|c| (0..r).map(|i| weights[i] * K(rows[i * w + c])).sum())
        .collect();
    let detail = format!("{r} rows of {w}: {rows:x?}, weights {weights:?}");
    in_tiers("combine_rows", &want, &detail, || {
        TieredProver::combine_rows(&rows, &weights)
    })?;
    let (n, l) = (src.size(10), 8 * src.range(1, 4));
    let rows = words(src, n * l);
    let weights: Vec<E> = (0..l).map(|_| ve(e(src))).collect();
    let want: Vec<E> = rows
        .chunks(l)
        .map(|row| row.iter().zip(&weights).map(|(&k, &w)| w * K(k)).sum())
        .collect();
    let detail = format!("{n} rows of {l}: {rows:x?}, weights {weights:?}");
    in_tiers("dot_rows", &want, &detail, || TieredProver::dot_rows(&rows, &weights))?;

    if src.chance(1, 8) {
        ctx.note("leanPCS round trip");
        lean_pcs_round_trip(src)?;
    }
    Ok(())
}

/// `mle_eval` in every tier, and `primitives`' eq tables and evaluations, against plain products and folds.
fn multilinear(src: &mut Source, ctx: &Ctx) -> Outcome {
    let n = src.size(13);
    let mut w = words(src, 1 << n);
    if n > 10 && src.chance(1, 4) {
        ctx.note("mle of a short table");
        w.truncate(src.below(1 << (n - 10)) << 10);
    }
    let point: Vec<E> = (0..n).map(|_| ve(e(src))).collect();
    let want = mle(&w, &point);
    let detail = format!("{} words, point {point:?}: {w:x?}", w.len());
    in_tiers("mle_eval", &want, &detail, || TieredProver::mle_eval(&w, &point))?;
    let table: Vec<F64> = w.iter().copied().map(F64).collect();
    let pf: Vec<F192> = point.iter().map(|&p| p.into()).collect();
    let full = w.len() < 1 << n || E::from(mle_eval(&table, &pf)) == want;

    // eq(r, .) at every vertex: the product of r_k or 1 + r_k by bit k.
    let m = src.size(17);
    let (r, x): (Vec<E>, Vec<E>) = (0..m).map(|_| (ve(e(src)), ve(e(src)))).unzip();
    let mut eq = vec![E::ONE];
    for &rk in &r {
        eq = (0..2 * eq.len())
            .map(|i| eq[i % eq.len()] * if i >= eq.len() { rk } else { E::ONE + rk })
            .collect();
    }
    let (rf, xf): (Vec<F192>, Vec<F192>) = r.iter().zip(&x).map(|(&a, &b)| (F192::from(a), F192::from(b))).unzip();
    let as_e = |t: Vec<F192>| t.into_iter().map(E::from).collect::<Vec<_>>();
    let prod: E = r.iter().zip(&x).map(|(&a, &b)| E::ONE + a + b).product();
    all(
        &[
            ("mle_eval_par", E::from(mle_eval_par(&table, &pf)) == want),
            ("multilinear::mle_eval", full),
            ("eq_table", as_e(eq_table(&rf)) == eq),
            ("eq_table_serial", m > 12 || as_e(eq_table_serial(&rf)) == eq),
            ("multilinear::eq_eval", E::from(eq_eval(&rf, &xf)) == prod),
            ("verifier::eq_eval", verifier::eq_eval(&r, &x) == prod),
        ],
        || format!("{detail}; eq at {r:?}, {x:?}"),
    )
}

/// Commit, open and verify a leanPCS polynomial of the smallest size or the next, whose tree is cut, then forge the
/// claim or the proof.
fn lean_pcs_round_trip(src: &mut Source) -> Outcome {
    let n = lean_pcs::MIN_VARIABLES + src.below(2);
    let w = words(src, 1 << n);
    let point: Vec<E> = (0..n).map(|_| ve(e(src))).collect();
    let (claim, proof) = lean_pcs::open(lean_pcs::commit(w.clone()), &point);
    let decoded = lean_pcs::LeanPcsClaim::decode(&claim.encode());
    all(
        &[
            ("lean_pcs::open's value", claim.value == mle(&w, &point)),
            ("lean_pcs::verify of an honest proof", lean_pcs::verify(&claim, &proof)),
            ("LeanPcsClaim::decode", decoded.as_ref() == Some(&claim)),
        ],
        || format!("{claim:?}"),
    )?;

    let (mut forged, mut bad) = (claim.clone(), proof.clone());
    let (at, delta) = (src.below(bad.len()), ve(e(src)) + E::ONE);
    match src.below(5) {
        0 => bad[at] ^= 1 << src.below(8),
        1 => bad.truncate(at),
        2 => bad.push(src.u8()),
        3 => forged.value += delta,
        _ => forged.point[at % n] += delta,
    }
    let accepted = (forged != claim || bad != proof) && lean_pcs::verify(&forged, &bad);
    refuse(accepted, "leanPCS opening proof forgery", || {
        format!("{forged:?} with byte {at}")
    })
}
