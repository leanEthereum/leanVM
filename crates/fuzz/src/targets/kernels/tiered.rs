//! The kernels the shared crates dispatch through `TieredProver`, in every CPU tier this machine runs, each against a
//! reference; the multilinear kernels of `primitives`; and leanPCS's commit, open and verify.

use super::reference::{evaluate, shake_root, shake40};
use super::{check, e, refuse, ve, words};
use crate::{Ctx, Finding, Outcome, Source};
use dispatch::{__tiers_here, __with_tier, TieredProver};
use primitives::field::{F64, F192};
use primitives::multilinear::{eq_eval, eq_table, eq_table_serial, mle_eval, mle_eval_par};
use verifier::{E, INITIAL_FOLDING_FACTOR, K};

/// `f()` in every tier, each against `want`.
fn in_tiers<T: PartialEq + std::fmt::Debug>(kernel: &str, want: &T, detail: &str, f: impl Fn() -> T) -> Outcome {
    for tier in __tiers_here() {
        let got = __with_tier(tier, &f);
        if got != *want {
            return Err(Finding::high(
                format!("{kernel} in tier {tier:?} disagrees with its reference"),
                format!("{detail}\ngot {got:?}\nwant {want:?}"),
            ));
        }
    }
    Ok(())
}

/// The multilinear extension of `words`, zero past their end, at `point`, bit `k` of an index variable `k`: the table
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
    ctx.note(format!("tiers {:?}", __tiers_here()));
    commit_shake(src)?;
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

/// The root of `commit_shake` against the encode and the tree by their definitions: lane `t` is the `t`-th block of
/// the words, as novel-basis coefficients evaluated on the domain, a leaf is a position's lanes, lane 0 first.
fn commit_shake(src: &mut Source) -> Outcome {
    let (log_n, rate) = (src.range(INITIAL_FOLDING_FACTOR + 1, 10), src.range(1, 3));
    let w = words(src, 1 << log_n);
    let log_rows = log_n - INITIAL_FOLDING_FACTOR;
    let lanes: Vec<Vec<u64>> = w.chunks(1 << log_rows).map(<[u64]>::to_vec).collect();
    let code = evaluate(&lanes, log_rows + rate);
    let leaves = (0..1 << (log_rows + rate))
        .map(|i| shake40(&code.iter().flat_map(|lane| lane[i].to_le_bytes()).collect::<Vec<_>>()))
        .collect();
    let want = shake_root(leaves);
    let detail = format!("2^{log_n} words at rate {rate}: {w:x?}");
    in_tiers("commit_shake", &want, &detail, || {
        TieredProver::commit_shake(&w, rate).1
    })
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
    let (table, pf): (Vec<F64>, Vec<F192>) = (
        w.iter().copied().map(F64).collect(),
        point.iter().map(|&p| p.into()).collect(),
    );
    check!(E::from(mle_eval_par(&table, &pf)) == want, "mle_eval_par", "{detail}");
    if w.len() == 1 << n {
        check!(
            E::from(mle_eval(&table, &pf)) == want,
            "multilinear::mle_eval",
            "{detail}"
        );
    }

    // eq(r, .) at every vertex: the product of r_k or 1 + r_k by bit k.
    let n = src.size(17);
    let r: Vec<E> = (0..n).map(|_| ve(e(src))).collect();
    let mut want = vec![E::ONE];
    for &rk in &r {
        want = (0..2 * want.len())
            .map(|i| want[i % want.len()] * if i >= want.len() { rk } else { E::ONE + rk })
            .collect();
    }
    let rf: Vec<F192> = r.iter().map(|&x| x.into()).collect();
    let as_e = |t: Vec<F192>| t.into_iter().map(E::from).collect::<Vec<_>>();
    check!(as_e(eq_table(&rf)) == want, "eq_table", "{r:?}");
    if n <= 12 {
        check!(as_e(eq_table_serial(&rf)) == want, "eq_table_serial", "{r:?}");
    }
    let x: Vec<E> = (0..n).map(|_| ve(e(src))).collect();
    let xf: Vec<F192> = x.iter().map(|&v| v.into()).collect();
    let prod: E = r.iter().zip(&x).map(|(&a, &b)| E::ONE + a + b).product();
    check!(
        E::from(eq_eval(&rf, &xf)) == prod,
        "multilinear::eq_eval",
        "{r:?} {x:?}"
    );
    check!(verifier::eq_eval(&r, &x) == prod, "verifier::eq_eval", "{r:?} {x:?}");
    Ok(())
}

/// Commit, open and verify the smallest leanPCS polynomial, then forge the claim or the proof.
fn lean_pcs_round_trip(src: &mut Source) -> Outcome {
    let n = lean_pcs::MIN_VARIABLES;
    let w = words(src, 1 << n);
    let point: Vec<E> = (0..n).map(|_| ve(e(src))).collect();
    let (claim, proof) = lean_pcs::open(lean_pcs::commit(w.clone()), &point);
    check!(
        claim.value == mle(&w, &point),
        "lean_pcs::open's value",
        "point {point:?}"
    );
    check!(
        lean_pcs::verify(&claim, &proof),
        "lean_pcs::verify of an honest proof",
        "point {point:?}"
    );
    let decoded = lean_pcs::LeanPcsClaim::decode(&claim.encode());
    check!(decoded.as_ref() == Some(&claim), "LeanPcsClaim::decode", "{claim:?}");

    let (mut forged, mut bad) = (claim.clone(), proof.clone());
    let what = match src.below(5) {
        0 => {
            let i = src.below(bad.len());
            bad[i] ^= 1 << src.below(8);
            format!("a proof with byte {i} flipped")
        }
        1 => {
            bad.truncate(src.below(bad.len()));
            "a truncated proof".into()
        }
        2 => {
            bad.push(src.u8());
            "a proof with a byte appended".into()
        }
        3 => {
            forged.value = forged.value + ve(e(src)) + E::ONE;
            "another value".into()
        }
        _ => {
            forged.point[src.below(n)] += E::ONE;
            "another point".into()
        }
    };
    let accepted = (forged != claim || bad != proof) && lean_pcs::verify(&forged, &bad);
    refuse!(accepted, "leanPCS opening proof forgery", "{what}: point {point:?}");
    Ok(())
}
