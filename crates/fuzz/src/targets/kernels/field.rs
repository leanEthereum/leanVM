//! `K` and `E`: the prover's field, its unreduced, batched and eight-lane kernels, and the verifier's field.

use super::reference::{add_e, clmul, mul_e, mul_k, pow_e, pow_k, reduce};
use super::{all, e, k, ve};
use crate::{Ctx, Outcome, Source};
use primitives::field::gf2_64::{mul_wide, reduce as reduce_wide, square_wide};
use primitives::field::{
    Acc8, F64, F64x8, F192, F192Unreduced, F192x8, Prod8, Weights8, dot_base, fold_pairs8_ext, g_pow, msg_lone8_ext,
    msg_terms8_ext, mul_base_splat8, mul_unreduced4, mul2, mul4, powers, xor_into8,
};
use verifier::K;

type L = [u64; 3];

fn p(x: L) -> F192 {
    F192::from_limbs(x)
}

fn sum(terms: impl IntoIterator<Item = L>) -> L {
    terms.into_iter().fold([0; 3], add_e)
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    base(src)?;
    let (a, b, c, kk) = (e(src), e(src), e(src), k(src));
    let ex = src.u64() >> src.below(64);
    let (ab, ak, a2) = (mul_e(a, b), mul_e(a, [kk, 0, 0]), mul_e(a, a));
    let (inv, vinv) = (p(a).inv().to_limbs(), ve(a).inv());
    if a == [0; 3] {
        ctx.note("inverse of zero");
    }
    let n = src.range(1, 9);
    let (xs, ys, ks): (Vec<_>, Vec<_>, Vec<_>) = (0..n).map(|_| (e(src), e(src), k(src))).collect();
    let dot = (0..n).fold(F192Unreduced::from(p(c)), |acc, i| {
        acc ^ p(xs[i]).mul_unreduced(p(ys[i]))
    });
    let dot_k = (0..n).fold(F192Unreduced::ZERO, |acc, i| {
        acc ^ p(xs[i]).mul_base_unreduced(F64(ks[i]))
    });
    all(
        &[
            ("F192 *", (p(a) * p(b)).to_limbs() == ab),
            (
                "F192::mul_unreduced",
                p(a).mul_unreduced(p(b)).reduce().to_limbs() == ab,
            ),
            ("verifier E *", ve(a) * ve(b) == ve(ab)),
            ("F192 +", (p(a) + p(b)).to_limbs() == add_e(a, b)),
            ("F192::mul_base", p(a).mul_base(F64(kk)).to_limbs() == ak),
            (
                "F192::mul_base_unreduced",
                p(a).mul_base_unreduced(F64(kk)).reduce().to_limbs() == ak,
            ),
            ("verifier E * K", ve(a) * K(kk) == ve(ak)),
            ("F192::square", p(a).square().to_limbs() == a2),
            ("verifier E::square", ve(a).square() == ve(a2)),
            ("F192::frobenius", p(a).frobenius().to_limbs() == pow_e(a, 1 << 64)),
            ("verifier E::pow", ve(a).pow(ex) == ve(pow_e(a, ex.into()))),
            (
                "F192::as_base",
                p(a).as_base() == (a[1..] == [0, 0]).then_some(F64(a[0])),
            ),
            (
                "F192::inv",
                if a == [0; 3] {
                    inv == a
                } else {
                    mul_e(a, inv) == [1, 0, 0]
                },
            ),
            ("verifier E::inv", vinv == ve(inv)),
            (
                "F192Unreduced sum",
                dot.reduce().to_limbs() == add_e(c, sum((0..n).map(|i| mul_e(xs[i], ys[i])))),
            ),
            (
                "F192Unreduced mixed",
                dot_k.reduce().to_limbs() == sum((0..n).map(|i| mul_e(xs[i], [ks[i], 0, 0]))),
            ),
            (
                "powers",
                powers(p(a), n)
                    .iter()
                    .enumerate()
                    .all(|(i, x)| x.to_limbs() == pow_e(a, i as u128)),
            ),
        ],
        || format!("a {a:x?} b {b:x?} c {c:x?} k {kk:x} ^{ex} terms {xs:x?} {ys:x?} {ks:x?}"),
    )?;
    lanes(src)
}

/// `K` alone: the prover's, the verifier's and the wide helpers.
fn base(src: &mut Source) -> Outcome {
    let (a, b) = (k(src), k(src));
    let wide = u128::from(src.u64()) << 64 | u128::from(k(src));
    let ex = u128::from(src.u64()) << 64 >> src.below(128) | u128::from(src.u8());
    let i = src.edgy_usize(usize::MAX);
    let (ab, inv) = (mul_k(a, b), F64(a).inv().0);
    all(
        &[
            ("F64 *", (F64(a) * F64(b)).0 == ab),
            ("verifier K *", (K(a) * K(b)).0 == ab),
            ("gf2_64::mul_wide", mul_wide(a, b) == clmul(a, b)),
            ("verifier clmul", verifier::clmul(a, b) == clmul(a, b)),
            ("gf2_64::square_wide", square_wide(a) == clmul(a, a)),
            ("gf2_64::reduce", reduce_wide(wide) == reduce(wide)),
            ("F64::square", F64(a).square().0 == mul_k(a, a)),
            ("verifier K::square", K(a).square().0 == mul_k(a, a)),
            ("F64::pow", F64(a).pow(ex).0 == pow_k(a, ex)),
            ("F64::mul_by_g", F64(a).mul_by_g().0 == mul_k(a, 2)),
            ("F64::div_by_g", mul_k(F64(a).div_by_g().0, 2) == a),
            ("g_pow", g_pow(i).0 == pow_k(2, i as u128)),
            ("F64::inv", if a == 0 { inv == 0 } else { mul_k(a, inv) == 1 }),
            ("verifier K::inv", K(a).inv().0 == inv),
        ],
        || format!("a {a:x} b {b:x} wide {wide:x} ^{ex} g^{i}"),
    )
}

/// The batched kernels: two, four and eight lanes, the packed weights and their dot products.
fn lanes(src: &mut Source) -> Outcome {
    let [x, y, z0, z1]: [[L; 8]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| e(src)));
    let ks: [u64; 8] = std::array::from_fn(|_| k(src));
    let r = e(src);
    let [px, py, pz0, pz1] = [x, y, z0, z1].map(|v| v.map(p));
    let each = |f: &dyn Fn(usize) -> L| -> [L; 8] { std::array::from_fn(f) };
    let prod = each(&|i| mul_e(x[i], y[i]));
    let limbs = |v: [F192; 8]| v.map(F192::to_limbs);
    let (x4, y4) = ([px[0], px[1], px[2], px[3]], [py[0], py[1], py[2], py[3]]);

    let (vx, vy, vk) = (
        F192x8::from_array(&px),
        F192x8::from_array(&py),
        F64x8::from_array(&ks.map(F64)),
    );
    let mut acc: Prod8 = vx.mul_unreduced(vy);
    let (dot, prod_lanes) = (acc.reduce().to_limbs(), limbs(acc.reduce_lanes().to_array()));
    acc ^= vx.mul_base_unreduced(vk);
    let (even, odd) = F192x8::even_odd(vx, vy);
    let pick = |par: usize| each(&|i| if i < 4 { x[2 * i + par] } else { y[2 * i - 8 + par] });
    let (lo, hi) = msg_terms8_ext(&px, &py, &pz0, &pz1);
    let want_lo = sum((0..8).map(|i| mul_e(x[i], z0[i])));
    let mut lone: Acc8 = msg_lone8_ext(&px, &pz0);
    lone ^= msg_lone8_ext(&py, &pz1);
    let mut xored = px;
    xor_into8(&mut xored, &py);

    let groups = src.range(1, 4);
    let w: Vec<L> = (0..8 * groups).map(|_| e(src)).collect();
    let kw: Vec<F64> = (0..8 * groups).map(|_| F64(k(src))).collect();
    let packed: Vec<Weights8> = w.as_chunks::<8>().0.iter().map(|g| Weights8::new(&g.map(p))).collect();
    let mixed = |w: L, k: F64| mul_e(w, [k.0, 0, 0]);
    all(
        &[
            (
                "mul2",
                mul2([px[0], px[1]], [py[0], py[1]]).map(F192::to_limbs) == prod[..2],
            ),
            ("mul4", mul4(x4, y4).map(F192::to_limbs) == prod[..4]),
            (
                "mul_unreduced4",
                mul_unreduced4(x4, y4).map(|u| u.reduce().to_limbs()) == prod[..4],
            ),
            ("F192x8 round trip", limbs(vx.to_array()) == x),
            ("F192x8::splat", limbs(F192x8::splat(p(r)).to_array()) == [r; 8]),
            ("F192x8 *", limbs((vx * vy).to_array()) == prod),
            ("F192x8 +", limbs((vx + vy).to_array()) == each(&|i| add_e(x[i], y[i]))),
            ("Prod8::reduce", dot == sum(prod)),
            ("Prod8::reduce_lanes", prod_lanes == prod),
            (
                "F192x8::mul_base_unreduced",
                limbs(acc.reduce_lanes().to_array()) == each(&|i| add_e(prod[i], mixed(x[i], F64(ks[i])))),
            ),
            (
                "F192x8 from F64x8",
                limbs(F192x8::from(vk).to_array()) == ks.map(|k| [k, 0, 0]),
            ),
            (
                "F192x8::even_odd",
                limbs(even.to_array()) == pick(0) && limbs(odd.to_array()) == pick(1),
            ),
            (
                "fold_pairs8_ext",
                limbs(fold_pairs8_ext(&px, &py, p(r))) == each(&|i| add_e(x[i], mul_e(r, add_e(x[i], y[i])))),
            ),
            (
                "msg_terms8_ext",
                lo.reduce().to_limbs() == want_lo
                    && hi.reduce().to_limbs() == sum((0..8).map(|i| mul_e(add_e(x[i], y[i]), add_e(z0[i], z1[i])))),
            ),
            (
                "msg_lone8_ext",
                lone.reduce().to_limbs() == add_e(want_lo, sum((0..8).map(|i| mul_e(y[i], z1[i])))),
            ),
            (
                "mul_base_splat8",
                limbs(mul_base_splat8(p(r), &ks.map(F64)).reduce_lanes().to_array()) == each(&|i| mixed(r, F64(ks[i]))),
            ),
            ("xor_into8", limbs(xored) == each(&|i| add_e(x[i], y[i]))),
            (
                "Weights8::get",
                (0..8 * groups).all(|i| packed[i / 8].get(i % 8).to_limbs() == w[i]),
            ),
            (
                "dot_base",
                dot_base(&packed, &kw).reduce().to_limbs() == sum(w.iter().zip(&kw).map(|(&w, &k)| mixed(w, k))),
            ),
        ],
        || format!("x {x:x?} y {y:x?} z {z0:x?} {z1:x?} k {ks:x?} r {r:x?} weights {w:x?} {kw:x?}"),
    )
}
