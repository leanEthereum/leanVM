//! The verifier's polynomial routines over wires: products, inner products, Horner, `eq` kernels and multilinear
//! evaluations, each the native routine with every product a row.

use verifier::E;

use super::builder::{Builder, ONE, Var};

/// `prod vs`.
pub fn product(b: &mut Builder, vs: &[Var]) -> Var {
    vs.iter().fold(Var::one(), |acc, v| b.mul(&acc, v))
}

/// `init + sum a_i c_i`, chained through the rows' third operand so the running sum stays one wire.
pub fn dot_acc(b: &mut Builder, a: &[Var], c: &[Var], init: Var) -> Var {
    assert_eq!(a.len(), c.len(), "an inner product of equal lengths");
    a.iter().zip(c).fold(init, |acc, (x, y)| b.mul_add(x, y, &acc))
}

/// `sum a_i c_i`.
pub fn dot(b: &mut Builder, a: &[Var], c: &[Var]) -> Var {
    dot_acc(b, a, c, Var::zero())
}

/// A polynomial at `x`, by Horner over its coefficients, constant first.
pub fn horner(b: &mut Builder, coefficients: &[Var], x: &Var) -> Var {
    coefficients
        .iter()
        .rev()
        .fold(Var::zero(), |acc, c| b.mul_add(&acc, x, c))
}

/// `[1, x, x^2, ...]`, `count` terms.
pub fn powers(b: &mut Builder, x: &Var, count: usize) -> Vec<Var> {
    let mut out = Vec::with_capacity(count);
    let mut power = Var::one();
    for _ in 0..count {
        out.push(power.clone());
        power = b.mul(&power, x);
    }
    out
}

/// `eq(point, z)` for every `z`, low bit first: each entry splits into `v (1 + r)` and `v r`, both single wires.
pub fn eq_kernel(b: &mut Builder, point: &[Var]) -> Vec<Var> {
    let mut out = vec![Var::one()];
    for r in point {
        let one_plus = r.clone() + ONE;
        let (low, high): (Vec<Var>, Vec<Var>) = out.iter().map(|v| (b.mul(v, &one_plus), b.mul(v, r))).unzip();
        out = [low, high].concat();
    }
    out
}

/// `prod (1 + x_i + y_i)`.
pub fn eq_eval(b: &mut Builder, x: &[Var], y: &[Var]) -> Var {
    assert_eq!(x.len(), y.len(), "eq of points of one length");
    let factors: Vec<Var> = x.iter().zip(y).map(|(u, v)| u + v + ONE).collect();
    product(b, &factors)
}

/// `eq(bits, point)` for the low `point.len()` bits of `bits`.
pub fn eq_bits(b: &mut Builder, bits: u64, point: &[Var]) -> Var {
    let factors: Vec<Var> = point
        .iter()
        .enumerate()
        .map(|(i, p)| p.clone() + E::new(1 ^ (bits >> i & 1), 0))
        .collect();
    product(b, &factors)
}

/// The multilinear extension of `values` at `point`, by folding the low variable first:
/// `v0 (1 + r) + v1 r`, two rows that leave one wire.
pub fn ml_eval(b: &mut Builder, values: &[Var], point: &[Var]) -> Var {
    assert_eq!(values.len(), 1 << point.len(), "a value per vertex");
    let mut cur = values.to_vec();
    for r in point {
        let one_plus = r.clone() + ONE;
        cur = cur
            .as_chunks::<2>()
            .0
            .iter()
            .map(|[v0, v1]| {
                let low = b.mul(v0, &one_plus);
                b.mul_add(v1, r, &low)
            })
            .collect();
    }
    cur.pop().expect("one value left")
}
