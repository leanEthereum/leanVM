//! Project one split component of the last two opening endpoints. The other
//! components are its conjugates. See opening-endpoints.md for the test on all runs.

use super::*;

fn det(x: &[E], y: &[E], z: &[E]) -> E {
    x[0] * (y[1] * z[2] + y[2] * z[1]) + x[1] * (y[0] * z[2] + y[2] * z[0]) + x[2] * (y[0] * z[1] + y[1] * z[0])
}

fn projection(c: &Tape, b: [E; 3]) -> Option<(E, E)> {
    let e = change_basis(c.a, b)?;
    let d = change_basis(c.a, [Z, Z, b[2]])?;
    let s = images(odds(c.bus[2]));
    let apply = |v: &[E]| std::array::from_fn::<_, 3, _>(|k| v[k] * s[k]);
    let first = |v: &[E]| det(&e[0], &apply(&e[0]), v);
    Some((first(&d[0]), first(&apply(&d[0]))))
}

// Fold the high lane weights on each committed column. On a complete run of
// 1024 positions the table contributions all use the same low chi profile.
fn tail(c: &Tape, layout: &Layout) -> bool {
    let mut selectors = vec![Z; 1024];
    let mut power = c.batch.pow(6);
    let lanes = eq(&c.t[..5]);
    for p in layout.placements[verifier::layout::GLOBAL_COLUMN_BASES[0]..]
        .iter()
        .flatten()
    {
        let lane = (p.index >> 24) as usize;
        if lane >= 32 {
            assert!(lane >= 48 && (11..=22).contains(&p.variables));
            let offset = (p.index as usize & ((1 << 24) - 1)) >> 10;
            let scale = power * lanes[lane - 32];
            let n = (1 << (p.variables - 10)).min(selectors.len().saturating_sub(offset));
            for j in 0..n {
                selectors[offset + j] += scale * at(&c.chi[10..p.variables], j);
            }
        }
        power *= c.batch;
    }
    !selectors[1..].contains(&Z)
}

fn limb_test(c: &Tape, b: [E; 3]) -> bool {
    let e = odds(c.t[3]);
    let d = b[2] * b[0].inv();
    let z = eq(&c.z[27..30]);
    let pi = [I, c.batch, c.batch.square(), Z];
    let mut xs = Vec::new();
    let mut ys = Vec::new();
    for u in [&z[2..6], &pi] {
        xs.push(vec![e * u[0] + u[1], e * u[0]]);
        ys.push(vec![u[2] + e * u[3], d * (u[0] + e * u[1])]);
    }
    full(xs) && full(ys)
}

fn ring_terms(c: &Tape, a: E, b: E) -> Vec<E> {
    let (f, g) = c.ring.split_at(8);
    let mut powers = g.to_vec();
    let r = &c.opening;
    let mut lane = r[24..].to_vec();
    let mut w0 = at(&r[..3], 0);
    let mut w4 = at(&r[..3], 4);
    let mut terms = Vec::new();
    for &outer in f {
        for inner in &mut powers {
            let selector: E = lane.iter().zip(&c.t).map(|(&x, &t)| I + x + t).product();
            terms.push(outer * *inner * selector * (a * w4 + b * w0));
            for x in &mut lane {
                *x = x.square();
            }
            w0 = w0.square();
            w4 = w4.square();
            for _ in 0..8 {
                *inner = inner.square();
            }
        }
    }
    assert_eq!(terms.len(), 64);
    terms
}

// Independent check of the separated factors on three indices, directly
// applying the two stages of Phi before interpolation on the sixteen lanes.
fn direct(c: &Tape, a: E, b: E, i: usize) -> E {
    let (f, g) = c.ring.split_at(8);
    let phi = |mut x: E| {
        let mut inner = Z;
        for &v in g {
            inner += v * x;
            x = x.square();
        }
        let mut result = Z;
        for &v in f {
            result += v * inner;
            for _ in 0..8 {
                inner = inner.square();
            }
        }
        result
    };
    let folded = |index| {
        (0..16)
            .map(|lane| {
                let value = at(&c.opening, index + (lane << 24));
                at(&c.t[..4], lane) * phi(value)
            })
            .sum::<E>()
    };
    a * folded(i + 4) + b * folded(i)
}

pub(super) fn check(c: &Tape, queries: &[Vec<K>], layout: &Layout) -> bool {
    let limbs = eq(&c.t[3..6])[2..5].try_into().unwrap();
    if !limb_test(c, limbs) || !tail(c, layout) {
        return false;
    }
    let Some((a, b)) = projection(c, limbs) else {
        return false;
    };
    if a * c.chi[2] + b * (I + c.chi[2]) == Z {
        return false;
    }
    let terms = ring_terms(c, a, b);
    for i in [1024, 512 * 1024 + 24, (1 << 20) - 8] {
        let mut w = at(&c.opening[3..24], i >> 3);
        let mut x = Z;
        for &m in &terms {
            x += m * w;
            w = w.square();
        }
        assert_eq!(x, direct(c, a, b, i));
    }

    let mut profiles = conjugates(&eq(&c.bus[3..10]));
    profiles.extend(conjugates(&eq(&c.z[3..10])));
    profiles.push(eq(&c.chi[3..10]));
    let mut r = eq(&c.opening[3..10]);
    for _ in 0..64 {
        profiles.push(r.clone());
        for v in &mut r {
            *v = v.square();
        }
    }
    let reduced = projected(queries, &profiles);
    let (base, ring) = reduced.split_at(7);
    let common = truncations(base);
    for j in 1..1024 {
        let mut row = vec![Z; 71];
        let mut v = at(&c.opening[10..24], j);
        for (&scale, weights) in terms.iter().zip(ring) {
            add_shifted(&mut row, weights, 0, scale * v);
            v = v.square();
        }
        let mut m = common.clone();
        m.extend(truncations(&[row]));
        if !full(m) {
            return false;
        }
    }
    true
}
