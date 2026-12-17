//! Public tests for one real trial of the paper's fixed layout. No flag,
//! rank or retry decision depends on a witness column or on hint values.

use crate::pad::{Pattern, positions};
use crate::tape::Tape;
use experimental_lean_vm_core::cpu::{from_scalar, to_scalar};
#[path = "arithmetic.rs"]
mod arithmetic;
#[path = "endpoint.rs"]
mod endpoint;
use verifier::{
    E, K, Subspace,
    layout::{Layout, OP_DEREF, OP_MUL},
};
const Z: E = E::ZERO;
const I: E = E::ONE;
type Matrix = Vec<Vec<E>>;

fn conjugate(a: E) -> E {
    E::new(a.c0, a.c2, a.c1 ^ a.c2)
}
fn images(a: E) -> [E; 3] {
    [a, conjugate(a), conjugate(conjugate(a))]
}

fn conjugates(row: &[E]) -> Matrix {
    let y: Vec<_> = row.iter().copied().map(conjugate).collect();
    let z: Vec<_> = y.iter().copied().map(conjugate).collect();
    vec![row.to_vec(), y, z]
}

fn at(point: &[E], index: usize) -> E {
    point
        .iter()
        .enumerate()
        .fold(I, |v, (j, &x)| v * if index >> j & 1 == 0 { I + x } else { x })
}

fn eq(point: &[E]) -> Vec<E> {
    let mut values = vec![I];
    for &x in point {
        let n = values.len();
        for i in 0..n {
            let prod = values[i] * x;
            values[i] += prod;
            values.push(prod);
        }
    }
    values
}

fn odds(x: E) -> E {
    x * (I + x).inv()
}

// Stop after the last pivot in the row space. For the passive tests the
// same elimination on an augmented square matrix gives a change of basis.
fn reduce(rows: &mut Matrix, columns: usize) -> bool {
    let mut p = 0;
    for j in 0..columns {
        if p == rows.len() {
            return true;
        }
        let Some(next) = (p..rows.len()).find(|&i| rows[i][j] != Z) else {
            continue;
        };
        rows.swap(p, next);
        let inv = rows[p][j].inv();
        for x in &mut rows[p][j..] {
            *x *= inv;
        }
        let pivot = rows[p].clone();
        for (i, r) in rows.iter_mut().enumerate() {
            let c = r[j];
            if i == p || c == Z {
                continue;
            }
            for (x, &y) in r[j..].iter_mut().zip(&pivot[j..]) {
                *x += c * y;
            }
        }
        p += 1;
    }
    p == rows.len()
}

fn full(m: Matrix) -> bool {
    let n = m[0].len();
    assert!(m.iter().all(|r| r.len() == n));
    let mut a: Vec<Vec<_>> = m
        .into_iter()
        .map(|r| r.into_iter().map(from_scalar).collect())
        .collect();
    let mut p = 0;
    for j in 0..n {
        let Some(next) = (p..a.len()).find(|&i| !a[i][j].is_zero()) else {
            continue;
        };
        a.swap(p, next);
        p += 1;
        if p == a.len() {
            return true;
        }
        let (above, below) = a.split_at_mut(p);
        let pivot = &mut above[p - 1][j..];
        let inv = pivot[0].inv();
        for v in &mut pivot[1..] {
            *v *= inv;
        }
        for r in below {
            let scale = r[j];
            if !scale.is_zero() {
                for (x, &y) in r[j + 1..].iter_mut().zip(&pivot[1..]) {
                    *x += y * scale;
                }
            }
        }
    }
    false
}

fn fast(x: E, y: E) -> E {
    to_scalar(&(from_scalar(x) * from_scalar(y)))
}

fn transpose(m: Matrix) -> Matrix {
    (0..m[0].len()).map(|j| m.iter().map(|r| r[j]).collect()).collect()
}

fn change_basis(a: [E; 3], b: [E; 3]) -> Option<Matrix> {
    let mut aug = transpose(conjugates(&a));
    for (r, right) in aug.iter_mut().zip(transpose(conjugates(&b))) {
        r.extend(right);
    }
    if !reduce(&mut aug, 3) {
        return None;
    }
    Some(transpose(aug.into_iter().map(|r| r[3..].to_vec()).collect()))
}

fn novel(points: &[K]) -> Vec<E> {
    let mut out = vec![I];
    for &x in points {
        for i in 0..out.len() {
            out.push(out[i] * x);
        }
    }
    out
}

fn add_shifted(acc: &mut [E], v: &[E], k: usize, c: E) {
    for (x, &y) in acc[k..].iter_mut().zip(v) {
        *x += fast(y, c);
    }
}

// Project evaluations at all queried images out of a length-128 profile.
// In the quotient a new evaluation is a geometric sequence up to scale.
// Independence of the first and last truncations excludes every such vector.
fn projected(queries: &[Vec<K>], extra: &[Vec<E>]) -> Matrix {
    let roots = verifier::subspace_roots(10);
    // Express the normalized subspace polynomials in Y = What_3.
    let mut poly = vec![Z, I];
    let mut basis = vec![vec![I]];
    for k in 3..10 {
        for j in 0..basis.len() {
            let mut product = vec![Z; basis[j].len() + poly.len() - 1];
            for (i, &c) in poly.iter().enumerate() {
                if c != Z {
                    add_shifted(&mut product, &basis[j], i, c);
                }
            }
            basis.push(product);
        }
        let scale = roots[k].square() * roots[k + 1].inv();
        let mut next = vec![Z; 2 * poly.len() - 1];
        for (i, &c) in poly.iter().enumerate() {
            next[2 * i] += c.square() * scale;
            next[i] += c * scale;
        }
        poly = next;
    }
    let mut vanish = vec![I];
    for point in queries {
        let mut next = vec![Z; vanish.len() + 1];
        add_shifted(&mut next, &vanish, 1, I);
        add_shifted(&mut next, &vanish, 0, E::from(point[3]));
        vanish = next;
    }
    let n = 128 - queries.len();
    let mut out = Vec::new();
    for column in extra {
        // The triangular basis matrix maps powers to the public profile.
        let mut powers = vec![Z; 128];
        for j in 0..128 {
            let sum = (0..j).fold(column[j], |v, i| v + basis[j][i] * powers[i]);
            powers[j] = sum * basis[j][j].inv();
        }
        let v: Vec<_> = (0..n)
            .map(|j| powers[j..].iter().zip(&vanish).map(|(&x, &y)| x * y).sum())
            .collect();
        out.push(v);
    }
    out
}

fn truncations(rows: &[Vec<E>]) -> Matrix {
    let mut out = Vec::new();
    for r in rows {
        out.push(r[..r.len() - 1].to_vec());
        out.push(r[1..].to_vec());
    }
    out
}

fn high_profiles(c: &Tape, queries: &[Vec<K>]) -> bool {
    for low in [3, 4] {
        let mut extra = conjugates(&eq(&c.bus[low..low + 7]));
        extra.extend(conjugates(&eq(&c.z[low..low + 7])));
        let mut m: Matrix = queries.iter().map(|p| novel(&p[low..low + 7])).collect();
        m.extend(extra.iter().cloned());
        if !full(m) || (low == 3 && !full(truncations(&projected(queries, &extra)))) {
            return false;
        }
    }
    true
}

fn passive(c: &Tape, queries: &[Vec<K>]) -> bool {
    let t = &c.t;
    let n = c.z.len() - 6;
    let r = &c.bus[n..n + 3];
    let z = &c.z[n..n + 3];
    let limbs = |point: &[E]| -> [E; 3] {
        match n {
            23 => eq(&point[3..5])[..3].try_into().unwrap(),
            24 => eq(&point[3..6])[2..5].try_into().unwrap(),
            _ => unreachable!(),
        }
    };
    let b = limbs(t);
    let u = [I, c.batch, c.batch.square()];
    let Some(e) = change_basis(c.a, b) else { return false };
    if !full(e.clone())
        || e.iter().flatten().any(|&x| x == Z)
        || !full(conjugates(&u))
        || !full(vec![c.a.to_vec(), u.to_vec()])
        || !full(vec![c.a.to_vec(), b.to_vec()])
        || !full(vec![b.to_vec(), limbs(&c.z[n..]).to_vec()])
    {
        return false;
    }
    let s = images(odds(c.bus[2]));
    let d = images(odds(c.bus[3]));
    if !full(vec![vec![I; 3], s.to_vec(), d.to_vec()]) {
        return false;
    }
    let slopes = |w: E, v: E| {
        if s.contains(&w) {
            return false;
        }
        let ratios: [E; 3] = std::array::from_fn(|i| (v + d[i]) * (w + s[i]).inv());
        ratios[0] != ratios[1] || ratios[0] != ratios[2]
    };
    if !slopes(odds(c.z[2]), odds(c.z[3])) || !queries.iter().all(|y| slopes(E::from(y[2]), E::from(y[3]))) {
        return false;
    }
    let cols = conjugates(&eq(&t[..3])[1..]);
    let rows = transpose(cols.clone());
    for i in 0..7 {
        for j in 0..i {
            let mut pair = Vec::new();
            for x in [i, j] {
                for h in 0..3 {
                    let v: Vec<_> = (0..3).map(|a| cols[a][x] * e[a][h]).collect();
                    let shifted: Vec<_> = (0..3).map(|a| s[h] * v[a]).collect();
                    pair.push([v, shifted].concat());
                }
            }
            if !full(pair) {
                return false;
            }
            for k in 0..j {
                if !full(vec![rows[i].clone(), rows[j].clone(), rows[k].clone()]) {
                    return false;
                }
            }
        }
    }
    for point in [r, z] {
        if point.iter().zip(t).any(|(&x, &y)| x == y || I + x == y) {
            return false;
        }
        let mut m: Matrix = (0..=3)
            .map(|j| eq(&[&t[..j], &point[j..]].concat())[1..].to_vec())
            .collect();
        m.extend_from_slice(&cols[1..]);
        if !full(m) {
            return false;
        }
    }
    let aa = |v: E, y: E| (I + v) * y * (v + y).inv();
    let bb = |v: E, y: E| (I + v) * v * ((v + y) * (I + v + y)).inv();
    bb(r[0], t[0]) != bb(z[0], t[0])
        && full(vec![
            vec![bb(r[1], t[1]), bb(z[1], t[1]), Z],
            vec![I; 3],
            vec![aa(r[2], t[2]), aa(z[2], t[2]), I],
        ])
}

fn coefficients(point: &[E], indices: impl Iterator<Item = usize>) -> Matrix {
    conjugates(&indices.map(|i| at(point, i)).collect::<Vec<_>>())
}

fn reserved(c: &Tape, ratio: E) -> bool {
    let selected: Vec<usize> = (0..1024)
        .flat_map(|i| {
            positions(i)
                .into_iter()
                .enumerate()
                .filter_map(move |(k, on)| on.then_some(16 * i + k))
        })
        .collect();
    let mut b = vec![I; 1 << 14];
    for &i in &selected {
        b[i] = Z;
    }
    let rows = mul_profiles(c, ratio, 14, b);
    for group in 0..32 {
        let indices: Vec<_> = selected
            .iter()
            .copied()
            .filter(|&i| (((i >> 9) ^ (i >> 4)) & 31) == group)
            .collect();
        if !full(rows.iter().map(|r| indices.iter().map(|&i| r[i]).collect()).collect()) {
            return false;
        }
    }
    true
}

fn mul_profiles(c: &Tape, ratio: E, bits: usize, mut b: Vec<E>) -> Matrix {
    let chi = &c.chi[4..4 + bits];
    let low = &c.bus[4..4 + bits];
    let mut rows = conjugates(&eq(chi));
    for j in (0..bits).rev() {
        let n = 1 << j;
        let d: Vec<_> = (0..n).map(|i| b[i] + b[i + n]).collect();
        let left = eq(&low[..j]);
        let total = eq(&low[..j + 1]);
        let right = eq(&chi[j + 1..]);
        rows.push(
            (0..1 << bits)
                .map(|i| fast(fast(left[i % n], d[i % n]), right[i >> (j + 1)]))
                .collect(),
        );
        if j >= 1 {
            rows.push(
                (0..1 << bits)
                    .map(|i| fast(fast(total[i % (2 * n)], ratio + b[i % (2 * n)]), right[i >> (j + 1)]))
                    .collect(),
            );
        }
        b = (0..n).map(|i| b[i] + d[i] * chi[j]).collect();
    }
    assert_eq!(rows.len(), 2 * bits + 2);
    rows
}

fn active(c: &Tape, pattern: &Pattern, queries: &[Vec<K>], layout: &Layout) -> bool {
    // Push and pull have the same selectors.
    let sizes: Vec<_> = [0, 26, 19]
        .into_iter()
        .chain(layout.push.iter().map(|b| b.log_rows))
        .collect();
    let (offsets, height) = verifier::stack_offsets(&sizes);
    assert_eq!(height, 27);
    let mut selectors = Vec::new();
    let mut mul = Vec::new();
    for (i, b) in layout.push.iter().enumerate() {
        let x = at(&c.bus[b.log_rows..], (offsets[3 + i] >> b.log_rows) as usize);
        if selectors.contains(&(b.log_rows, x)) {
            return false;
        }
        selectors.push((b.log_rows, x));
        if b.owner == OP_MUL {
            mul.push(x);
        }
    }
    assert_eq!(mul.len(), 5);
    if !reserved(c, mul[2] * mul[4].inv()) {
        return false;
    }
    for arm in &pattern.mul {
        for positions in arm {
            for triple in positions.as_chunks::<3>().0 {
                if !full(coefficients(&c.chi[4..], triple.iter().copied())) {
                    return false;
                }
            }
        }
    }
    for (first, n, low, high) in [(pattern.first_xor, 64, 0, 17), (pattern.first_jump_group, 6, 4, 13)] {
        let mut m = coefficients(&c.bus[low..high], first..first + n);
        m.extend(coefficients(&c.chi[low..high], first..first + n));
        if !full(m) {
            return false;
        }
    }

    let mut mem: Matrix = queries.iter().map(|p| novel(&p[..7])).collect();
    for digit in 0..4 {
        let row: Vec<_> = (0..128)
            .map(|i| if i % 4 == digit { at(&c.bus[2..7], i / 4) } else { Z })
            .collect();
        mem.extend(conjugates(&row));
    }
    if !full(mem) {
        return false;
    }
    let mut deref: Matrix = queries.iter().map(|p| novel(&p[2..11])).collect();
    for j in 2..=11 {
        deref.extend(conjugates(&eq(&[&c.bus[2..j], &c.chi[j..11]].concat())));
    }
    deref.extend(conjugates(&eq(&c.z[2..11])));
    if !full(deref) {
        return false;
    }
    let mut limb = Vec::new();
    for i in 0..3 {
        let name = format!("v3_{i}");
        let local = layout.tables[OP_DEREF].columns.iter().position(|x| x == &name).unwrap();
        let p = layout.placements[verifier::layout::GLOBAL_COLUMN_BASES[OP_DEREF] + local].unwrap();
        assert_eq!((p.variables, p.index >> 23), (11, 32));
        limb.push(at(&c.bus[11..23], (p.index >> 11) as usize));
    }
    full(vec![limb, c.a.to_vec()])
}

pub fn accept(c: &Tape, pattern: &Pattern, layout: &Layout) -> bool {
    if !c.ordinary || c.pi == Z || c.pi == I {
        return false;
    }
    for (i, &q) in c.queries.iter().enumerate() {
        if q < 1 << 22 || c.queries[..i].iter().any(|&x| x >> 4 == q >> 4) {
            return false;
        }
    }
    if c.bus.iter().zip(&c.chi).any(|(&x, &y)| x == y || I + x == y) {
        return false;
    }
    let sub = Subspace::new(23);
    let q: Vec<_> = c.queries.iter().map(|&p| sub.at(K(p))).collect();
    high_profiles(c, &q) && passive(c, &q) && active(c, pattern, &q, layout)
}

pub fn large(c: &Tape, layout: &Layout, pattern: &crate::wide::Arithmetic) -> bool {
    let _stage = tracing::info_span!("large_memory_weights").entered();
    let sub = Subspace::new(24);
    let q: Vec<_> = c.queries.iter().map(|&p| sub.at(K(p))).collect();
    let high = high_profiles(c, &q);
    let memory = passive(c, &q);
    let endpoints = memory && endpoint::check(c, &q, layout);
    println!("large high profiles {high}, passive memory {memory}, endpoints {endpoints}");
    high && memory && endpoints && arithmetic::check(c, &q, layout, pattern)
}

pub fn exercise_large(layout: &Layout, pattern: &crate::wide::Arithmetic) {
    let mut c = crate::profiles::synthetic();
    for n in 1..=20 {
        let rows: Matrix = (0..n)
            .map(|j| c.z[j..].iter().copied().cycle().take(n + 3).collect())
            .collect();
        let mut repeated = rows.clone();
        repeated.push(rows[0].clone());
        for mut m in [rows, repeated] {
            assert_eq!(full(m.clone()), reduce(&mut m, n + 3));
        }
        assert_eq!(fast(c.bus[n], c.z[n]), c.bus[n] * c.z[n]);
    }
    assert!(large(&c, layout, pattern));
    c.ring.fill(Z);
    assert!(!large(&c, layout, pattern));
    c.ring[0] = I;
    c.ring[8] = I;
    assert!(large(&c, layout, pattern));
    arithmetic::controls(&mut c, pattern);
}

/// Exercise both outcomes of the filter without running a proof.
pub fn exercise(p: &Pattern, l: &Layout) {
    use std::io::Read;
    let mut file = std::fs::File::open("/dev/urandom").unwrap();
    let mut draw = || {
        let [a, b, c] = std::array::from_fn(|_| {
            let mut bytes = [0u8; 8];
            file.read_exact(&mut bytes).unwrap();
            u64::from_le_bytes(bytes)
        });
        E::new(a, b, c)
    };
    let mut c = Tape {
        z: (0..29).map(|_| draw()).collect(),
        address: [draw(), draw()],
        memory_tag: draw(),
        a: std::array::from_fn(|_| draw()),
        bus: (0..27).map(|_| draw()).collect(),
        chi: (0..18).map(|_| draw()).collect(),
        layers: Vec::new(),
        opening: Vec::new(),
        ring: Vec::new(),
        pi: draw(),
        batch: draw(),
        t: (0..6).map(|_| draw()).collect(),
        queries: (0..57).map(|i| (1 << 22) + 16 * i).collect(),
        ordinary: true,
    };
    let q: Vec<_> = c.queries.iter().map(|&x| Subspace::new(23).at(K(x))).collect();
    assert!(high_profiles(&c, &q));
    assert!(passive(&c, &q));
    assert!(active(&c, p, &q, l));
    assert!(accept(&c, p, l));
    c.queries[0] = c.queries[1] + 3;
    assert!(!accept(&c, p, l));
    c.queries[0] = 1 << 22;
    c.a[2] = c.a[0];
    assert!(!accept(&c, p, l));
    println!("checked the public filter on synthetic tapes");
}

/// Rank of the global and first folded evaluations on offsets 64 and 65
/// of the last memory sector. The columns are the six individual limbs.
pub fn ood(z: &[E], folded: &[E], t: &[E]) -> bool {
    let mut rows = Vec::new();
    for index in [64, 65] {
        for lane in [23, 31, 39] {
            let a = at(z, index + (lane << 24));
            let b = at(folded, index) * at(t, lane);
            rows.push(vec![
                E::from(K(a.c0)),
                E::from(K(a.c1)),
                E::from(K(a.c2)),
                E::from(K(b.c0)),
                E::from(K(b.c1)),
                E::from(K(b.c2)),
            ]);
        }
    }
    let limbs = [23, 31, 39].map(|lane| at(t, lane));
    full(rows) && full(conjugates(&limbs))
}
