//! Public ranks for the single layout. A fast success uses a sufficient minor.
//! A failed minor falls back to elimination on the whole specified domain.

use super::*;
use crate::plan::joint::{bin, main_grid};
use crate::weights::prefix;

fn independent(it: impl Iterator<Item = E>) -> bool {
    let rows: Vec<_> = it.map(|v| vec![v.c0, v.c1, v.c2]).collect();
    let n = rows.len();
    rank(rows) == n
}

fn eq(xs: &[E]) -> Vec<E> {
    let mut w = vec![E::ONE];
    for &x in xs {
        for j in 0..w.len() {
            let v = w[j] * x;
            w.push(v);
            w[j] += v;
        }
    }
    w
}

pub fn initial(batch: &[E]) -> Vec<E> {
    verifier::keccak::output_weights(&eq(batch))
}

pub fn next(local: &[E], beta: E) -> Vec<E> {
    let table = eq(local);
    let mut w = vec![E::ZERO; verifier::keccak::BITS];
    for (j, &x) in table.iter().take(w.len()).enumerate() {
        w[j] += x;
        w[verifier::keccak::along(j, 1)] += beta * x;
        w[verifier::keccak::along(j, 2)] += beta.square() * x;
    }
    verifier::keccak::linear_transpose(&w)
}

pub fn position_check(w: &[E]) -> bool {
    independent(w[..64].iter().chain(&w[320..384]).copied())
}

fn short_ranks(c: &Tape, points: &[Point]) -> bool {
    let nine = [2, 3, 5, 7, 8, 10, 11, 13, 14];
    for point in points {
        if !independent(point.slot.iter().copied()) {
            return false;
        }
    }
    for t in 0..12 {
        let old = if t == 0 {
            &c.chi[4..22]
        } else {
            &c.layers[t - 1].pack[..]
        };
        for start in 0..=11 {
            if !independent(eq(&old[start..start + 7]).into_iter()) {
                return false;
            }
        }
        let point = &points[t + 1];
        if !independent((0..16).flat_map(|p| nine.into_iter().map(move |i| point.step(p * 16 + i))))
            || !independent((0..128).map(|i| point.step(i)))
        {
            return false;
        }
    }
    true
}

pub fn eligible_low(queries: &[u64]) -> bool {
    queries.len() == 57
        && queries
            .iter()
            .enumerate()
            .all(|(i, &x)| (1 << 17..1 << 20).contains(&x) && queries[..i].iter().all(|&y| x >> 4 != y >> 4))
        && queries.iter().filter(|&&x| x < 1 << 18).count() <= 14
        && (25..=40).contains(&queries.iter().filter(|&&x| x < 1 << 19).count())
}

fn early_count(profiles: &[Point]) -> usize {
    let first = (0..4096).map(|j| 16 * j);
    let extra = (0..320).flat_map(|j| [16 * j + 2, 16 * j + 4, 16 * j + 8]);
    rank(
        first
            .chain(extra)
            .map(|i| {
                let mut r = vec![0; 9];
                scalar(&mut r, 0, profiles[0].step(i));
                scalar(&mut r, 3 + 3 * ((i >> 1) & 1), profiles[13].step(i));
                r
            })
            .collect(),
    )
}

/// Supply all coefficient labels. On low queries the values visible in
/// the first quarter may have an arbitrary law, which must stay fixed.
fn set_check(profiles: &[Point], values: &[Vec<K>], set: &Coefficients, low: bool) -> bool {
    let n = set.positions.len();
    let pure = set.labels.count_ones() as usize * 192;
    if n == pure + 16 {
        return coeff_rank(profiles, set) == pure;
    }
    assert_eq!(pure, 15 * 192);
    let d = match n {
        8368 => 3648,
        5968 => 2048,
        _ => unreachable!(),
    };
    let r0 = set.positions[0] % 4;
    assert!(set.positions.iter().all(|&i| i < (1 << 20) && i % 4 == r0));
    if !low {
        let subset = Coefficients {
            positions: [&set.positions[..2776], &set.positions[d + 2776..d + 2776 + 120]].concat(),
            labels: set.labels,
        };
        return coeff_rank(profiles, &subset) == pure;
    }
    let width = values.len();
    let mut rows = vec![vec![0; width + 3 * POINTS]; n];
    base(&mut rows, &set.positions, values, 0);
    for (r, &pos) in rows.iter_mut().zip(&set.positions) {
        for (i, point) in profiles.iter().enumerate() {
            scalar(r, width + 3 * i, point.step(pos));
        }
    }
    let pivots = prefix(&mut rows, width);
    assert!(pivots <= d);
    rank(rows[pivots..].iter().map(|r| r[width..].to_vec()).collect()) == pure
}

fn grid_part(c: &Tape, points: &[Point], values: &[Vec<K>], low: bool, limit: usize) -> bool {
    let mut hybrid = Vec::new();
    for a in [&c.chi[4..22], &c.layers[11].pack] {
        for h in 1..=14 {
            let mut pack = a.to_vec();
            pack[..h].copy_from_slice(&c.opening[4..4 + h]);
            hybrid.push(Point::new(&pack, points[14].slot.clone()));
        }
    }
    let words = if low { 0 } else { values.len() };
    let pure = words + 2 * 14 * 3;
    let indices: Vec<usize> = main_grid()
        .into_iter()
        .take(limit)
        .map(|p| 16 * p)
        .chain(bin(2).into_iter().map(|p| 16 * p + 4))
        .collect();
    let mut rows = vec![vec![0; pure + 30 * 3]; indices.len()];
    if !low {
        base(&mut rows, &indices, values, 0);
    }
    for (r, &i) in rows.iter_mut().zip(&indices) {
        let p = i / 16;
        let column = (i % 16) / 4;
        for (j, point) in points.iter().take(14).enumerate() {
            scalar(r, words + 3 * (14 * column + j), point.at(p));
        }
        for (j, point) in hybrid.iter().enumerate() {
            scalar(r, pure + 3 * j, point.step(i));
        }
        scalar(r, pure + 3 * (28 + (p >> 15)), points[14].step(i));
    }
    // Strip quarter scales and normalize each nuisance row. The remaining
    // three copies have the same kernel, scaled by a slot factor on the tail.
    let p = prefix(&mut rows, pure);
    if p != pure * 64 {
        return false;
    }
    let tail: Vec<_> = rows[p..].iter().map(|r| r[pure..].to_vec()).collect();
    if rank(tail.clone()) == 30 * 192 {
        return true;
    }
    let mut all = Vec::new();
    for &x in &points[14].slot[..4] {
        for row in &tail {
            let mut dst = vec![0; 90];
            for (j, w) in row.as_chunks::<3>().0.iter().enumerate() {
                scalar(&mut dst, 3 * j, x * E::new(w[0], w[1], w[2]));
            }
            all.push(dst);
        }
    }
    rank(all) == 30 * 192
}

/// Low points are handled by masks on the first quarter. Only the
/// higher ones need independent coefficients in the second quarter.
pub fn eligible(qs: &[u64]) -> bool {
    qs.len() == 57
        && qs
            .iter()
            .enumerate()
            .all(|(i, &x)| (1 << 17..1 << 28).contains(&x) && qs[..i].iter().all(|&y| x >> 4 != y >> 4))
        && qs.iter().filter(|&&x| x < 1 << 18).count() <= 14
        && qs.iter().filter(|&&x| x < 1 << 19).count() <= 40
        && qs.iter().filter(|&&x| (1 << 19..1 << 20).contains(&x)).count() <= 32
}

pub fn check(c: &Tape, sets: &[Coefficients], low: bool) -> bool {
    let ok = if low {
        eligible_low(&c.queries)
    } else {
        let (_, r) = early_test(&c.queries);
        let ok = eligible(&c.queries);
        ok && r == BASE
    };
    if !ok || !c.ordinary || !c.layers.iter().all(|l| full(l.segment)) {
        println!("query or field tests failed, query validity {ok}");
        return false;
    }
    let profiles = points(c);
    if !short_ranks(c, &profiles) {
        println!("public short ranks failed");
        return false;
    }
    let sub = Subspace::new(24);
    let values: Vec<_> = c.queries.iter().map(|&x| sub.at(K(x))).collect();
    let high = values
        .iter()
        .zip(&c.queries)
        .filter(|&(_, &x)| x >= 1 << 20)
        .map(|(w, _)| w.clone())
        .collect::<Vec<_>>();
    let visible = values
        .iter()
        .zip(&c.queries)
        .filter(|&(_, &x)| x < 1 << 20)
        .map(|(w, _)| w.clone())
        .collect::<Vec<_>>();
    let first = if low {
        early_count(&profiles) == 3 * 192
    } else {
        counts(&profiles, &values) == BASE + 3 * 192
    };
    let second = (0..2).all(|j| secondary(&profiles, j) == 384);
    let projected = high.is_empty() || (0..2).all(|b| edge_subset(&profiles, &high, b));
    println!("count tests {first} and {second}, projected base test {projected}");
    if !(first && second && projected) {
        return false;
    }
    for (j, set) in sets.iter().enumerate() {
        if !set_check(&profiles, &visible, set, !visible.is_empty()) {
            println!("coefficient test {j} failed");
            return false;
        }
    }
    let grid = grid_part(c, &profiles, &high, high.is_empty(), 10000)
        || grid_part(c, &profiles, &high, high.is_empty(), main_grid().len());
    println!("{} coefficient sets passed, grid {grid}", sets.len());
    grid
}

pub fn exercise(c: &mut Tape, sets: &[Coefficients]) {
    assert!(check(c, sets, false));
    for (j, x) in [131073, 300000, 580000, 1300000].into_iter().enumerate() {
        c.queries[j] = x;
    }
    assert!(check(c, sets, false));
    let x = c.layers[0].pack[1];
    c.layers[0].pack[1] = c.layers[0].pack[2];
    assert!(!check(c, sets, false));
    c.layers[0].pack[1] = x;
    c.queries = (0..57).map(|i| (1 << 17) + i * 15013).collect();
    assert!(eligible_low(&c.queries));
    assert!(check(c, sets, true));
    println!("public fast and low range controls passed");
}

fn edge_subset(profiles: &[Point], values: &[Vec<K>], b: usize) -> bool {
    let indices = bin(b).into_iter().map(|p| p << 4).collect::<Vec<_>>();
    let n = values.len();
    let mut rows = vec![vec![0; n + POINTS * 3]; indices.len()];
    base(&mut rows, &indices, values, 0);
    for (r, &i) in rows.iter_mut().zip(&indices) {
        for (j, profile) in profiles.iter().enumerate() {
            scalar(r, n + 3 * j, profile.at(i >> 4));
        }
    }
    rank(rows) == 64 * n + POINTS * 192
}

/// Test the frequency of the word condition independently of the child,
/// the native oracle and all coins subsequently used for actual proofs.
pub fn fast_route(stream: &mut impl std::io::Read) -> bool {
    let _stage = tracing::info_span!("large_route").entered();
    let mut good = 0;
    for _ in 0..1024 {
        let mut q = Vec::with_capacity(NUM);
        for _ in 0..256 {
            let x = word(stream) & ((1 << 28) - 1);
            if x >= 1 << 17 && q.iter().all(|&u| u >> 4 != x >> 4) {
                q.push(x);
                if q.len() == NUM {
                    break;
                }
            }
        }
        if q.len() != NUM {
            return false;
        }
        if eligible(&q) && early_test(&q).1 == BASE {
            good += 1;
            if good == 64 {
                return true;
            }
        }
    }
    false
}
