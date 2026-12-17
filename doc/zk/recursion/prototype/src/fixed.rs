//! The binary rank with one fixed output functional across all query points.
//! The top degree of a product of linear forms has the minors below as coefficients.

use crate::P;
use isa::Prover;
use verifier::{K, Subspace};

fn minors(a: &[Vec<K>], rows: usize, cols: usize) -> K {
    if rows == 0 {
        return K::ONE;
    }
    let i = rows.trailing_zeros() as usize;
    let mut rem = cols;
    let mut p = K::ZERO;
    while rem != 0 {
        let j = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let t = a[j][i];
        if t != K::ZERO {
            p = p + t * minors(a, rows & (rows - 1), cols ^ (1 << j));
        }
    }
    p
}

fn rank(xs: impl Iterator<Item = u64>) -> usize {
    let mut pivot = [0u64; 64];
    let mut d = 0;
    for mut x in xs {
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            if pivot[i] == 0 {
                pivot[i] = x;
                d += 1;
                if d == 64 {
                    return d;
                }
                break;
            }
            x ^= pivot[i];
        }
    }
    d
}

fn combine(table: &[Vec<u64>], mut m: usize, acc: &mut [u64]) {
    while m != 0 {
        let h = m.trailing_zeros() as usize;
        m &= m - 1;
        for (v, &c) in acc.iter_mut().zip(&table[h]) {
            *v ^= c;
        }
    }
}

fn degree_test(table: &[Vec<u64>]) -> (usize, usize) {
    let size = 1usize << table.len();
    let tasks = size.min(256);
    let part = size / tasks;
    P::map_collect(tasks, |j| {
        let start = j * part;
        let mut acc = vec![0; table[0].len()];
        let mut out = (65, 0);
        combine(table, start ^ (start >> 1), &mut acc);
        for k in start..start + part {
            if k != start {
                combine(table, 1 << k.trailing_zeros(), &mut acc);
            }
            if k != 0 {
                out = out.min((rank(acc.iter().copied()), k ^ (k >> 1)));
            }
        }
        out
    })
    .into_iter()
    .min()
    .unwrap()
}

fn subsets(width: usize, t: u32) -> Vec<usize> {
    (0usize..1 << width).filter(|m| m.count_ones() == t).collect()
}

pub fn run() {
    let _stage = tracing::info_span!("fixed_output").entered();
    let sub = Subspace::new(16);
    let a = (10..27).map(|j| sub.at(K(1 << j))[10..16].to_vec()).collect::<Vec<_>>();
    assert_eq!(rank(a.iter().flatten().map(|v| v.0)), 64);
    let mut count = 1;
    for t in 2..=6 {
        let rows = subsets(6, t);
        let cols = subsets(17, t);
        let table = rows
            .iter()
            .map(|&s| cols.iter().map(|&r| minors(&a, s, r).0).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let worst = degree_test(&table);
        println!(
            "degree {t}, {} combinations on {} coefficients, least rank {} at mask {}",
            (1 << rows.len()) - 1,
            cols.len(),
            worst.0,
            worst.1
        );
        count += rows.len();
        assert_eq!(worst.0, 64);
    }
    assert_eq!(count, 58);
    println!("uniform fixed projection rank at least {}", 64 * count);
}

// Counts for the low degrees on the smaller cubes.
#[derive(Default)]
struct Count {
    tests: u64,
    exceptions: u64,
    lines: u64,
    short: Vec<u64>,
}

fn reduce(pivots: &mut [u64; 64], xs: &[u64]) {
    for &v in xs {
        let mut x = v;
        while x != 0 {
            let j = x.trailing_zeros() as usize;
            if pivots[j] == 0 {
                pivots[j] = x;
                break;
            }
            x ^= pivots[j];
        }
    }
}

// All nonzero binary forms killing the reduced rows, in polynomial coordinates.
fn killing(pivots: &[u64; 64]) -> Vec<u64> {
    let mut ret = vec![0u64];
    for (i, &p) in pivots.iter().enumerate() {
        if p != 0 {
            continue;
        }
        let mut w = 1 << i;
        for (j, &v) in pivots[..i].iter().enumerate().rev() {
            if (v & w).count_ones() & 1 != 0 {
                w |= 1 << j;
            }
        }
        assert!(pivots.iter().all(|x| (x & w).count_ones() & 1 == 0));
        assert!(ret.len() < 1 << 18);
        for j in 0..ret.len() {
            ret.push(ret[j] ^ w);
        }
    }
    ret.swap_remove(0);
    ret
}

type Degree = Vec<Vec<u64>>;

fn project(d: &Degree, w: u64) -> usize {
    assert!(d.len() < 64);
    rank((0..d[0].len()).map(|j| {
        d.iter()
            .enumerate()
            .fold(0u64, |z, (i, x)| z | ((((x[j] & w).count_ones() & 1) as u64) << i))
    }))
}

fn test(pivots: &[u64; 64], v: &[u64], d: &[Degree], count: &mut Count) {
    count.tests += 1;
    let mut p = *pivots;
    reduce(&mut p, v);
    if !p.contains(&0) {
        return;
    }
    count.exceptions += 1;
    for x in killing(&p) {
        count.lines += 1;
        let a = project(&d[0], x);
        let b = project(&d[1], x);
        let c = project(&d[2], x);
        if a + b + c < 35 {
            count.short.push(x);
        }
    }
}

fn report(label: &str, c: &[Count]) {
    println!(
        "{label}: {} tests, {} nontrivial kernels, {} forms checked",
        c.iter().map(|v| v.tests).sum::<u64>(),
        c.iter().map(|v| v.exceptions).sum::<u64>(),
        c.iter().map(|v| v.lines).sum::<u64>()
    );
    let mut few = c.iter().flat_map(|v| v.short.iter().copied()).collect::<Vec<_>>();
    few.sort_unstable();
    few.dedup();
    if !few.is_empty() {
        let seven = coefficients(9);
        let least = few
            .iter()
            .map(|&w| seven.iter().map(|d| project(d, w)).sum::<usize>())
            .min()
            .unwrap();
        println!("{} exceptional functionals, seven-factor minimum {least}", few.len());
        assert!(least >= 114);
    }
}

fn combinations(t: &Degree) -> Degree {
    (0..1 << t.len())
        .map(|m| {
            let mut acc = vec![0; t[0].len()];
            combine(t, m, &mut acc);
            acc
        })
        .collect()
}

// The columns of the projected linear term lie in one of these spaces.
fn spaces() -> Vec<Vec<usize>> {
    let mut out = vec![vec![0]];
    for i in 1..64 {
        out.push(vec![0, i]);
        for j in i + 1..64 {
            if (i ^ j) > j {
                out.push(vec![0, i, j, i ^ j]);
            }
        }
    }
    assert_eq!(out.len(), 1 + 63 + 651);
    out
}

fn small_linear(d: &[Degree], pairs: &Degree) {
    let list = spaces();
    let linear = combinations(&d[0]);
    let stats = P::map_collect(list.len(), |i| {
        let space = &list[i];
        let mut p = [0u64; 64];
        for (j, v) in linear.iter().enumerate().skip(1) {
            if space.iter().all(|x| (x & j).count_ones() & 1 == 0) {
                reduce(&mut p, v);
            }
        }
        let mut c = Count::default();
        for v in &pairs[1..pairs.len() / space.len()] {
            test(&p, v, d, &mut c);
        }
        c
    });
    report("linear dimension at most two", &stats);
}

fn pair_subspace(d: &[Degree], pairs: &Degree) {
    let stats = P::map_collect(4096, |i| {
        let mut c = Count::default();
        if i != 0 {
            let mut p = [0u64; 64];
            reduce(&mut p, &pairs[i]);
            for (j, v) in pairs.iter().enumerate().take(8192).skip(i + 1) {
                if (i ^ j) > j {
                    test(&p, v, d, &mut c);
                }
            }
        }
        c
    });
    report("two quadratic combinations on the first thirteen", &stats);
}

fn cubic(d: &[Degree]) {
    let stats = P::map_collect(256, |i| {
        let mut c = Count::default();
        let t = &d[2];
        let mut acc = vec![0; t[0].len()];
        let start = i << 12;
        combine(t, start ^ (start >> 1), &mut acc);
        for m in start..start + 4096 {
            if m != start {
                combine(t, 1 << m.trailing_zeros(), &mut acc);
            }
            if m != 0 {
                test(&[0; 64], &acc, d, &mut c);
            }
        }
        c
    });
    report("cubic combinations", &stats);
}

fn coefficients(lo: usize) -> Vec<Degree> {
    let sub = Subspace::new(16);
    let a = (lo..21).map(|j| sub.at(K(1 << j))[lo..16].to_vec()).collect::<Vec<_>>();
    (1..=(16 - lo) as u32)
        .map(|t| {
            let rows = subsets(16 - lo, t);
            let cols = subsets(21 - lo, t);
            rows.iter()
                .map(|&s| cols.iter().map(|&r| minors(&a, s, r).0).collect::<Vec<_>>())
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>()
}

pub fn short() {
    let _stage = tracing::info_span!("fixed_short").entered();
    let d = coefficients(10);
    for block in &d[3..] {
        assert_eq!(degree_test(block).0, 64);
    }
    let pairs = combinations(&d[1]);
    cubic(&d);
    small_linear(&d, &pairs);
    pair_subspace(&d, &pairs);
    println!("rank at least 3648 per high quotient");
}
