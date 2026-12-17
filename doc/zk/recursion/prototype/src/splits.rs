//! A necessary condition for two distinct query blocks to have a common
//! binary functional. Test complementary sets of six basis factors. The
//! resulting signatures are invariant under the lowest variable bit.

use crate::P;
use experimental_lean_vm_core::cpu::{from_scalar, to_scalar};
use isa::Prover;
use verifier::{E, K, Subspace};

const LO: usize = 1 << 13;
const HI: usize = 1 << 20;
const MASK: usize = (1 << 12) - 1;

fn product(x: u64, y: u64) -> u64 {
    let z = from_scalar(E::new(x, 0, 0)) * from_scalar(E::new(y, 0, 0));
    to_scalar(&z).c0
}

fn independent(x: &[K], mut mask: usize) -> bool {
    let mut values = [1; 64];
    for j in 0..6 {
        let i = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        let a = x[i].0;
        for k in 0..1 << j {
            values[k + (1 << j)] = product(values[k], a);
        }
    }
    assert_eq!(mask, 0);
    let mut pivot = [0u64; 64];
    for mut v in values {
        loop {
            if v == 0 {
                return false;
            }
            let p = &mut pivot[v.trailing_zeros() as usize];
            if *p == 0 {
                *p = v;
                break;
            }
            v ^= *p;
        }
    }
    true
}

fn signature(points: &[Vec<K>], masks: &[usize]) -> [u128; 8] {
    let mut out = [0; 8];
    for (i, &m) in masks.iter().enumerate() {
        // The three lowest variable bits only translate W_7 by a binary
        // constant in this set. Its span is unchanged.
        if independent(&points[0][4..16], m) {
            for (tag, x) in out.iter_mut().zip(points) {
                if independent(&x[4..16], m ^ MASK) {
                    *tag |= 1u128 << i;
                }
            }
        }
    }
    out
}

fn reference(x: &[K], mask: usize) -> bool {
    let mut rows = vec![vec![1u64]];
    for (i, &t) in x[4..16].iter().enumerate() {
        if mask >> i & 1 != 0 {
            for j in 0..rows.len() {
                rows.push(vec![(K(rows[j][0]) * t).0]);
            }
        }
    }
    crate::weights::rank(rows) == 64
}

fn tags(sub: &Subspace, h: usize, masks: &[usize]) -> [u128; 8] {
    let x = (h as u64) << 8;
    let values = (0..8).map(|j| sub.at(K(x + (j << 5)))).collect::<Vec<_>>();
    let out = signature(&values, masks);
    if h == LO || h == HI - 1 || h % 65536 == 31 {
        for (k, &t) in out.iter().enumerate() {
            let y = sub.at(K(x + ((k as u64) << 5) + 16));
            for (i, &m) in masks.iter().enumerate() {
                assert_eq!(t >> i & 1 != 0, reference(&y, m) && reference(&y, m ^ MASK));
            }
        }
    }
    out
}

pub fn run() {
    let _stage = tracing::info_span!("rank_signatures").entered();
    let sub = Subspace::new(15);
    let masks = (0..=MASK)
        .filter(|&m| m & 7 == 0 && m.count_ones() == 6)
        .collect::<Vec<_>>();
    assert_eq!(masks.len(), 84);
    let blocks = P::map_collect((HI - LO) / 256, |g| {
        let h = LO + 256 * g;
        (h..h + 256).flat_map(|i| tags(&sub, i, &masks)).collect::<Vec<_>>()
    });
    let mut entries: Vec<_> = blocks
        .into_iter()
        .flatten()
        .enumerate()
        .map(|(i, t)| (t, (LO * 8 + i) as u32))
        .collect();
    assert_eq!(entries.len(), 8323072);
    entries.sort_unstable();
    let mut pairs = 0u64;
    let mut largest = 0;
    let mut zeros = 0;
    let mut classes = 0;
    for group in entries.chunk_by(|a, b| a.0 == b.0) {
        let n = group.len() as u64;
        if group[0].0 == 0 {
            zeros = n;
        }
        pairs += n * (n - 1) / 2;
        largest = largest.max(n);
        classes += 1;
    }
    println!(
        "signatures {}, classes {classes}, empty {zeros}, largest {largest}, tied pairs {pairs}",
        entries.len()
    );
    refine(&sub, &entries);
}

// For the remaining ties try the next 126 complementary splits. A pair
// separated by any one of the 210 splits needs no two-block elimination.
fn refine(sub: &Subspace, entries: &[(u128, u32)]) {
    let _stage = tracing::info_span!("rank_refinement").entered();
    let masks = (0..=MASK)
        .filter(|&m| m & 7 == 4 && m.count_ones() == 6)
        .collect::<Vec<_>>();
    assert_eq!(masks.len(), 126);
    let mut tied = Vec::new();
    for group in entries.chunk_by(|a, b| a.0 == b.0) {
        if group.len() > 1 {
            tied.extend_from_slice(group);
        }
    }
    let chunks = P::map_collect(tied.len().div_ceil(256), |j| {
        let start = j * 256;
        tied[start..tied.len().min(start + 256)]
            .iter()
            .map(|&(prev, id)| {
                let x = sub.at(K((id as u64) << 5));
                let mut tag = 0u128;
                for (i, &m) in masks.iter().enumerate() {
                    if independent(&x[4..16], m) && independent(&x[4..16], m ^ MASK) {
                        tag |= 1u128 << i;
                    }
                }
                (prev, tag, id)
            })
            .collect::<Vec<_>>()
    });
    let mut data = chunks.into_iter().flatten().collect::<Vec<_>>();
    data.sort_unstable();
    assert_eq!(data.len(), 869275);
    assert!(data.windows(2).all(|p| p[0].0 != p[1].0 || p[0].1 != p[1].1));
    println!("refined {} entries, no remaining ties", data.len());
}

// Check independently, using the verifier's base field multiplication and
// eliminating from the high bit down. Use the other bit-4 representative.
fn nonsingular(point: &[K], mask: usize) -> bool {
    let mut a = [1u64; 64];
    let mut n = 1;
    for j in (4..16).rev() {
        if (mask >> j) & 1 == 1 {
            for i in 0..n {
                a[n + i] = (K(a[i]) * point[j]).0;
            }
            n *= 2;
        }
    }
    assert_eq!(n, 64);
    for i in 0..64 {
        let bit = 63 - i;
        let Some(k) = (i..64).find(|&k| (a[k] >> bit) & 1 == 1) else {
            return false;
        };
        a.swap(i, k);
        let x = a[i];
        for v in &mut a[i + 1..] {
            *v ^= x & (0u64.wrapping_sub((*v >> bit) & 1));
        }
    }
    true
}

pub fn confirm() {
    let _stage = tracing::info_span!("rank_confirm").entered();
    let sub = Subspace::new(20);
    let masks = (0usize..1024)
        .filter(|x| x.count_ones() == 6)
        .map(|m| m << 6)
        .collect::<Vec<_>>();
    assert_eq!(masks.len(), 210);
    let start = 1usize << 21;
    let end = 1usize << 28;
    let blocks = P::map_collect((end - start) / 8192, |j| {
        let base = start + 8192 * j;
        (base + 16..base + 8192)
            .step_by(32)
            .map(|x| {
                let p = sub.at(K(x as u64));
                let mut result = [0u64; 4];
                for (k, &m) in masks.iter().enumerate() {
                    if nonsingular(&p, m) && nonsingular(&p, m ^ 0xfff0) {
                        result[k / 64] |= 1 << (k % 64);
                    }
                }
                result
            })
            .collect::<Vec<_>>()
    });
    let mut values = blocks.into_iter().flatten().collect::<Vec<_>>();
    assert_eq!(values.len(), 8323072);
    values.sort_unstable();
    assert!(values.windows(2).all(|pair| pair[0] != pair[1]));
    println!("all {} split signatures distinct", values.len());
}

// A matched pair of quotients gives two lists of 128 high products. Their
// joint binary rank determines whether the 64 query positions form a basis.
type High = [u64; 128];

fn high(sub: &Subspace, h: usize) -> High {
    let x = sub.at(K((h as u64) << 9));
    let mut cols = [1u64; 128];
    for i in 0..7 {
        for j in 0..1 << i {
            cols[j + (1 << i)] = (K(cols[j]) * x[9 + i]).0;
        }
    }
    cols
}

fn complementary(a: &High, b: &High) -> bool {
    let mut pivots = [0u128; 128];
    for (&x, &y) in a.iter().zip(b) {
        let mut v = (x as u128) | ((y as u128) << 64);
        loop {
            if v == 0 {
                return false;
            }
            let p = &mut pivots[v.trailing_zeros() as usize];
            if *p == 0 {
                *p = v;
                break;
            }
            v ^= *p;
        }
    }
    true
}

const HALF: usize = 128;
fn augment(i: usize, values: &[High], used: &mut [bool], prev: &mut [usize]) -> bool {
    if used[i] {
        return false;
    }
    used[i] = true;
    for vacant in [true, false] {
        for j in 0..HALF {
            let k = (j + i) % HALF;
            if (prev[k] == HALF) != vacant || !complementary(&values[i], &values[HALF + k]) {
                continue;
            }
            if vacant || augment(prev[k], values, used, prev) {
                prev[k] = i;
                return true;
            }
        }
    }
    false
}

fn matching(sub: &Subspace, start: usize) -> usize {
    let values = (start..start + 2 * HALF).map(|h| high(sub, h)).collect::<Vec<_>>();
    let mut mates = [HALF; HALF];
    for i in 0..HALF {
        if !augment(i, &values, &mut [false; HALF], &mut mates) {
            println!("unmatched at block {start} index {i}");
            return 0;
        }
    }
    let mut seen = [false; HALF];
    for (j, &i) in mates.iter().enumerate() {
        assert!(!seen[i]);
        seen[i] = true;
        let rows = values[i]
            .iter()
            .zip(&values[j + HALF])
            .map(|(&a, &b)| vec![a, b])
            .collect();
        assert_eq!(crate::weights::rank(rows), 128);
    }
    assert!(seen.iter().all(|&x| x));
    HALF
}

pub fn bases() {
    let _stage = tracing::info_span!("query_bases").entered();
    let sub = Subspace::new(15);
    let first = 1 << 12;
    let last = 1 << 19;
    let n = (last - first) / (2 * HALF);
    assert_eq!(first + 2 * n * HALF, last);
    let counts = P::map_collect(n, |g| matching(&sub, first + g * 2 * HALF));
    let total = counts.iter().sum::<usize>();
    println!("{total} disjoint query bases on {} positions", 64 * total);
    assert_eq!(total, 260096);
}

// Three groups of 64 positions each for the 12288-column test.
type Triple = [u64; 192];

fn upper(sub: &Subspace, group: usize) -> Triple {
    let x = sub.at(K((group as u64) << 10));
    let mut p = [1; 192];
    for (i, t) in p.iter_mut().enumerate().skip(1) {
        for j in 0..8 {
            if i >> j & 1 == 1 {
                *t = (K(*t) * x[10 + j]).0;
            }
        }
    }
    p
}

fn full(a: &Triple, b: &Triple, c: &Triple) -> bool {
    let mut pivots = [[0u64; 3]; 192];
    for i in 0..192 {
        let mut v = [a[i], b[i], c[i]];
        loop {
            let Some(k) = v.iter().position(|&x| x != 0) else {
                return false;
            };
            let t = 64 * k + v[k].trailing_zeros() as usize;
            if pivots[t][k] == 0 {
                pivots[t] = v;
                break;
            }
            for (x, y) in v.iter_mut().zip(pivots[t]) {
                *x ^= y;
            }
        }
    }
    true
}

fn assign(i: usize, p: &[Triple], taken: &mut [bool], mate: &mut [usize]) -> bool {
    let n = mate.len();
    for free in [true, false] {
        for u in 0..n {
            let j = (i + u) % n;
            if taken[j] || (mate[j] == n) != free || !full(&p[i], &p[n + i], &p[2 * n + j]) {
                continue;
            }
            taken[j] = true;
            if free || assign(mate[j], p, taken, mate) {
                mate[j] = i;
                return true;
            }
        }
    }
    false
}

fn check_triple(sub: &Subspace, base: usize, n: usize) -> usize {
    let p = (base..base + 3 * n).map(|h| upper(sub, h)).collect::<Vec<_>>();
    let mut mate = vec![n; n];
    for i in 0..n {
        if !assign(i, &p, &mut vec![false; n], &mut mate) {
            println!("no triple at {base} index {i}");
            return 0;
        }
    }
    let mut seen = vec![false; n];
    for (j, &i) in mate.iter().enumerate() {
        assert!(!seen[i]);
        seen[i] = true;
        let rows = (0..192).map(|r| vec![p[i][r], p[n + i][r], p[2 * n + j][r]]).collect();
        assert_eq!(crate::weights::rank(rows), 192);
    }
    assert!(seen.into_iter().all(|b| b));
    n
}

pub fn larger_bases() {
    let _stage = tracing::info_span!("larger_bases").entered();
    let sub = Subspace::new(18);
    let first = 1 << 11;
    let last = 1 << 18;
    let n = (last - first) / (3 * HALF);
    let mut counts = P::map_collect(n, |j| check_triple(&sub, first + j * 3 * HALF, HALF));
    let base = first + 3 * n * HALF;
    counts.push(check_triple(&sub, base, (last - base) / 3));
    let total: usize = counts.iter().sum();
    println!("{total} disjoint triples, {} positions", 192 * total);
    assert_eq!(first + 3 * total + 2, last);
    let a = upper(&sub, last - 2);
    let b = upper(&sub, last - 1);
    let rows = (0..192).map(|r| vec![a[r], b[r]]).collect();
    assert_eq!(crate::weights::rank(rows), 128);
}

pub fn low_cubes() {
    let _stage = tracing::info_span!("low_cubes").entered();
    let sub = Subspace::new(18);
    let first = 1 << 11;
    let last = 1 << 18;
    let samples = P::map_collect(last - first, |i| {
        let h = i + first;
        let mut hits = 0u64;
        for b in 0..64 {
            let x = sub.at(K(((64 * h + b) as u64) << 4));
            let ok = nonsingular(&x, 0x3f0);
            assert_eq!(ok, independent(&x[4..10], 63));
            hits += u64::from(ok);
        }
        hits
    });
    let mut hist = [0u64; 65];
    let mut cubes = 0u64;
    for v in samples {
        hist[v as usize] += 1;
        cubes += v * v * v;
    }
    assert_eq!(hist.iter().sum::<u64>(), (last - first) as u64);
    println!("low group counts {hist:?}");
    println!("sum of cubes {cubes}");
}
