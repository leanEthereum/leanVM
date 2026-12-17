//! Pairs of high groups in the enlarged public query matrix.
//!
//! The fast certificate reduces the second row space by the first, then
//! projects to the last 128 coordinates. Independence there suffices.
//! A failed projection falls back to full binary elimination.

use crate::P;
use isa::Prover;
use verifier::{K, Subspace};

const START: usize = 1 << 11;
const END: usize = 1 << 18;
const TILE: usize = 128;

struct Group {
    pivots: [u64; 3],
    rows: [[u64; 3]; 64],
}

fn high(sub: &Subspace, g: usize) -> [u64; 192] {
    let z = sub.at(K((g as u64) << 10));
    let mut a = [1u64; 192];
    for j in 1usize..192 {
        let t = j.trailing_zeros() as usize;
        a[j] = (K(a[j & (j - 1)]) * z[10 + t]).0;
    }
    a
}

impl Group {
    fn new(sub: &Subspace, g: usize) -> Self {
        let cols = high(sub, g);
        let mut rows = [[0u64; 3]; 64];
        for (i, &x) in cols.iter().enumerate() {
            for (b, row) in rows.iter_mut().enumerate() {
                row[i / 64] |= ((x >> b) & 1) << (i % 64);
            }
        }
        let mut pivots = [0u64; 3];
        let mut r = 0;
        for j in 0..192 {
            let pos = j / 64;
            let flag = 1 << (j % 64);
            if let Some(k) = (r..64).find(|&i| rows[i][pos] & flag != 0) {
                rows.swap(k, r);
                let a = rows[r];
                for (i, row) in rows.iter_mut().enumerate() {
                    if i != r && row[pos] & flag != 0 {
                        for (x, y) in row.iter_mut().zip(a) {
                            *x ^= y;
                        }
                    }
                }
                r += 1;
                pivots[pos] |= flag;
                if r == 64 {
                    break;
                }
            }
        }
        assert_eq!(r, 64);
        let mut index = 0;
        for (k, &p) in pivots.iter().enumerate() {
            for j in 0..64 {
                if p >> j & 1 != 0 {
                    for (i, row) in rows.iter().enumerate() {
                        assert_eq!(row[k] >> j & 1, u64::from(i == index));
                    }
                    index += 1;
                }
            }
        }
        assert_eq!(index, 64);
        Self { pivots, rows }
    }
}

struct Reducer {
    mask: [u64; 3],
    tail: [u128; 192],
}

fn tail(x: &[u64; 3]) -> u128 {
    x[1] as u128 | ((x[2] as u128) << 64)
}

impl Reducer {
    fn new(g: &Group) -> Self {
        let mut a = [0u128; 192];
        let mut i = 0;
        for (j, item) in a.iter_mut().enumerate() {
            if g.pivots[j / 64] >> (j % 64) & 1 != 0 {
                *item = tail(&g.rows[i]);
                i += 1;
            }
        }
        Self {
            mask: g.pivots,
            tail: a,
        }
    }

    fn separate(&self, other: &Group) -> bool {
        let mut pivot = [0u128; 128];
        for row in &other.rows {
            let mut v = tail(row);
            for (k, &x) in row.iter().enumerate() {
                let mut p = x & self.mask[k];
                while p != 0 {
                    v ^= self.tail[k * 64 + p.trailing_zeros() as usize];
                    p &= p - 1;
                }
            }
            loop {
                if v == 0 {
                    return false;
                }
                let t = v.trailing_zeros() as usize;
                let a = pivot[t];
                if a == 0 {
                    pivot[t] = v;
                    break;
                }
                v ^= a;
            }
        }
        true
    }
}

fn exact(a: &[u64; 192], b: &[u64; 192]) -> bool {
    crate::weights::rank(a.iter().zip(b).map(|(&x, &y)| vec![x, y]).collect()) == 128
}

fn tile(groups: &[Group], t: usize) -> (u64, u64, u64) {
    let sub = Subspace::new(18);
    let mut count = 0;
    let mut slow = 0;
    let mut bad = 0;
    for i in t * TILE..(t + 1) * TILE {
        let basis = Reducer::new(&groups[i]);
        assert!(!basis.separate(&groups[i]));
        for (j, g) in groups[..i].iter().enumerate() {
            count += 1;
            if !basis.separate(g) {
                slow += 1;
                if !exact(&high(&sub, START + i), &high(&sub, START + j)) {
                    bad += 1;
                }
            }
        }
    }
    (count, slow, bad)
}

pub fn run(n: usize) {
    let _stage = tracing::info_span!("high_pairs").entered();
    assert!(n > 0 && n <= (END - START) / TILE);
    let sub = Subspace::new(18);
    let groups = P::map_collect(n * TILE, |j| Group::new(&sub, START + j));
    let mut counts = (0u64, 0u64, 0u64);
    for first in (0..n).step_by(64) {
        let end = n.min(first + 64);
        let results = P::map_collect(end - first, |j| tile(&groups, end - 1 - j));
        for (size, slow, bad) in results {
            counts.0 += size;
            counts.1 += slow;
            counts.2 += bad;
        }
        let m = (end * TILE) as u64;
        assert_eq!(counts.0, m * (m - 1) / 2);
        println!(
            "groups {m} pairs {} direct checks {} exceptions {}",
            counts.0, counts.1, counts.2
        );
    }
    if START + n * TILE == END {
        println!("all eligible groups included");
    }
}
