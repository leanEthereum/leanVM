//! Binary ranks of the public weights in the larger layout.
//!
//! No child or permutation input is used. An independent draw is conditioned on
//! the public domain cutoff and distinct quotients. This is a test of matrices,
//! without a bound on the probability of rejection.

use std::fs::File;
use std::io::{BufReader, Read};
use verifier::{E, K, Subspace};

pub(crate) type Row = Vec<u64>;
const NUM: usize = 57;
const LOW: usize = NUM * 64;
const FULL: usize = LOW + 60 * 192;

fn add(a: &mut [u64], b: &[u64]) {
    assert_eq!(a.len(), b.len());
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y;
    }
}

// Group eight pivot bits. Pick a basis using just their projections, then
// clear each remaining vector with a single sum of the corresponding rows.
pub(crate) fn rank(mut rows: Vec<Row>) -> usize {
    let columns = rows[0].len();
    prefix(&mut rows, columns)
}

/// Clear the prefix columns. Rows beyond the pivots span the image at zero prefix.
pub(crate) fn prefix(rows: &mut [Row], columns: usize) -> usize {
    let width = rows[0].len();
    assert!(rows.iter().all(|r| r.len() == width));
    let mut n = 0;
    let mut table = vec![0u64; 256 * width];
    assert!(columns <= width);
    for col in (0..64 * columns).step_by(8) {
        let j = col / 64;
        let key = |r: &[u64]| (r[j] >> (col % 64)) as u8;
        let start = n;
        let mut basis = [0; 8];
        for i in start..rows.len() {
            let mut v = key(&rows[i]);
            while v != 0 {
                let k = v.trailing_zeros() as usize;
                if basis[k] == 0 {
                    basis[k] = v;
                    rows.swap(n, i);
                    n += 1;
                    break;
                }
                v ^= basis[k];
            }
            if n == start + 8 {
                break;
            }
        }
        if start == n {
            continue;
        }
        if n == rows.len() {
            return n;
        }
        let stride = width - j;
        let mut p = start;
        let mut mask = 0u8;
        for b in 0..8 {
            let bit = 1 << b;
            let Some(i) = (p..n).find(|&i| key(&rows[i]) & bit != 0) else {
                continue;
            };
            rows.swap(p, i);
            mask |= bit;
            let (before, after) = rows[start..n].split_at_mut(p - start);
            let (row, after) = after.split_first_mut().unwrap();
            for r in before.iter_mut().chain(after) {
                if key(r) & bit != 0 {
                    add(&mut r[j..], &row[j..]);
                }
            }
            p += 1;
        }
        assert_eq!(p, n);
        let mut active = 0;
        table[..stride].fill(0);
        for row in &rows[start..n] {
            let bit = (key(row) & mask) as usize;
            assert!(bit.is_power_of_two() && active & bit == 0);
            let (lower, upper) = table.split_at_mut(bit * stride);
            let mut t = active;
            loop {
                let r = t * stride..(t + 1) * stride;
                upper[r.clone()].copy_from_slice(&lower[r.clone()]);
                add(&mut upper[r], &row[j..]);
                if t == 0 {
                    break;
                }
                t = (t - 1) & active;
            }
            active |= bit;
        }
        for r in &mut rows[n..] {
            let offset = usize::from(key(r) & mask) * stride;
            add(&mut r[j..], &table[offset..offset + stride]);
            debug_assert_eq!(key(r), 0);
        }
    }
    n
}

fn self_check() {
    let mut seed = 19u64;
    let mut next = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        seed ^ (seed >> 23)
    };
    for words in 1..=5 {
        for n in [1, 7, 8, 19, 63, 75, 129, 221, 390] {
            let mask = if n % 2 == 0 { 0x98766543_218090ac } else { u64::MAX };
            let mut a: Vec<Row> = (0..n).map(|_| (0..words).map(|_| next() & mask).collect()).collect();
            a.push(a[0].clone());
            a.push(vec![0; words]);
            let actual = rank(a.clone());
            let mut k = 0;
            for j in 0..words * 64 {
                let has = |r: &Row| r[j / 64] >> (j % 64) & 1 != 0;
                if let Some(i) = (k..a.len()).find(|&i| has(&a[i])) {
                    a.swap(k, i);
                    let (p, q) = a.split_at_mut(k + 1);
                    for r in q {
                        if has(r) {
                            add(r, &p[k]);
                        }
                    }
                    k += 1;
                }
            }
            assert_eq!(actual, k);
        }
    }
}

fn base_rows(values: &[Vec<K>], shift: usize) -> Vec<Row> {
    let mut rows = vec![vec![0; values.len()]; 4096];
    for (j, basis) in values.iter().enumerate() {
        rows[0][j] = 1;
        for (b, &x) in basis[shift..shift + 12].iter().enumerate() {
            for i in 0..1 << b {
                rows[i + (1 << b)][j] = (K(rows[i][j]) * x).0;
            }
        }
    }
    rows
}

/// Count the rank of every list of high multipliers after the query cutoff.
pub fn high_ranks() {
    self_check();
    let subspace = Subspace::new(23);
    for (start, cutoff) in [(12, 23), (13, 23), (16, 23), (9, 21)] {
        let mut hist = [[0; 65]; 4];
        for x in (1u64 << cutoff..1 << 28).step_by(1 << start) {
            let values = subspace.at(K(x));
            let mut monomials = [K::ONE; 128];
            for (j, &v) in values[start..start + 7].iter().enumerate() {
                for i in 0..1 << j {
                    monomials[i + (1 << j)] = monomials[i] * v;
                }
            }
            let mut pivots = [0u64; 64];
            let mut size = 0;
            let mut pos = 0;
            for (h, last) in hist.iter_mut().zip([64, 72, 80, 128]) {
                while pos < last && size < 64 {
                    let mut v = monomials[pos].0;
                    while v != 0 {
                        let i = v.trailing_zeros() as usize;
                        if pivots[i] == 0 {
                            pivots[i] = v;
                            size += 1;
                            break;
                        }
                        v ^= pivots[i];
                    }
                    pos += 1;
                }
                h[size] += 1;
            }
        }
        for (h, last) in hist.iter().zip([64, 72, 80, 128]) {
            let counts = h.iter().enumerate().filter(|(_, n)| **n != 0).collect::<Vec<_>>();
            println!("start {start} cutoff {cutoff} count {last} histogram {counts:?}");
            if start == 9 && last == 128 {
                assert_eq!(h[64], (1 << 19) - (1 << 12));
            }
        }
    }
}

pub(crate) fn word(stream: &mut impl Read) -> u64 {
    let mut bytes = [0; 8];
    stream.read_exact(&mut bytes).unwrap();
    u64::from_le_bytes(bytes)
}

pub(crate) fn draw(stream: &mut impl Read, cutoff: u64) -> Vec<u64> {
    let mut xs = Vec::new();
    while xs.len() < NUM {
        let x = word(stream) & ((1 << 28) - 1);
        if x >= cutoff && xs.iter().all(|&a| a >> 4 != x >> 4) {
            xs.push(x);
        }
    }
    xs
}

// Square-free monomials, split so one multiplication per position suffices.
struct Profile {
    low: Vec<E>,
    high: Vec<E>,
    mask: usize,
    bits: usize,
}

impl Profile {
    fn new(ratios: &[E], mask: usize, bits: usize) -> Self {
        let monomials = |xs: &[E]| {
            let mut out = vec![E::ONE];
            for &x in xs {
                let n = out.len();
                for i in 0..n {
                    out.push(out[i] * x);
                }
            }
            out
        };
        Self {
            low: monomials(&ratios[..9]),
            high: monomials(&ratios[9..]),
            mask,
            bits,
        }
    }

    fn at(&self, i: usize) -> E {
        if i & self.mask == self.bits {
            self.low[i & 511] * self.high[i >> 9]
        } else {
            E::ZERO
        }
    }
}

fn profiles(stream: &mut impl Read) -> Vec<Profile> {
    // Bit zero of the grid index is the slot. Remaining bits are the pack.
    let mut point = || {
        (0..18)
            .map(|_| {
                let x = E::new(word(stream), word(stream), word(stream));
                assert!(x != E::ZERO && x != E::ONE);
                x * (E::ONE + x).inv()
            })
            .collect::<Vec<_>>()
    };
    let z = point();
    let mut rows = Vec::new();
    for _ in 0..2 {
        let a = point();
        for i in 0..2 {
            rows.push(Profile::new(&a, 1, i));
        }
        for h in 1..=15 {
            let v = [&z[..=h], &a[h + 1..]].concat();
            rows.push(Profile::new(&v, 0, 0));
        }
    }
    for i in 0..2 {
        rows.push(Profile::new(&z, 1 << 17, i << 17));
    }
    for _ in 0..12 {
        let a = point();
        for i in 0..2 {
            rows.push(Profile::new(&a, 1, i));
        }
    }
    assert_eq!(rows.len(), 60);
    rows
}

fn grid_rank(values: &[Vec<K>], profiles: &[Profile], count: usize) -> usize {
    let indices = (0..1usize << 18)
        .map(|i| (i * 174367 + 4159) & ((1 << 18) - 1))
        .filter(|i| (i >> 7) & 3 != 3 && (i >> 9) & 7 != 7)
        .take(count)
        .collect::<Vec<_>>();
    assert_eq!(indices.len(), count);
    let mut rows = vec![vec![0; FULL / 64]; count];
    for (j, basis) in values.iter().enumerate() {
        let mut at = vec![K::ONE];
        for b in std::iter::once(0).chain(4..21) {
            for i in 0..at.len() {
                at.push(at[i] * basis[b]);
            }
        }
        for (r, &i) in rows.iter_mut().zip(&indices) {
            r[j] = at[i].0;
        }
    }
    for (j, p) in profiles.iter().enumerate() {
        for (r, &i) in rows.iter_mut().zip(&indices) {
            let x = p.at(i);
            r[NUM + 3 * j..NUM + 3 * j + 3].copy_from_slice(&[x.c0, x.c1, x.c2]);
        }
    }
    rank(rows)
}

/// Test the weights in early.md after the subspace recurrence.
fn words_pass(values: &[Vec<K>]) -> bool {
    rank(base_rows(values, 4)) == LOW
}

/// Return the cutoff and distinctness condition and the words rank separately.
pub fn early_test(positions: &[u64]) -> (bool, usize) {
    assert_eq!(positions.len(), NUM);
    let mut eligible = true;
    for (i, &x) in positions.iter().enumerate() {
        assert!(x < 1 << 28);
        eligible &= x >= 1 << 21 && positions[..i].iter().all(|&y| x >> 4 != y >> 4);
    }
    let sub = Subspace::new(24);
    let values: Vec<_> = positions.iter().map(|&x| sub.at(K(x))).collect();
    (eligible, rank(base_rows(&values, 4)))
}

pub fn early(trials: usize) {
    self_check();
    let subspace = Subspace::new(23);
    let mut stream = BufReader::new(File::open("/dev/urandom").unwrap());
    let mut passed = 0;
    let mut low = [0; 3];
    for n in 0..trials {
        let xs = draw(&mut stream, 1 << 21);
        for &x in &xs {
            low[usize::from(x >= 1 << 22) + usize::from(x >= 1 << 23)] += 1;
        }
        let values: Vec<_> = xs.iter().map(|&x| subspace.at(K(x))).collect();
        if n == 0 {
            let mut duplicate = values.clone();
            duplicate[1] = duplicate[0].clone();
            assert!(!words_pass(&duplicate));
        }
        if words_pass(&values) {
            passed += 1;
        } else {
            println!("draw {n}, deficient rank, positions {xs:?}");
        }
    }
    println!("{passed} of {trials} passed the early words test, counts by range {low:?}");
}

pub fn run(grid: bool, trials: usize) {
    self_check();
    let subspace = Subspace::new(23);
    let mut stream = BufReader::new(File::open("/dev/urandom").unwrap());
    let mut passed = 0;
    for n in 0..trials {
        let xs = draw(&mut stream, 1 << 23);
        let values: Vec<_> = xs.iter().map(|&x| subspace.at(K(x))).collect();
        let counts = rank(base_rows(&values, 1));
        let words = rank(base_rows(&values, 4));
        if (counts, words) != (LOW, LOW) {
            println!("draw {n}, ranks {counts}, {words}, positions {xs:?}");
            continue;
        }
        if grid {
            let p = profiles(&mut stream);
            let mut d = grid_rank(&values, &p, 16384);
            if d != FULL {
                println!("draw {n}, partial grid rank {d}, checking all positions");
                d = grid_rank(&values, &p, 384 * 448);
            }
            println!("draw {n}, ranks {counts}, {words}, {d}");
            if d != FULL {
                continue;
            }
        }
        passed += 1;
    }
    println!("{passed} of {trials} passed, grid included {grid}");
}

/// Sample the conditional position law. Count all failures of rank and tails.
pub fn mixed_sample() {
    use crate::P;
    use isa::Prover;
    self_check();
    let mut passed = 0;
    let mut tested = 0;
    for _ in 0..16 {
        let batches = P::map_collect(512, |_| {
            let mut stream = BufReader::new(File::open("/dev/urandom").unwrap());
            let mut n = 0;
            for _ in 0..32 {
                let q = draw(&mut stream, 1 << 17);
                let (_, r) = early_test(&q);
                if crate::profiles::joint::eligible(&q) && r == LOW {
                    n += 1;
                } else {
                    println!("failed list, rank {r}, {q:?}");
                }
            }
            n
        });
        tested += batches.len() * 32;
        passed += batches.into_iter().sum::<usize>();
        println!("mixed sample passed {passed} of {tested}");
    }
    assert_eq!(tested, 1 << 18);
}
