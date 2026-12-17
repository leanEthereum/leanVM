//! Public binary ranks in the diagnostic guest. These tests only use draw
//! positions, field challenges and the fixed schedule. No call data enter them.

use crate::plan::{BUS, Coefficients};
use crate::tape::{Layer, Tape};
use crate::weights::{Row, draw, early_test, rank, word};
use verifier::keccak::{EMBED_BITS, RMFE_EMBED, layer_point};
use verifier::{E, K, Subspace};

pub mod joint;

const NUM: usize = 57;
const BASE: usize = NUM * 64;
const POINTS: usize = 15;

fn odds(v: E) -> E {
    v * (v + E::ONE).inv()
}

fn powers(v: &[E]) -> Vec<E> {
    let mut out = vec![E::ONE];
    for &x in v {
        for i in 0..out.len() {
            out.push(x * out[i]);
        }
    }
    out
}

fn slots(p: E) -> Vec<E> {
    let mut xs = [E::ONE; EMBED_BITS];
    for i in 1..EMBED_BITS {
        xs[i] = xs[i - 1] * p;
    }
    RMFE_EMBED
        .iter()
        .map(|&m| (0..EMBED_BITS).filter(|&i| m >> i & 1 == 1).map(|i| xs[i]).sum())
        .collect()
}

fn full(v: E) -> bool {
    let mut w = v;
    for _ in 0..64 {
        w = w.square();
    }
    if v == w {
        return false;
    }
    for _ in 64..96 {
        w = w.square();
    }
    v != w
}

fn scalar(r: &mut [u64], offset: usize, x: E) {
    r[offset..offset + 3].copy_from_slice(&[x.c0, x.c1, x.c2]);
}

/// The pack part of an equality weight, with the common scale removed.
struct Point {
    low: Vec<E>,
    high: Vec<E>,
    slot: Vec<E>,
}

impl Point {
    fn new(xs: &[E], slot: Vec<E>) -> Self {
        assert_eq!(xs.len(), 18);
        assert_eq!(slot.len(), 16);
        let p: Vec<_> = xs.iter().copied().map(odds).collect();
        Self {
            low: powers(&p[..9]),
            high: powers(&p[9..]),
            slot,
        }
    }

    fn row(xs: &[E]) -> Self {
        let slot = xs[..4].iter().copied().map(odds).collect::<Vec<_>>();
        Self::new(&xs[4..22], powers(&slot))
    }

    fn at(&self, p: usize) -> E {
        self.low[p & 511] * self.high[p >> 9]
    }

    fn step(&self, i: usize) -> E {
        self.at(i >> 4) * self.slot[i & 15]
    }
}

fn points(c: &Tape) -> Vec<Point> {
    let mut out = vec![Point::row(&c.chi)];
    for l in &c.layers {
        out.push(Point::new(&l.pack, slots(l.point)));
    }
    out.push(Point::row(&c.bus));
    out.push(Point::row(&c.opening));
    assert_eq!(out.len(), POINTS);
    out
}

fn coeff_rank(profiles: &[Point], test: &Coefficients) -> usize {
    let labels: Vec<_> = (0..POINTS).filter(|&i| test.labels >> i & 1 != 0).collect();
    let count = test.positions.len();
    assert_eq!(count, 192 * labels.len() + 16);
    if test.labels & BUS != 0 {
        let residue = test.positions[0] % 4;
        assert!(test.positions.iter().all(|&i| i % 4 == residue));
    }
    let mut rows = vec![vec![0; 3 * labels.len()]; count];
    for (r, &pos) in rows.iter_mut().zip(&test.positions) {
        for (j, &i) in labels.iter().enumerate() {
            scalar(r, 3 * j, profiles[i].step(pos));
        }
    }
    rank(rows)
}

// In bands.md each copy uses fourteen pure profiles on each of two slots
// and one list of query rows. The two copies share the thirty-two new rows.
const GRID: usize = 2 * BASE + (4 * 14 + 32) * 192;
fn grid(c: &Tape, profiles: &[Point], values: &[Vec<K>], n: usize) -> usize {
    let mut hybrid = Vec::new();
    for a in [&c.chi[4..22], &c.layers[11].pack] {
        for h in 1..=15 {
            let mut pack = a.to_vec();
            pack[..h].copy_from_slice(&c.opening[4..4 + h]);
            hybrid.push(Point::new(&pack, profiles[14].slot.clone()));
        }
    }
    let even = (0..65536)
        .map(|j| 2 * ((j * 31337 + 4159) & 65535))
        .filter(|p| (p >> 9) & 7 != 3)
        .take(n);
    let odd = (0..512).map(|j| 16384 + 2 * j + 1);
    let other = bin(2).into_iter().map(|p| p + 65536);
    let indices: Vec<_> = even
        .chain(odd)
        .map(|p| 16 * p)
        .chain(other.map(|p| 16 * p + 2))
        .collect();
    let count = indices.len();
    assert_eq!(count, n + 512 + 6544);
    let mut rows = vec![vec![0; GRID / 64]; 2 * count];
    for (copy, part) in rows.chunks_mut(count).enumerate() {
        // Adding bit zero to every base index in a copy only rescales each
        // query row in that copy by a nonzero base-field element.
        base(part, &indices, values, copy * NUM);
        for (r, &i) in part.iter_mut().zip(&indices) {
            let p = i >> 4;
            let slot = (i & 15) + copy;
            let offset = 2 * NUM + 3 * 14 * slot;
            for (j, profile) in profiles[..14].iter().enumerate() {
                scalar(r, offset + 3 * j, profile.at(p));
            }
            let common = 2 * NUM + 3 * 14 * 4;
            for (j, profile) in hybrid.iter().enumerate() {
                scalar(r, common + 3 * j, profile.step(i + copy));
            }
            scalar(r, common + 3 * (30 + (p >> 16)), profiles[14].step(i + copy));
        }
    }
    rank(rows)
}

pub fn check(c: &Tape, sets: &[Coefficients]) -> bool {
    let _stage = tracing::info_span!("large_public_weights").entered();
    if sets[0].positions.len() == 8368 {
        return joint::check(c, sets, false);
    }
    let (eligible, d) = early_test(&c.queries);
    let low = c.queries.iter().filter(|&&x| x < 1 << 21).count();
    println!("large queries below cutoff {low}");
    let degrees = c.layers.iter().all(|l| full(l.segment));
    println!("large query restriction {eligible}, binary rank {d}, full segment degrees {degrees}");
    if !eligible || !degrees || d != BASE || !c.ordinary {
        return false;
    }
    let sub = Subspace::new(24);
    let values = c.queries.iter().map(|&x| sub.at(K(x))).collect::<Vec<_>>();
    let profiles = points(c);
    let count = counts(&profiles, &values);
    let seconds = [0, 1].map(|r| secondary(&profiles, r));
    let edges = [0, 1].map(|b| edge(&profiles, &values, b));
    println!("large count rank {count}, secondary {seconds:?}, base edges {edges:?}");
    if count != BASE + 3 * 192 || seconds != [384; 2] || edges != [BASE + POINTS * 192; 2] {
        return false;
    }
    let mut tested = 0;
    for (j, set) in sets.iter().enumerate() {
        let d = coeff_rank(&profiles, set);
        if d + 16 != set.positions.len() {
            println!(
                "large coefficient set {j} has rank {d}, uses {} positions",
                set.positions.len()
            );
        } else {
            tested += 1;
        }
    }
    println!("large coefficient sets {tested} of {}", sets.len());
    // A full minor in the subset suffices. On failure use every position.
    let mut g = grid(c, &profiles, &values, 8192);
    if g != GRID {
        println!("large partial grid rank {g}, using all positions");
        g = grid(c, &profiles, &values, 57344);
    }
    println!("large joint grid rank {g} of {GRID}");
    tested == sets.len() && g == GRID
}

// This fixed test vector is only for the positive and negative controls.
pub fn synthetic() -> Tape {
    let mut seed = 1u64;
    let bytes: [u8; 16384] = std::array::from_fn(|_| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 56) as u8
    });
    let mut stream = bytes.as_slice();
    let mut queries = draw(&mut stream, 1 << 23);
    queries[0] = (1 << 21) + (word(&mut stream) & ((1 << 21) - 1));
    queries[1] = (1 << 22) + (word(&mut stream) & ((1 << 22) - 1));
    let mut r = || E::new(word(&mut stream), word(&mut stream), word(&mut stream));
    Tape {
        z: (0..30).map(|_| r()).collect(),
        address: [r(), r()],
        memory_tag: r(),
        a: std::array::from_fn(|_| r()),
        bus: (0..29).map(|_| r()).collect(),
        chi: (0..22).map(|_| r()).collect(),
        layers: (0..12)
            .map(|_| Layer {
                point: layer_point(r()),
                pack: (0..18).map(|_| r()).collect(),
                segment: r(),
            })
            .collect(),
        opening: (0..28).map(|_| r()).collect(),
        ring: (0..16).map(|_| r()).collect(),
        pi: r(),
        batch: r(),
        t: (0..6).map(|_| r()).collect(),
        queries,
        ordinary: true,
    }
}

pub fn exercise(sets: &[Coefficients]) {
    let mut c = synthetic();
    if sets[0].positions.len() == 8368 {
        return joint::exercise(&mut c, sets);
    }
    assert!(!full(E::GEN) && !full(E::ONE));
    assert!(check(&c, sets));
    c.layers[1].segment = E::GEN;
    assert!(!check(&c, sets));
    let mut profiles = points(&c);
    profiles[2] = Point::new(&c.layers[0].pack, slots(c.layers[0].point));
    assert_eq!(coeff_rank(&profiles, &sets[0]), 192 * 11);
    let q = c.queries[0];
    c.queries[1] = q ^ 1;
    assert!(!early_test(&c.queries).0);
    println!("large public weights controls passed");
}

// Base-field coefficients of a sparse selection of indices in the novel basis.
fn base(rows: &mut [Row], indices: &[usize], values: &[Vec<K>], offset: usize) {
    assert_eq!(rows.len(), indices.len());
    for (j, v) in values.iter().enumerate() {
        let products = |xs: &[K]| {
            let mut a = vec![K::ONE];
            for &x in xs {
                for i in 0..a.len() {
                    a.push(x * a[i]);
                }
            }
            a
        };
        let a = products(&v[..11]);
        let b = products(&v[11..21]);
        for (r, &i) in rows.iter_mut().zip(indices) {
            r[offset + j] = (a[i & 2047] * b[i >> 11]).0;
        }
    }
}

fn secondary(profiles: &[Point], parity: usize) -> usize {
    let indices = (0..280)
        .map(|j| 4 * j + parity)
        .chain((0..120).map(|j| 4 * j + 2 + parity));
    let rows = indices
        .map(|j| {
            assert!(j < 1344);
            let mut r = vec![0; 6];
            scalar(&mut r, 0, profiles[0].step(2 * j));
            scalar(&mut r, 3, profiles[13].step(2 * j));
            r
        })
        .collect();
    rank(rows)
}

fn counts(profiles: &[Point], values: &[Vec<K>]) -> usize {
    // A swap is between two consecutive rows. Summing them removes bit zero
    // from the terminal and splits the two bus residues by bit one.
    let first = (0..4096).map(|j| 16 * j);
    let extra = (0..320).flat_map(|j| [16 * j + 2, 16 * j + 4, 16 * j + 8]);
    let indices: Vec<_> = first.chain(extra).collect();
    let mut rows = vec![vec![0; NUM + 9]; indices.len()];
    base(&mut rows, &indices, values, 0);
    for (r, &i) in rows.iter_mut().zip(&indices) {
        scalar(r, NUM, profiles[0].step(i));
        scalar(r, NUM + 3 + 3 * ((i >> 1) & 1), profiles[13].step(i));
    }
    rank(rows)
}

fn bin(b: usize) -> Vec<usize> {
    (0..6424)
        .map(|i| (b << 13) + i)
        .chain((7900..8020).map(|i| ((b ^ 1) << 13) + i))
        .collect()
}

fn edge(profiles: &[Point], values: &[Vec<K>], b: usize) -> usize {
    // The slot and the pack bits above 13 are fixed in each set. Their
    // factors are nonzero and can be omitted, leaving two orientations.
    let indices = bin(b).into_iter().map(|p| p << 4).collect::<Vec<_>>();
    let mut rows = vec![vec![0; NUM + POINTS * 3]; indices.len()];
    base(&mut rows, &indices, values, 0);
    for (r, &i) in rows.iter_mut().zip(&indices) {
        for (j, profile) in profiles.iter().enumerate() {
            scalar(r, NUM + 3 * j, profile.at(i >> 4));
        }
    }
    rank(rows)
}
