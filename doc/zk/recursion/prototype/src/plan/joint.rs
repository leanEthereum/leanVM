//! One call schedule for the fast and low query ranges.
//! Both use identical private computations and the same public lists.

use super::*;
use crate::list::{self, Edge};

pub const EDGES: usize = list::PROJECTED.len() + list::TOTAL;
const FIRST_EDGE: usize = list::PROJECTED.len();
const EXTRA: usize = 57;
const LAST_IN_R0: usize = FIRST_EDGE + 2 * COMMON + EXTRA;
const MATCHED: [(usize, usize); 7] = [(0, 10), (1, 11), (4, 8), (6, 8), (9, 8), (12, 8), (15, 8)];

pub fn edges() -> Vec<Edge> {
    let basis = list::basis();
    list::PROJECTED
        .into_iter()
        .map(|i| basis[i])
        .chain(list::common())
        .collect()
}

/// Pack numbers within the second quarter. Low coordinates on even packs
/// suffice for the paths. The odd packs separate the two old weights.
pub fn main_grid() -> Vec<usize> {
    let mut high = [false; 256];
    for (i, v) in high[..128].iter_mut().enumerate() {
        *v = i % 8 != 7;
    }
    high[128] = true;
    for k in 0..7 {
        high[128 + (1 << k)] = true;
    }
    let mut n = high.iter().filter(|&&b| b).count();
    for (i, v) in high.iter_mut().enumerate() {
        if n < 192 && !*v && !(151..=153).contains(&i) && i != 7 {
            *v = true;
            n += 1;
        }
    }
    assert_eq!(n, 192);
    (0..B / 2)
        .map(|i| 2 * ((i * 31337 + 4159) % (B / 2)))
        .filter(|&p| high[p / 256])
        .chain((0..512).map(|i| 16384 + 2 * i + 1))
        .collect()
}

pub fn bin(b: usize) -> Vec<usize> {
    (0..6424)
        .map(|j| b * 8192 + j)
        .chain((7900..8020).map(|j| (b ^ 1) * 8192 + j))
        .collect()
}

fn masks(residue: usize, upper: bool) -> Vec<usize> {
    (residue..16)
        .step_by(4)
        .flat_map(|s| {
            (0..B)
                .step_by(2)
                .filter(move |&p| (p >= B / 2) == upper && !(SHARED..SHARED + 600).contains(&p))
                .map(move |p| 16 * p + s)
        })
        .collect()
}

impl Plan {
    pub fn for_rows(n: usize) -> Self {
        if n == 376 { Self::joint() } else { Self::example(n) }
    }

    fn joint_counts(&mut self) {
        self.counts();
        self.full.rotate_left(2 * B);
        self.swaps.rotate_left(QUARTER);
        let extra = mask(&[0, 4, 12, 20, 24, 28]);
        for p in SHARED..SHARED + 600 {
            for q in 0..3 {
                self.full[q * B + p] = true;
            }
            assert!(!self.full[3 * B + p]);
            for i in (0..16).step_by(2) {
                self.swaps[8 * p + i / 2] |= extra;
                self.swaps[8 * (p + B) + i / 2] |= extra;
            }
        }
        for p in PRIVATE..PRIVATE + 256 {
            assert!((0..4).all(|q| !self.full[q * B + p]));
            self.full[B + p] = true;
        }
        for i in 0..M {
            let (q, p) = (i / QUARTER, (i / 16) % B);
            if q == 1 && (PRIVATE..PRIVATE + 256).contains(&p) {
                self.put(i, Site::Private);
            } else if q == 3 || (q == 2 && PROTECTED.contains(&(i % 16))) || self.full[i / 16] {
                self.put(i, Site::Fresh);
            }
        }
        assert_eq!(self.swaps.iter().map(|x| x.count_ones()).sum::<u32>(), 584768);
        for (j, &bits) in self.swaps.iter().enumerate() {
            if bits == 0 {
                continue;
            }
            let i = 2 * j;
            assert_eq!(&self.site[i..i + 2], &[Site::Fresh; 2]);
            if bits >> 18 != 0 {
                let flags = std::array::from_fn(|q| self.full[q * B + i / 16 % B]);
                assert_eq!(
                    flags,
                    if i / QUARTER == 3 {
                        [false, false, false, true]
                    } else {
                        [true, true, true, false]
                    }
                );
            }
        }
    }

    fn first_quarter(&mut self) {
        let mut current = FIRST_EDGE + COMMON;
        for (upper, d, n) in [(false, 3648, 7), (true, 2048, 8)] {
            let (large, small) = (d + 2776, d / 2 + 120);
            for residue in 0..4 {
                let pool = masks(residue, upper);
                for j in 0..n {
                    let s = &pool[(large + small) * j..][..large + small];
                    let special = upper && residue == 0 && j == 0;
                    if special {
                        assert!(s.iter().all(|i| i % 16 == 0));
                    }
                    let mut sets = [Vec::new(), Vec::new()];
                    sets[0].extend_from_slice(&s[..large]);
                    sets[0].extend(s[..small].iter().map(|i| i + 16));
                    sets[1].extend(s[small..].iter().map(|i| i + 16));
                    sets[1].extend_from_slice(&s[large..]);
                    for (k, positions) in sets.into_iter().enumerate() {
                        let edge = if special {
                            k
                        } else {
                            current += 1;
                            current - 1
                        };
                        assert_eq!(positions.len(), large + small);
                        for &i in &positions {
                            self.put(i, Site::Switch(edge));
                        }
                        self.tests.push(Coefficients { labels: ALL, positions });
                    }
                }
            }
        }
        assert_eq!(current, LAST_IN_R0);
    }

    fn second_quarter(&mut self) {
        for i in 0..4 {
            for p in main_grid() {
                self.put(QUARTER + 16 * p + i, Site::Switch(0));
            }
            for p in bin(2) {
                self.put(QUARTER + 16 * p + 4 + i, Site::Switch(0));
            }
        }
        for i in 0..FIRST_EDGE {
            for p in bin(1 + i % 2) {
                self.put(QUARTER + 16 * p + 8 + i / 2, Site::Switch(i));
            }
        }
    }

    fn joint() -> Self {
        let pairs = edges()
            .iter()
            .map(|e| e.cell.map_or(Pair::Common, Pair::Cell))
            .collect();
        let mut board = Self {
            site: vec![Site::Empty; M],
            full: vec![false; M / 16],
            swaps: vec![0; M / 2],
            pairs,
            tests: Vec::new(),
        };
        board.joint_counts();
        board.first_quarter();
        board.second_quarter();
        let mut left: [Pool; 16] = std::array::from_fn(|_| Pool::default());
        let mut right: [Pool; 16] = std::array::from_fn(|_| Pool::default());
        let mut halves: [Pool; 2] = std::array::from_fn(|_| Pool::default());
        for (i, site) in board.site.iter().enumerate() {
            if *site != Site::Empty {
                continue;
            }
            let (q, s) = (i / QUARTER, i % 16);
            let pool = match (q, s) {
                (2, _) => &mut left[s],
                (1, 0) => &mut halves[(i >> 19) & 1],
                (1, _) => &mut right[s],
                _ => continue,
            };
            pool.0[(i >> 5) & 1].push(i);
        }
        for p in left.iter().chain(&right).chain(&halves) {
            assert_eq!(p.0[0].len(), p.0[1].len());
        }
        for mut p in halves {
            p.take(&mut board, 1, ALL);
            right[0].merge(p);
        }
        for (s, p) in right.iter_mut().enumerate().skip(1) {
            p.take(&mut board, 1, 1 | BUS);
            if s >= 4 {
                p.take(&mut board, 0, ALL);
            }
        }
        for j in 0..2 {
            left[0].take(&mut board, j, BUS | OPENING);
        }
        let mut slots = Vec::new();
        for (s, n) in MATCHED {
            for _ in 0..n {
                let id = FIRST_EDGE + slots.len();
                left[s].take(&mut board, id, LAYERS);
                right[s].take(&mut board, id, ALL);
                slots.push(s);
            }
        }
        assert_eq!(slots.len(), COMMON);
        let mut residues: [Pool; 4] = std::array::from_fn(|_| Pool::default());
        for (s, pool) in right.into_iter().enumerate() {
            residues[s % 4].merge(pool);
        }
        for (j, &slot) in slots.iter().take(8).enumerate() {
            for (r, p) in residues.iter_mut().enumerate() {
                if r != slot % 4 {
                    p.take(&mut board, FIRST_EDGE + j, BUS);
                }
            }
        }
        let mut pool = Pool::default();
        for p in residues {
            pool.merge(p);
        }
        for j in LAST_IN_R0..EDGES {
            pool.take(&mut board, j, LAYERS);
        }
        let spare: [usize; 4] = std::array::from_fn(|q| {
            board.site[q * QUARTER..][..QUARTER]
                .iter()
                .filter(|&&s| s == Site::Empty)
                .count()
        });
        assert_eq!(spare[0], 188416);
        assert_eq!(spare[1], 118416);
        assert_eq!(spare[3], 0);
        assert_eq!(board.pairs.len(), EDGES);
        assert_eq!(board.tests.len(), 120 + 2 + 15 + 12 + 2 + 2 * 61 + 24 + 197);
        println!(
            "single schedule, spare calls {spare:?}, {} public sets",
            board.tests.len()
        );
        board
    }
}
