//! A concrete allocation of call slots and count swaps for early.md and probes.md.
//! The example fills every growth budget with single-label steps after the two
//! common lists. It exercises the layout without identifying a spanning list.

pub mod joint;

pub const M: usize = 1 << 22;
const B: usize = 1 << 16;
const QUARTER: usize = M / 4;
const PRIVATE: usize = 7 * 256;
const SHARED: usize = 9 * 4096 + PRIVATE;
const FIRST: [usize; 8] = [0, 4, 9, 12, 17, 20, 24, 28];
const SECOND: [usize; 7] = [1, 5, 7, 11, 21, 23, 29];
const PROTECTED: [usize; 9] = [2, 3, 5, 7, 8, 10, 11, 13, 14];
const PROBES: [usize; 5] = [4, 6, 9, 12, 15];
const COMMON: usize = 61;
const PENCILS: usize = 12 * 8;
pub const SINGLES: [usize; 9] = [0, 42, 8, 16, 24, 32, 48, 56, 128];
const BASIS: usize = 50;

pub const LAYERS: u16 = (1 << 13) - 2;
pub const BUS: u16 = 1 << 13;
pub const OPENING: u16 = 1 << 14;
const ALL: u16 = (1 << 15) - 1;

pub struct Coefficients {
    pub labels: u16,
    pub positions: Vec<usize>,
}

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Site {
    Empty,
    Fresh,
    Private,
    Switch(usize),
}

/// Common pairs use all input words. Other pairs differ at just one memory cell.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Pair {
    Common,
    Cell(usize),
}

pub struct Plan {
    pub site: Vec<Site>,
    pub full: Vec<bool>,
    pub swaps: Vec<u32>,
    pub pairs: Vec<Pair>,
    pub tests: Vec<Coefficients>,
}

fn mask(cols: &[usize]) -> u32 {
    cols.iter().fold(0, |bits, &i| bits | 1 << i)
}

impl Plan {
    fn put(&mut self, i: usize, s: Site) {
        assert_eq!(self.site[i], Site::Empty, "two assignments at {i}");
        self.site[i] = s;
    }

    fn order(&mut self, pos: usize, cols: u32) {
        assert_eq!(pos % 2, 0);
        assert_eq!(self.swaps[pos / 2] & cols, 0);
        assert_eq!(cols & (15 << 13), 0);
        self.swaps[pos / 2] |= cols;
    }

    fn counts(&mut self) {
        let first = mask(&FIRST);
        let second = mask(&SECOND);
        let others = ((1 << 30) - 1) & !(first | second | (15 << 13));
        assert_eq!(others.count_ones(), 11);
        let mut mark = |b: usize, j: usize, n: usize, order: bool| {
            assert!(j + n <= B && j.is_multiple_of(2) && n.is_multiple_of(2));
            let i = QUARTER + b * B + j;
            self.full[i / 16..(i + n).div_ceil(16)].fill(true);
            if order {
                for p in (i..i + n).step_by(2) {
                    self.order(p, first);
                }
            }
        };
        for j in 0..4096 {
            mark(1, 16 * j, 2, true);
            if j < 320 {
                for k in [2, 4, 8] {
                    mark(1, 16 * j + k, 2, true);
                }
            }
        }
        for (b, s, n, m) in [
            (0, 4, 1, 800),
            (2, 16, 2, 400),
            (3, 64, 8, 100),
            (4, 256, 32, 25),
            (5, 1024, 56, 14),
        ] {
            for h in 0..4 * m {
                mark(b, h * s, 2 * n, true);
                if s == 4 {
                    mark(b, h * s + 2, 2, false);
                } else {
                    mark(b, h * s + s / 4, 6, false);
                }
            }
            mark(b, B - 2048, 1536, true);
        }
        for (b, s) in [(6, 4096), (7, 16384), (8, 16384), (12, 16384)] {
            for h in 0..if b == 6 { 12 } else { 4 } {
                mark(b, h * s, 1024, true);
                mark(b, h * s + s / 4, 1024, true);
            }
        }
        mark(6, 12 * 4096, 1536, true);
        assert_eq!(self.full[B..2 * B].iter().filter(|&&x| x).count() * 16, 190272);
        for j in 0..4992 {
            let bits = if j < 1344 { second | others } else { 1 << 8 };
            self.order(QUARTER + 2 * j, bits);
        }
        for b in [1, 2, 3, 4, 8, 12] {
            let mut n = 0;
            for j in (0..B).step_by(2) {
                let i = QUARTER + b * B + j;
                if self.swaps[i / 2] & first != 0 {
                    self.order(i, second);
                    n += 1;
                    if n == 1344 {
                        break;
                    }
                }
            }
            assert_eq!(n, 1344);
        }
        for q in [0, 2, 3] {
            for p in SHARED..SHARED + 144 {
                self.full[q * B + p] = true;
                for i in (0..16).step_by(2) {
                    self.order(q * QUARTER + 16 * p + i, first | second);
                }
            }
        }
        for b in [1, 5, 13] {
            for j in 0..576 {
                for i in [2, 10] {
                    self.order(b * B + 16 * j + i, 1 << 17);
                }
            }
        }
        assert_eq!(self.swaps.iter().map(|x| x.count_ones()).sum::<u32>(), 540992);
    }

    fn fixed(&mut self) {
        self.counts();
        for p in 0..B {
            for i in 0..16 {
                if PROTECTED.contains(&i) || self.full[p] {
                    self.put(16 * p + i, Site::Fresh);
                }
                self.put(QUARTER + 16 * p + i, Site::Fresh);
                for q in [2, 3] {
                    if self.full[q * B + p] {
                        self.put(q * QUARTER + 16 * p + i, Site::Fresh);
                    }
                }
            }
        }
        for p in PRIVATE..PRIVATE + 256 {
            self.full[2 * B + p] = true;
            for i in 0..16 {
                self.put(2 * QUARTER + 16 * p + i, Site::Private);
            }
        }
        for (j, &bits) in self.swaps.iter().enumerate() {
            if bits == 0 {
                continue;
            }
            let index = 2 * j;
            assert!(self.site[index..index + 2].iter().all(|&x| x == Site::Fresh));
            if bits >> 18 != 0 {
                let p = index / 16;
                let pattern = std::array::from_fn(|k| self.full[k * B + p % B]);
                assert_eq!(
                    pattern,
                    if p / B == 1 {
                        [false, true, false, false]
                    } else {
                        [true, false, true, true]
                    }
                );
            }
        }

        for p in 0..2 * B {
            let main = p % 2 == 0 && (p >> 9) & 7 != 3;
            let odds = p % 2 == 1 && (16384..16384 + 1024).contains(&p);
            let other = (B + 16384..B + 16384 + 6424).contains(&p) || (B + 24576 + 7900..B + 24576 + 8020).contains(&p);
            for i in 0..2 {
                if main || odds {
                    self.put(2 * QUARTER + 16 * p + i, Site::Switch(0));
                }
                if other {
                    self.put(2 * QUARTER + 16 * p + 2 + i, Site::Switch(0));
                }
            }
        }
        let mut j = 0;
        for slot in 2..16 {
            for b in [1, 2, 3, 5] {
                if j == BASIS || (b == 5 && PROBES.contains(&slot)) {
                    continue;
                }
                let base = 2 * QUARTER + slot;
                for k in 0..6424 {
                    self.put(base + 16 * (b * 8192 + k), Site::Switch(j));
                }
                for k in 7900..8020 {
                    self.put(base + 16 * ((b ^ 1) * 8192 + k), Site::Switch(j));
                }
                j += 1;
            }
        }
        assert_eq!(j, BASIS);
    }
}

/// Free slots on the two values of pack bit one.
#[derive(Default)]
struct Pool([Vec<usize>; 2]);

impl Pool {
    fn merge(&mut self, other: Self) {
        for (a, b) in self.0.iter_mut().zip(other.0) {
            a.extend(b);
        }
    }

    fn take(&mut self, board: &mut Plan, edge: usize, mask: u16) {
        let labels = mask.count_ones() as usize;
        let mut positions = Vec::with_capacity(192 * labels + 16);
        assert!(edge < board.pairs.len() && (1..=15).contains(&labels));
        let a = 192 * labels - 104;
        let b = 120;
        let index = usize::from(self.0[0].len() < self.0[1].len());
        for (side, count) in [(index, a.max(b)), (1 - index, a.min(b))] {
            let slots = &mut self.0[side];
            for p in slots.drain(slots.len().checked_sub(count).expect("free slots")..) {
                board.put(p, Site::Switch(edge));
                positions.push(p);
            }
        }
        board.tests.push(Coefficients {
            labels: mask,
            positions,
        });
    }
}

impl Plan {
    pub fn example(rows: usize) -> Self {
        assert!(matches!(rows, 492 | 527 | 593));
        let dim = 12 * rows + 70 + 8 + 78;
        let n = if rows == 593 { 9 } else { 2 };
        let mut pairs: Vec<_> = SINGLES[..n].iter().map(|&byte| Pair::Cell(byte / 16)).collect();
        // Use the larger input runs for ordinary edges to test room in memory.
        pairs.resize(BASIS, Pair::Cell(4));
        let common = pairs.len();
        pairs.resize(common + 2 * COMMON, Pair::Common);
        let pencil = pairs.len();
        pairs.resize(pencil + PENCILS, Pair::Cell(9));
        let growth = pairs.len();
        pairs.resize(growth + dim - 12 * 2 * COMMON, Pair::Cell(7));
        let mut board = Self {
            site: vec![Site::Empty; M],
            full: vec![false; M / 16],
            swaps: vec![0; M / 2],
            pairs,
            tests: Vec::new(),
        };
        board.fixed();
        let mut free: [[Pool; 16]; 4] = std::array::from_fn(|_| std::array::from_fn(|_| Pool::default()));
        for (i, &site) in board.site.iter().enumerate() {
            if site == Site::Empty {
                free[i / QUARTER][i % 16].0[(i >> 5) & 1].push(i);
            }
        }
        for q in &free {
            for pool in q {
                assert_eq!(pool.0[0].len(), pool.0[1].len());
            }
        }

        for (edge, slot) in (common..common + COMMON).zip(PROBES.into_iter().cycle()) {
            free[0][slot].take(&mut board, edge, LAYERS);
            free[2][slot].take(&mut board, edge, ALL);
        }
        for edge in 0..2 {
            free[0][0].take(&mut board, edge, BUS | OPENING);
        }
        free[2][0].take(&mut board, 1, ALL);
        free[3][0].take(&mut board, 1, ALL);
        for (s, pool) in free[3].iter_mut().enumerate().skip(1) {
            pool.take(&mut board, 1, 1 | BUS);
            if s >= 2 {
                pool.take(&mut board, 0, ALL);
            }
        }
        let [left, _, right, tail] = free;
        let mut pool = Pool::default();
        for p in left {
            pool.merge(p);
        }
        for edge in pencil..growth {
            pool.take(&mut board, edge, LAYERS);
        }
        let mut residue: [Pool; 4] = std::array::from_fn(|_| Pool::default());
        for (i, p) in tail.into_iter().enumerate() {
            residue[i % 4].merge(p);
        }
        // The example puts all eight bus increases on the next separate steps.
        for edge in growth..growth + 8 {
            for p in &mut residue {
                p.take(&mut board, edge, BUS);
            }
        }
        let mut pool = Pool::default();
        for p in residue {
            pool.merge(p);
        }
        for edge in common + COMMON..pencil {
            pool.take(&mut board, edge, LAYERS);
        }
        for p in right {
            pool.merge(p);
        }
        for edge in growth + 8..board.pairs.len() {
            let i = edge - growth - 8;
            let label = if i < 70 {
                1
            } else if i < 70 + 78 {
                OPENING
            } else {
                2 << ((i - 70 - 78) % 12)
            };
            pool.take(&mut board, edge, label);
        }

        let mut hits = vec![0usize; board.pairs.len()];
        for (i, &site) in board.site.iter().enumerate() {
            if let Site::Switch(j) = site {
                assert!(!board.full[i / 16]);
                hits[j] += 1;
            }
        }
        assert_eq!(hits[0], 128800 + 6544 + 14 * 2896 + 400);
        assert_eq!(hits[1], 6544 + 2 * 2896 + 15 * 400 + 400);
        assert!(hits[2..common].iter().all(|&x| x == 6544));
        assert!(hits[common..common + COMMON].iter().all(|&x| x == 2320 + 2896));
        assert!(hits[common + COMMON..growth].iter().all(|&x| x == 2320));
        assert!(hits[growth..growth + 8].iter().all(|&x| x == 4 * 208));
        assert!(hits[growth + 8..].iter().all(|&x| x == 208));
        let spare = |slice: &[Site]| slice.iter().filter(|&&x| x == Site::Empty).count();
        let a = spare(&board.site[..M / 2]);
        let b = spare(&board.site[M / 2..]);
        println!("unassigned calls left {a} right {b}, public pairs {}", hits.len());
        assert_eq!((a, b), (92704, 300976 - (rows - 492) * 12 * 208));
        board
    }
}
