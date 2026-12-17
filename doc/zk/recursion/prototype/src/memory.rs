//! The first three memory sectors of the large schedule and their multiplication graph.

use crate::pad::positions;
use crate::plan::M;
use isa::Op;
use std::collections::BTreeSet;

pub const L: usize = 4 * M;
pub const PRIVATE: usize = M / 4 + 1024;
pub const ALIGNED: usize = M / 4 + M / 8;
pub const GROUPS: usize = M / 1024;
pub const ZERO: u32 = 2;
pub const ONE: u32 = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Free,
    Computed,
    Supplied,
    Uniform(u8),
}

pub struct Memory {
    pub slots: Vec<Kind>,
    pub mul: Vec<Option<Op>>,
    pub triples: [[Vec<usize>; 15]; 2],
    free: [Vec<(usize, usize)>; 14],
    group: Vec<usize>,
}

/// Include the required paths from wide.py before adding arbitrary other groups.
fn groups() -> Vec<usize> {
    let mut group = vec![usize::MAX; GROUPS];
    for v in 0..3 {
        let start = if v == 0 { 0 } else { 1 << 20 };
        let mut paths = BTreeSet::new();
        for c in 0..4 {
            let x = start.max(c * M);
            for j in (10..22).step_by(2) {
                let base = x / (4 << j) * (4 << j);
                for i in 0..4 {
                    let b = base + (i << j);
                    if b >= start {
                        paths.insert(b);
                    }
                }
            }
        }
        assert!(paths.len() <= 76);
        let mut sites = paths.iter().copied().chain(
            (start..L)
                .step_by(1024)
                .filter(|i| !paths.contains(i) && !(M / 4..M / 2).contains(i)),
        );
        for i in (v..GROUPS).step_by(3) {
            group[i] = v * L + sites.next().unwrap();
        }
    }
    assert_eq!(group[0], 0);
    assert_eq!(group.iter().collect::<BTreeSet<_>>().len(), GROUPS);
    group
}

impl Memory {
    pub fn new(private_len: usize) -> Self {
        let mut m = Self {
            slots: vec![Kind::Free; 3 * L],
            mul: vec![None; M / 4],
            triples: Default::default(),
            free: Default::default(),
            group: groups(),
        };
        m.mark(0, 5, Kind::Computed);
        m.mark(PRIVATE, private_len, Kind::Computed);
        assert!(PRIVATE + private_len < ALIGNED);
        for v in [1, 2] {
            m.mark(v * L, 1 << 20, Kind::Uniform(3));
        }
        // Three blocks for addition and pairs of blocks for the extra local reads.
        for k in 0..33 {
            let draw = if k < 3 { k != 2 } else { k % 2 == 1 };
            m.mark(
                ALIGNED + 256 * k,
                256,
                if draw { Kind::Uniform(3) } else { Kind::Computed },
            );
        }
        m.multiplication();
        let mut j = 0;
        while j < m.slots.len() {
            if m.slots[j] != Kind::Free {
                j += 1;
                continue;
            }
            let i = j;
            while j < m.slots.len() && m.slots[j] == Kind::Free {
                j += 1;
            }
            m.free[(j - i).min(13)].push((i, j));
        }
        m
    }

    fn mark(&mut self, i: usize, n: usize, kind: Kind) {
        let span = &mut self.slots[i..i + n];
        assert!(span.iter().all(|&x| x == Kind::Free), "overlap at {i}, length {n}");
        span.fill(kind);
    }

    /// A shortest fitting interval, pooling all lengths at least thirteen.
    pub fn run(&mut self, n: usize, kind: Kind) -> u32 {
        assert!((1..=13).contains(&n));
        let (i, j) = self.free[n..].iter_mut().find_map(Vec::pop).expect("available memory");
        self.mark(i, n, kind);
        if i + n < j {
            self.free[(j - i - n).min(13)].push((i + n, j));
        }
        i as u32
    }

    fn block(&self, i: usize, letter: usize) -> usize {
        self.group[i % GROUPS] + 256 * letter
    }

    fn hole(&self, b: usize) -> usize {
        (b..b + 256).find(|&a| self.slots[a] == Kind::Free).unwrap()
    }

    fn row(&self, i: usize, residue: Option<usize>) -> usize {
        (256 * i..256 * (i + 1))
            .find(|&j| j % 16 != 15 && residue.is_none_or(|r| j % 16 == r) && self.mul[j].is_none())
            .unwrap()
    }

    fn read(&mut self, row: usize, addr: usize, left: bool) {
        self.mark(addr, 1, Kind::Uniform(3));
        let (a, b) = if left { (addr as u32, ZERO) } else { (ZERO, addr as u32) };
        assert!(self.mul[row].replace(Op::Mul { a, b, c: ZERO }).is_none());
    }

    fn multiplication(&mut self) {
        self.mark(self.block(0, 2) + 128, 128, Kind::Uniform(3));
        for i in (2..GROUPS).step_by(2) {
            let p = self.block(i, 0);
            let q = self.block(i, 1);
            for c in 0..4 {
                let t = 84 * c;
                self.read(i * 256 + t, p + t, true);
                for stride in [1, 4, 16] {
                    for delta in [1, 2] {
                        let u = t - c * stride + ((c + delta) % 4) * stride;
                        self.read(i * 256 + u, self.hole(q), true);
                        self.read(self.row(i - 1, None), p + u, true);
                    }
                }
            }
        }
        for i in 0..GROUPS {
            let [p, q, r, s] = std::array::from_fn(|k| self.block(i, k));
            let reserve = i < 640 && i % 64 < 16;
            for (k, fresh) in positions(i).into_iter().enumerate() {
                let h = 256 * i + 16 * k + 15;
                if fresh || reserve {
                    self.read(h, self.hole(p), true);
                } else {
                    assert!(
                        self.mul[h]
                            .replace(Op::Mul {
                                a: ZERO,
                                b: ONE,
                                c: ZERO
                            })
                            .is_none()
                    );
                }
            }
            for j in 0..15 {
                for (arm, block) in [q, s].into_iter().enumerate() {
                    let row = self.row(i, Some(j));
                    self.read(row, self.hole(block), arm == 0);
                    if i < 240 {
                        self.triples[arm][j].push(row / 16);
                    }
                }
            }
            // The residue-15 reads already connect P_i and the other residues
            // already connect Q_i and S_i. Add just the missing graph edges.
            for _ in 0..8 {
                self.read(self.row(i, None), self.hole(self.block(i + 1, 0)), true);
                self.read(self.row(i, None), self.hole(r), false);
                self.read(self.row(i, None), self.hole(self.block(i + 1, 2)), false);
                if i + 1 == GROUPS {
                    self.read(self.row(i, None), self.hole(self.block(0, 1)), false);
                }
            }
        }
        for i in 0..GROUPS {
            for k in 0..4 {
                for _ in 0..8 {
                    self.mark(self.hole(self.block(i, k)), 1, Kind::Uniform(3));
                }
            }
        }
    }
}
