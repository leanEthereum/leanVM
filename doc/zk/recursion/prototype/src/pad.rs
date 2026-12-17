//! Place ordinary rows and random advice in the fixed layout of placement.md.
//! The layout is computed before reading any coins. Padding is in the execution.

use crate::emit::Builder;
use crate::opening::Streams;
use isa::{BitsDest, CompiledProgram, DerefMode, KeccakFlags, Op, Program, RHint};
use std::collections::HashMap;
use std::fs::File;
use std::io::{self, BufReader, Read};
use std::ops::Range;
use verifier::E;

const M: usize = 1 << 18;
const B: usize = 2 * M;
const L: usize = 32 * M;
const N: usize = 8 * L;
const ACTIVE: usize = 4 * M;
const BLOCKS: usize = M / 256;
pub const ROWS: [usize; 6] = [M / 2, M, 2048, 2048, 8192, 4096];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Cell {
    Free,
    Used,
    Uniform(u8),
}

struct Placement {
    cells: Vec<Cell>,
    mul: Vec<Option<Op>>,
    zero: u32,
    one: u32,
}

fn block(i: usize, letter: usize) -> usize {
    1024 * (i % BLOCKS) + 256 * letter
}

// Same deterministic choice of eight positions as rank.py.
pub fn positions(i: usize) -> [bool; 16] {
    let mut keep = [false; 16];
    let mut seed = (i + 1) as u32;
    for _ in 0..8 {
        loop {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            let j = (seed >> 28) as usize;
            if !keep[j] {
                keep[j] = true;
                break;
            }
        }
    }
    keep
}

impl Placement {
    fn take(&mut self, start: usize, len: usize, kind: Cell) -> u32 {
        for cell in &mut self.cells[start..start + len] {
            assert_eq!(*cell, Cell::Free);
            *cell = kind;
        }
        start as u32
    }

    fn random(&mut self, start: usize) -> u32 {
        self.take(start, 1, Cell::Uniform(3))
    }

    fn free(&self, start: usize) -> usize {
        start
            + self.cells[start..start + 256]
                .iter()
                .position(|&x| x == Cell::Free)
                .unwrap()
    }

    fn row(&self, i: usize, residue: Option<usize>) -> usize {
        (256 * i..256 * (i + 1))
            .find(|&r| r % 16 != 15 && residue.is_none_or(|j| j == r % 16) && self.mul[r].is_none())
            .unwrap()
    }

    fn read(&mut self, row: usize, addr: usize, left: bool) {
        let p = self.random(addr);
        let z = self.zero;
        let (a, b) = if left { (p, z) } else { (z, p) };
        assert!(self.mul[row].replace(Op::Mul { a, b, c: z }).is_none());
    }

    fn reserve(&mut self) {
        // Inputs at addresses 0 and 1 and the pinned consecutive zero cells and one.
        self.take(0, 5, Cell::Used);
        for i in 0..BLOCKS {
            self.take(block(i, 2) + 128, 128, Cell::Uniform(3));
            if i < 16 {
                self.take(block(i, 3) + 128, 128, Cell::Uniform(3));
            }
        }
        // The selected factors for all three small product sizes.
        for i in (2..BLOCKS).step_by(2) {
            let p = block(i, 0);
            let q = block(i, 1);
            for c in 0..4 {
                let t = 84 * c;
                self.read(256 * i + t, p + t, true);
                for stride in [1, 4, 16] {
                    for delta in [1, 2] {
                        let u = t - c * stride + ((c + delta) % 4) * stride;
                        self.read(256 * i + u, self.free(q), true);
                        self.read(self.row(i - 1, None), p + u, true);
                    }
                }
            }
        }
        for i in 0..BLOCKS {
            let [p, q, r, s] = std::array::from_fn(|j| block(i, j));
            for (k, take) in positions(i).into_iter().enumerate() {
                let h = 256 * i + 16 * k + 15;
                if take {
                    self.read(h, self.free(p), true);
                } else {
                    assert!(
                        self.mul[h]
                            .replace(Op::Mul {
                                a: self.zero,
                                b: self.one,
                                c: self.zero
                            })
                            .is_none()
                    );
                }
            }
            for j in 0..15 {
                self.read(self.row(i, Some(j)), self.free(q), true);
                self.read(self.row(i, Some(j)), self.free(s), false);
            }
            for _ in 0..8 {
                for v in [p, q, block(i + 1, 0)] {
                    self.read(self.row(i, None), self.free(v), true);
                }
                for v in [r, s, block(i + 1, 2)] {
                    self.read(self.row(i, None), self.free(v), false);
                }
                if i + 1 == BLOCKS {
                    self.read(self.row(i, None), self.free(block(0, 1)), false);
                }
            }
        }
        for start in (0..ACTIVE).step_by(256) {
            for _ in 0..8 {
                self.random(self.free(start));
            }
        }
    }
}

// A separate pool of runs for each length. Use the shortest sufficient run.
// No allocated run crosses a memory block. Implicit offsets are checked below.
struct Runs(Vec<Vec<usize>>);

impl Runs {
    fn new(p: &Placement) -> Self {
        let mut bins = vec![Vec::new(); 257];
        for start in (0..ACTIVE).step_by(256) {
            let mut i = start;
            while i < start + 256 {
                if p.cells[i] != Cell::Free {
                    i += 1;
                    continue;
                }
                let base = i;
                while i < start + 256 && p.cells[i] == Cell::Free {
                    i += 1;
                }
                bins[i - base].push(base);
            }
        }
        Self(bins)
    }

    fn get(&mut self, n: usize) -> usize {
        assert!(n > 0);
        for len in n..self.0.len() {
            if let Some(at) = self.0[len].pop() {
                if len > n {
                    self.0[len - n].push(at + n);
                }
                return at;
            }
        }
        panic!("no room for a run of {n}");
    }

    fn cell(&mut self, p: &mut Placement, kind: Cell) -> u32 {
        p.take(self.get(1), 1, kind)
    }
}

pub(crate) struct Relocation(Vec<u32>);

impl Relocation {
    /// Relocate the private region while keeping the inputs, the two zeroes and one.
    pub(crate) fn shifted(g: &Builder, start: u32) -> Self {
        Self((0..g.next).map(|i| if i < 5 { i } else { i - 5 + start }).collect())
    }

    fn new(g: &Builder, p: &mut Placement, runs: &mut Runs) -> Self {
        let mut map = vec![u32::MAX; g.next as usize];
        for (i, p) in map[..5].iter_mut().enumerate() {
            *p = i as u32;
        }
        let mut list = g.runs.clone();
        list.sort_by_key(|&(_, len)| std::cmp::Reverse(len));
        for (base, len) in list {
            if base < 5 {
                assert!(base + len <= 5);
                continue;
            }
            let to = p.take(runs.get(len as usize), len as usize, Cell::Used);
            for j in 0..len {
                map[(base + j) as usize] = to + j;
            }
        }
        assert!(!map.contains(&u32::MAX));
        Self(map)
    }

    fn run(&self, base: u32, len: u32) -> u32 {
        let to = self.0[base as usize];
        for j in 1..len {
            assert_eq!(self.0[(base + j) as usize], to + j);
        }
        to
    }

    pub(crate) fn op(&self, op: Op) -> Op {
        let at = |x| self.run(x, 1);
        match op {
            Op::Xor { a, b, c } => Op::Xor {
                a: at(a),
                b: at(b),
                c: at(c),
            },
            Op::Mul { a, b, c } => Op::Mul {
                a: at(a),
                b: at(b),
                c: at(c),
            },
            Op::Jump { oc, od, of } => Op::Jump {
                oc: at(oc),
                od: at(od),
                of: at(of),
            },
            Op::Set { o, k } => Op::Set { o: at(o), k },
            Op::Keccak {
                m,
                tail,
                b8,
                cap,
                out,
                x,
                flags,
            } => {
                assert_eq!(
                    flags,
                    KeccakFlags {
                        state: true,
                        ..Default::default()
                    }
                );
                Op::Keccak {
                    m: m.map(at),
                    tail: self.run(tail, 4),
                    b8: at(b8),
                    cap: self.run(cap, 4),
                    out: self.run(out, 13),
                    x: x.map(|v| self.run(v, 2)),
                    flags,
                }
            }
            Op::Deref { .. } => unreachable!("no data-dependent addresses in the child checks"),
        }
    }

    pub(crate) fn hint(&self, h: RHint) -> RHint {
        let at = |x| self.run(x, 1);
        match h {
            RHint::BitDecompose {
                value,
                bits: BitsDest::Stack(d),
                nbits,
            } => RHint::BitDecompose {
                value: at(value),
                bits: BitsDest::Stack(self.run(d, nbits)),
                nbits,
            },
            RHint::WitnessStack { name, base, len } => RHint::WitnessStack {
                name,
                base: self.run(base, len),
                len,
            },
            RHint::Inverse { value, dst } => RHint::Inverse {
                value: at(value),
                dst: at(dst),
            },
            RHint::FieldLimbs { value, base, len } => RHint::FieldLimbs {
                value: at(value),
                base: self.run(base, len),
                len,
            },
            _ => unreachable!("unexpected hint in child checks"),
        }
    }
}

/// Shape and fill instructions for the advice unrelated to the child.
pub struct Layout {
    pub guest: Program,
    pub checks: Pattern,
    cells: Vec<Cell>,
    draws: Vec<Range<usize>>,
}

/// Locations of the independent addition inputs, jump groups and multiply arms.
pub struct Pattern {
    pub first_xor: usize,
    pub first_jump_group: usize,
    pub mul: [[Vec<usize>; 15]; 2],
}

const NOISE: &str = "independent words";

impl Layout {
    /// Instantiate the experimental coins from the host random device.
    pub fn randomize(&self, hints: &mut Streams) -> io::Result<()> {
        let mut source = BufReader::with_capacity(1 << 20, File::open("/dev/urandom")?);
        let mut stream = Vec::new();
        for range in &self.draws {
            let mut words = Vec::with_capacity(range.len());
            for j in range.clone() {
                let kind = self.cells.get(j).copied().unwrap_or(Cell::Uniform(3));
                let limbs = match kind {
                    Cell::Free => 3,
                    Cell::Uniform(n) => n as usize,
                    Cell::Used => unreachable!(),
                };
                let mut bytes = [0; 24];
                source.read_exact(&mut bytes[..8 * limbs])?;
                let [a, b, c] =
                    std::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()));
                words.push(E::new(a, b, c));
            }
            stream.push(words);
        }
        hints.push((NOISE.into(), stream));
        Ok(())
    }
}

pub fn place(mut g: Builder) -> Layout {
    let z = g.literals[&E::ZERO];
    let one = g.literals[&E::ONE];
    assert_eq!((z, one), (2, 4));
    let halt = g.literal(E::new(isa::g_pow((B - 1) as u32), 0, 0));
    let counts = g.counts();
    assert_eq!(counts[3], 0);
    for (used, limit) in counts.into_iter().zip(ROWS) {
        assert!(used <= limit);
    }
    let mut p = Placement {
        cells: vec![Cell::Free; ACTIVE],
        mul: vec![None; M],
        zero: z,
        one,
    };
    p.reserve();
    let mut runs = Runs::new(&p);
    let map = Relocation::new(&g, &mut p, &mut runs);
    let mut hints: HashMap<u32, Vec<RHint>> = HashMap::new();
    let mut prog = Vec::with_capacity(B);
    let mut row = 0;
    for (advice, op) in g.rows {
        if matches!(op, Op::Mul { .. }) {
            while let Some(pad) = p.mul[row] {
                prog.push(pad);
                row += 1;
            }
            row += 1;
        }
        if !advice.is_empty() {
            hints.insert(prog.len() as u32, advice.into_iter().map(|h| map.hint(h)).collect());
        }
        prog.push(map.op(op));
    }
    let mut copies = 0;
    for i in row..M {
        let slot = p.mul[i];
        prog.push(slot.unwrap_or_else(|| {
            if copies < 64 {
                copies += 1;
                let a = runs.cell(&mut p, Cell::Uniform(3));
                let c = runs.cell(&mut p, Cell::Used);
                Op::Mul { a, b: one, c }
            } else {
                Op::Mul { a: z, b: z, c: z }
            }
        }));
    }
    assert_eq!(copies, 64);
    assert!(counts[0] + 64 <= ROWS[0]);
    for j in counts[0]..ROWS[0] {
        if j < counts[0] + 64 {
            let a = runs.cell(&mut p, Cell::Uniform(3));
            let b = runs.cell(&mut p, Cell::Uniform(3));
            let c = runs.cell(&mut p, Cell::Used);
            prog.push(Op::Xor { a, b, c });
        } else {
            prog.push(Op::Xor { a: z, b: z, c: z });
        }
    }
    for _ in counts[2]..ROWS[2] {
        prog.push(Op::Set { o: z, k: E::ZERO });
    }
    for j in 0..ROWS[3] {
        let o3 = (block(j / 128, 3) + 128 + j % 128) as u32;
        prog.push(Op::Deref {
            o1: one,
            o2: one,
            o3,
            mode: DerefMode::Fp,
        });
    }
    assert!(counts[4].next_multiple_of(16) + 96 < ROWS[4]);
    for _ in counts[4]..ROWS[4] - 1 {
        let od = runs.cell(&mut p, Cell::Uniform(1));
        let of = runs.cell(&mut p, Cell::Uniform(1));
        prog.push(Op::Jump { oc: z, od, of });
    }
    for _ in counts[5]..ROWS[5] {
        let base = runs.get(13);
        p.take(base, 8, Cell::Uniform(2));
        p.take(base + 8, 1, Cell::Uniform(1));
        p.take(base + 9, 4, Cell::Uniform(2));
        let first = base as u32;
        let out = p.take(runs.get(13), 13, Cell::Used);
        prog.push(Op::Keccak {
            m: [first, first + 1, first + 2, first + 3],
            tail: first + 4,
            b8: first + 8,
            cap: first + 9,
            out,
            x: [z; 2],
            flags: KeccakFlags {
                state: true,
                ..Default::default()
            },
        });
    }
    prog.push(Op::Jump {
        oc: one,
        od: map.run(halt, 1),
        of: one,
    });
    assert_eq!(prog.len(), ROWS.iter().sum());
    assert!(prog.len() < B);
    prog.resize(B, Op::Set { o: z, k: E::ZERO });

    let mut draws = Vec::new();
    let mut i = 0;
    while i < ACTIVE {
        if p.cells[i] == Cell::Used {
            i += 1;
            continue;
        }
        let start = i;
        while i < ACTIVE && p.cells[i] != Cell::Used {
            i += 1;
        }
        draws.push(start..i);
    }
    for base in (L..N).step_by(1 << 18) {
        draws.push(base..base + (1 << 18));
    }
    let init = hints.entry(0).or_default();
    for run in &draws {
        init.push(RHint::WitnessStack {
            name: NOISE.into(),
            base: run.start as u32,
            len: run.len() as u32,
        });
    }
    println!(
        "padding {} random word slots in {} intervals",
        draws.iter().map(Range::len).sum::<usize>(),
        draws.len()
    );
    let guest = CompiledProgram {
        prog,
        hints,
        main_frame: ACTIVE as u32,
        fn_ranges: vec![],
        src_lines: vec![],
    }
    .into();
    let mul = std::array::from_fn(|arm| {
        std::array::from_fn(|r| {
            (0..240)
                .map(|i| {
                    let start = block(i, if arm == 0 { 1 } else { 3 });
                    let rows = (256 * i + r..256 * (i + 1)).step_by(16);
                    rows.filter_map(|j| {
                        let Op::Mul { a, b, .. } = p.mul[j]? else {
                            unreachable!()
                        };
                        let v = (if arm == 0 { a } else { b }) as usize;
                        (v >= start && v < start + 256).then_some(j / 16)
                    })
                    .next()
                    .unwrap()
                })
                .collect()
        })
    });
    let checks = Pattern {
        first_xor: counts[0],
        first_jump_group: counts[4].div_ceil(16),
        mul,
    };
    Layout {
        guest,
        checks,
        cells: p.cells,
        draws,
    }
}
