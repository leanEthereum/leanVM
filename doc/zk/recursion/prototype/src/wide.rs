//! Lower the large layout to ordinary instructions. The single layout takes
//! its public pairs from the list shared with the certificate driver.

use crate::emit::Builder;
use crate::memory::{ALIGNED, Kind, L, Memory, ONE, PRIVATE, ZERO};
use crate::opening::Streams;
use crate::pad::Relocation;
use crate::plan::{M, Pair, Plan, Site};
use isa::{CompiledProgram, DerefMode, KeccakFlags, KeccakOp, Op, Program, RHint};
use std::collections::{BTreeSet, HashMap};
use std::io::Read;
use std::ops::Range;
use verifier::E;

pub const ROWS: [usize; 6] = [M / 32, M / 4, 2048, M / 2, 8192, M];
const NOISE: &str = "large layout inputs";

type Input = [E; 13];

fn operand(input: [u32; 13], out: u32, state: bool) -> Op {
    for a in [4, 9] {
        for j in 1..4 {
            assert_eq!(input[a] + j as u32, input[a + j]);
        }
    }
    Op::Keccak {
        m: input[..4].try_into().unwrap(),
        tail: input[4],
        b8: input[8],
        cap: input[9],
        out,
        x: [ZERO; 2],
        flags: KeccakFlags {
            state,
            two: !state,
            ..Default::default()
        },
    }
}

fn target(op: Op, c: usize) -> u32 {
    let k = KeccakOp::of(&op);
    if c < 13 {
        let (a, b) = k.cell_parts(c);
        a + b
    } else {
        assert!(c >= 17 && c - 17 < k.flags.written());
        k.out() + (c - 17) as u32
    }
}

fn deref(o1: u32, o3: u32) -> Op {
    Op::Deref {
        o1,
        o2: 0,
        o3,
        mode: DerefMode::Cell,
    }
}

fn input(start: u32) -> [u32; 13] {
    std::array::from_fn(|i| start + i as u32)
}

/// Public positions for the two opposite choices of a pair of reads.
struct Order {
    pointers: [u32; 2],
    addresses: [u32; 2],
}

/// Fresh part of a pair of call inputs. The other cells are shared constants.
struct Choice {
    edge: usize,
    first: u32,
    offset: usize,
    width: usize,
}

#[derive(Default)]
struct Advice {
    choices: Vec<Choice>,
    orders: Vec<Order>,
    constants: Vec<(u32, E)>,
    pairs: Vec<[Input; 2]>,
}

fn example_pair(index: usize, p: Pair) -> [Input; 2] {
    let mut a = [E::ZERO; 13];
    let mut b = a;
    match p {
        Pair::Common => {
            for k in 0..13 {
                a[k] = E::new(index as u64 + 1, 0, 0);
                b[k] = E::new((index + k + 2) as u64, u64::from(k != 8), 0);
            }
        }
        Pair::Cell(c) => {
            if let Some(&byte) = crate::plan::SINGLES.get(index).filter(|&&byte| byte / 16 == c) {
                let bit = 1 << (8 * (byte % 8));
                b[c] = if byte % 16 < 8 {
                    E::new(bit, 0, 0)
                } else {
                    E::new(0, bit, 0)
                };
            } else {
                a[0] = E::new(index as u64, 0, 0);
                b = a;
                b[c] = E::new(1, 0, 0);
            }
        }
    }
    [a, b]
}

impl Advice {
    fn new(p: &Plan, mem: &mut Memory) -> (Self, Vec<[u32; 13]>) {
        let mut data = Self::default();
        let mut background = Vec::new();
        let certified = (p.pairs.len() == crate::plan::joint::EDGES).then(crate::plan::joint::edges);
        for (i, &kind) in p.pairs.iter().enumerate() {
            let pair = if let Some(ref fixed) = certified {
                fixed[i].ends.map(|x| {
                    std::array::from_fn(|j| {
                        let (lo, hi) = verifier::layout::keccak_cell_lanes(false)[j];
                        E::new(x[lo.unwrap()], hi.map_or(0, |i| x[i]), 0)
                    })
                })
            } else {
                example_pair(i, kind)
            };
            data.pairs.push(pair);
            let cells = input(mem.run(13, Kind::Supplied));
            data.constants.extend(cells.into_iter().zip(pair[0]));
            background.push(cells);
        }
        (data, background)
    }

    fn pointer(&mut self, mem: &mut Memory, to: u32) -> u32 {
        let cell = mem.run(1, Kind::Supplied);
        self.constants.push((cell, E::new(isa::g_pow(to), 0, 0)));
        cell
    }

    fn order(&mut self, mem: &mut Memory, addresses: [u32; 2]) -> [Op; 2] {
        assert_ne!(addresses[0], addresses[1]);
        let pointers = std::array::from_fn(|_| mem.run(1, Kind::Supplied));
        self.orders.push(Order { pointers, addresses });
        pointers.map(|o| deref(o, mem.run(1, Kind::Computed)))
    }

    fn pair_call(&mut self, m: &mut Memory, id: usize, kind: Pair, mut cells: [u32; 13]) -> Op {
        let (offset, width) = match kind {
            Pair::Common => (0, 13),
            Pair::Cell(4..=7) => (4, 4),
            Pair::Cell(9..=12) => (9, 4),
            Pair::Cell(j) => (j, 1),
        };
        let first = m.run(width, Kind::Supplied);
        for (k, cell) in cells.iter_mut().enumerate() {
            if (offset..offset + width).contains(&k) {
                *cell = first + (k - offset) as u32;
            } else {
                assert_eq!(self.pairs[id][0][k], self.pairs[id][1][k]);
            }
        }
        self.choices.push(Choice {
            edge: id,
            first,
            offset,
            width,
        });
        operand(cells, m.run(2, Kind::Computed), false)
    }
}

/// Fixed rows of the dereference table. Ordinary paired reads skip them.
struct Reads {
    reserved: Vec<Option<Op>>,
    next: usize,
    filler: Op,
}

impl Reads {
    fn new(m: &mut Memory, a: &mut Advice) -> Self {
        let mut reserved = vec![None; ROWS[3]];
        let mut blocks = BTreeSet::from([0usize]);
        for i in [0, 5, 40] {
            let start = M / 4 + i;
            let end = start ^ (M / 2 - 1);
            for j in 0..=20 {
                blocks.insert((start ^ ((1 << j) - 1)) / 256);
            }
            for j in 0..4 {
                blocks.insert((end ^ j) / 256);
            }
        }
        assert_eq!(blocks.len(), 15);
        for (k, b) in blocks.into_iter().enumerate() {
            let first = ALIGNED + 256 * (3 + 2 * k);
            for j in 0..256 {
                let pointer = a.pointer(m, (first + j) as u32);
                reserved[b * 256 + j] = Some(deref(pointer, (first + 256 + j) as u32));
            }
        }
        for i in (256..1280).step_by(2) {
            let targets = std::array::from_fn(|_| m.run(1, Kind::Supplied));
            for (j, op) in a.order(m, targets).into_iter().enumerate() {
                assert!(reserved[i + j].replace(op).is_none());
            }
        }
        let filler = deref(a.pointer(m, ZERO), ZERO);
        Self {
            reserved,
            next: 0,
            filler,
        }
    }

    fn push(&mut self, prog: &mut Vec<Op>, op: Op) {
        while let Some(pad) = self.reserved[self.next] {
            prog.push(pad);
            self.next += 1;
        }
        prog.push(op);
        self.next += 1;
    }

    fn finish(self, prog: &mut Vec<Op>) {
        prog.extend(self.reserved[self.next..].iter().map(|o| o.unwrap_or(self.filler)));
    }
}

struct Calls {
    layout: Plan,
    base: Vec<[u32; 13]>,
    constant: [Op; 2],
    reads: Reads,
}

impl Calls {
    fn new(layout: Plan, m: &mut Memory) -> (Self, Advice) {
        let (mut advice, base) = Advice::new(&layout, m);
        let reads = Reads::new(m, &mut advice);
        let cells = input(m.run(13, Kind::Supplied));
        let constant = [
            operand(cells, m.run(2, Kind::Computed), false),
            operand(cells, m.run(13, Kind::Computed), true),
        ];
        (
            Self {
                layout,
                base,
                constant,
                reads,
            },
            advice,
        )
    }

    fn dummy(&self, i: usize, m: &mut Memory, a: &mut Advice) -> Op {
        let full = self.layout.full[i / 16];
        match self.layout.site[i] {
            Site::Empty | Site::Private => self.constant[usize::from(full)],
            Site::Switch(k) => a.pair_call(m, k, self.layout.pairs[k], self.base[k]),
            Site::Fresh => {
                let mut x = [0; 13];
                for j in [0, 1, 2, 3, 4, 8, 9] {
                    let n = if j == 4 || j == 9 { 4 } else { 1 };
                    let first = m.run(n, Kind::Uniform(if j == 8 { 1 } else { 2 }));
                    for k in 0..n {
                        x[j + k] = first + k as u32;
                    }
                }
                operand(x, m.run(if full { 13 } else { 2 }, Kind::Computed), full)
            }
        }
    }

    fn interval(&mut self, mut r: Range<usize>, m: &mut Memory, a: &mut Advice, prog: &mut Vec<Op>) {
        let mut after = Vec::new();
        if r.start % 2 == 1 {
            assert_eq!(self.layout.site[r.start], Site::Private);
            prog.push(self.dummy(r.start, m, a));
            r.start += 1;
        }
        assert_eq!(r.end % 2, 0);
        for i in r.step_by(2) {
            let pair = [self.dummy(i, m, a), self.dummy(i + 1, m, a)];
            let mut cols = self.layout.swaps[i / 2];
            while cols != 0 {
                let j = cols.trailing_zeros() as usize;
                cols &= cols - 1;
                let [before, later] = a.order(m, pair.map(|op| target(op, j)));
                self.reads.push(prog, before);
                after.push(later);
            }
            prog.extend(pair);
            for later in after.drain(..) {
                self.reads.push(prog, later);
            }
        }
    }
}

pub struct Large {
    pub program: Program,
    pub tests: Vec<crate::plan::Coefficients>,
    pub arithmetic: Arithmetic,
    kinds: Vec<Kind>,
    ranges: Vec<Range<usize>>,
    advice: Advice,
}

pub struct Arithmetic {
    pub products: [[Vec<usize>; 15]; 2],
    pub first_jump_group: usize,
    pub pointer_differences: Vec<verifier::K>,
}

fn ranges(m: &Memory) -> Vec<Range<usize>> {
    let mut r = Vec::new();
    let mut j = 0;
    let supplied = |k: Kind| matches!(k, Kind::Supplied | Kind::Uniform(_));
    while j < 3 * L {
        if !supplied(m.slots[j]) {
            j += 1;
            continue;
        }
        let i = j;
        while j < 3 * L && j - i < 1 << 18 && supplied(m.slots[j]) {
            j += 1;
        }
        r.push(i..j);
    }
    for i in (3 * L..8 * L).step_by(1 << 18) {
        r.push(i..i + (1 << 18));
    }
    r
}

pub fn place(mut child: Builder, rows: usize) -> Large {
    let _stage = tracing::info_span!("large_layout").entered();
    assert_eq!((child.literals[&E::ZERO], child.literals[&E::ONE]), (ZERO, ONE));
    let halt = child.literal(E::new(isa::g_pow(L as u32 - 1), 0, 0));
    let n = child.counts();
    assert_eq!(n[3], 0);
    let jumps = n[4].next_multiple_of(16)..n[4].next_multiple_of(16) + 96;
    assert!(jumps.end < ROWS[4]);
    assert!(n[0] + 256 <= ROWS[0] && n[2] <= ROWS[2] && n[5] <= 4096);
    let map = Relocation::shifted(&child, PRIVATE as u32);
    let mut m = Memory::new(child.next as usize - 5);
    let mut prog = Vec::with_capacity(L);
    let mut hints = HashMap::<u32, Vec<RHint>>::new();
    let mut checks = child.rows.into_iter();
    for i in 0..5 {
        let (h, op) = checks.next().unwrap();
        assert!(h.is_empty() && matches!(op,Op::Set{o,..} if o==i));
        prog.push(op);
    }
    for j in 0..256 {
        let a = (ALIGNED + j) as u32;
        prog.push(Op::Xor {
            a,
            b: a + 256,
            c: a + 512,
        });
    }
    let mut layout = Plan::for_rows(rows);
    let tests = std::mem::take(&mut layout.tests);
    let private = layout.site.iter().position(|&s| s == Site::Private).unwrap();
    assert!(layout.site[private..private + 4096].iter().all(|&s| s == Site::Private));
    let (mut calls, mut advice) = Calls::new(layout, &mut m);
    calls.interval(0..private, &mut m, &mut advice, &mut prog);
    let mut row = 0;
    for (h, op) in checks {
        if matches!(op, Op::Mul { .. }) {
            while let Some(pad) = m.mul[row] {
                prog.push(pad);
                row += 1;
            }
            row += 1;
        }
        if !h.is_empty() {
            hints.insert(prog.len() as u32, h.into_iter().map(|x| map.hint(x)).collect());
        }
        prog.push(map.op(op));
    }
    calls.interval(private + n[5]..M, &mut m, &mut advice, &mut prog);
    calls.reads.finish(&mut prog);
    assert_eq!(advice.orders.len(), if rows == 376 { 584768 } else { 540992 } + 512);
    let mut copies = 0;
    for j in row..ROWS[1] {
        if let Some(op) = m.mul[j] {
            prog.push(op);
        } else if copies < 64 {
            let a = m.run(1, Kind::Uniform(3));
            let c = m.run(1, Kind::Computed);
            prog.push(Op::Mul { a, b: ONE, c });
            copies += 1;
        } else {
            prog.push(Op::Mul {
                a: ZERO,
                b: ZERO,
                c: ZERO,
            });
        }
    }
    assert_eq!(copies, 64);
    for _ in n[0] + 256..ROWS[0] {
        prog.push(Op::Xor {
            a: ZERO,
            b: ZERO,
            c: ZERO,
        });
    }
    for _ in n[2]..ROWS[2] {
        prog.push(Op::Set { o: ZERO, k: E::ZERO });
    }
    for j in n[4]..ROWS[4] - 1 {
        let [od, of] = if jumps.contains(&j) {
            std::array::from_fn(|_| m.run(1, Kind::Uniform(1)))
        } else {
            [ONE, ONE]
        };
        prog.push(Op::Jump { oc: ZERO, od, of });
    }
    prog.push(map.op(Op::Jump {
        oc: ONE,
        od: halt,
        of: ONE,
    }));
    let mut actual = [0usize; 6];
    for op in &prog {
        actual[match op {
            Op::Xor { .. } => 0,
            Op::Mul { .. } => 1,
            Op::Set { .. } => 2,
            Op::Deref { .. } => 3,
            Op::Jump { .. } => 4,
            Op::Keccak { .. } => 5,
        }] += 1;
    }
    assert_eq!(actual, ROWS);
    prog.resize(L, Op::Set { o: ZERO, k: E::ZERO });
    let ranges = ranges(&m);
    let init = hints.entry(0).or_default();
    for x in &ranges {
        init.push(RHint::WitnessStack {
            name: NOISE.into(),
            base: x.start as u32,
            len: x.len() as u32,
        });
    }
    let remaining = m.slots.iter().filter(|&&k| k == Kind::Free).count();
    println!(
        "large layout, rows {actual:?}, {remaining} active cells free, {} choices, {} orders, {} hint runs",
        advice.choices.len(),
        advice.orders.len(),
        ranges.len()
    );
    let program = CompiledProgram {
        prog,
        hints,
        main_frame: (3 * L) as u32,
        fn_ranges: vec![],
        src_lines: vec![],
    }
    .into();
    let pointer_differences = advice.orders[..512]
        .iter()
        .map(|o| {
            let [x, y] = o.addresses.map(isa::g_pow);
            verifier::K(x ^ y)
        })
        .collect();
    Large {
        program,
        tests,
        arithmetic: Arithmetic {
            products: m.triples,
            first_jump_group: jumps.start / 16,
            pointer_differences,
        },
        kinds: m.slots,
        ranges,
        advice,
    }
}

fn coin(r: &mut impl Read) -> usize {
    let mut byte = [0u8; 1];
    r.read_exact(&mut byte).unwrap();
    usize::from(byte[0] & 1)
}

fn word(r: &mut impl Read, n: u8) -> E {
    let mut b = [0; 24];
    r.read_exact(&mut b[..8 * usize::from(n)]).unwrap();
    let [x, y, z] = std::array::from_fn(|j| u64::from_le_bytes(b[8 * j..8 * j + 8].try_into().unwrap()));
    E::new(x, y, z)
}

impl Large {
    pub fn randomize(&self, out: &mut Streams, r: &mut impl Read) {
        let _stage = tracing::info_span!("large_hints").entered();
        let mut fixed = vec![E::ZERO; 3 * L];
        for &(i, v) in &self.advice.constants {
            fixed[i as usize] = v;
        }
        for choice in &self.advice.choices {
            let v = &self.advice.pairs[choice.edge][coin(r)];
            let i = choice.first as usize;
            fixed[i..i + choice.width].copy_from_slice(&v[choice.offset..choice.offset + choice.width]);
        }
        for sw in &self.advice.orders {
            let b = coin(r);
            for (i, p) in sw.pointers.into_iter().enumerate() {
                fixed[p as usize] = E::new(isa::g_pow(sw.addresses[i ^ b]), 0, 0);
            }
        }
        let entries = self
            .ranges
            .iter()
            .map(|range| {
                range
                    .clone()
                    .map(|j| match self.kinds.get(j).copied().unwrap_or(Kind::Uniform(3)) {
                        Kind::Uniform(limbs) => word(r, limbs),
                        Kind::Supplied => fixed[j],
                        _ => unreachable!(),
                    })
                    .collect()
            })
            .collect();
        out.push((NOISE.into(), entries));
    }

    pub fn execute(&self, streams: Streams, public: [E; 2]) {
        use experimental_lean_vm_core::cpu::{execute, from_scalar};
        let _stage = tracing::info_span!("large_execution").entered();
        let streams = streams
            .into_iter()
            .map(|(name, entries)| {
                let data = entries
                    .into_iter()
                    .map(|words| words.into_iter().map(from_scalar).collect())
                    .collect();
                (name, data)
            })
            .collect::<Vec<_>>();
        let run = execute(&self.program, &streams, public.map(from_scalar)).unwrap();
        assert_eq!(run.cycles, ROWS.iter().sum::<usize>());
        assert_eq!(run.mem_used, 8 * L);
        assert_eq!(run.mem.len(), 8 * L);
        assert!(run.unconstrained_reads.is_empty());
        println!(
            "large execution completed, {} cycles, {} cells, no unconstrained reads",
            run.cycles, run.mem_used
        );
    }
}
