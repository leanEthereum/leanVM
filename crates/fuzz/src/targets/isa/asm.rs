//! Programs valid by construction. A frame's code is written once and may run many times (a function called from
//! several sites, a loop's body), so the generator tracks what it knows of a cell on every run that writes it
//! ([`Info`]), not its value, and reads a cell only where that knowledge makes the instruction valid. Each witness hint
//! pops a stream of its own, whose entries the generator draws per run from the hint's [`Kind`]s.

use crate::Source;
use isa::{BitsDest, KeccakFlags, Op, RHint, STATE_CELLS};
use primitives::field::F192;
use std::collections::{BTreeMap, HashMap};

/// What every run that writes a cell writes there, as far as an instruction reading it cares.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Info {
    /// The word, when every run writes the same one.
    pub val: Option<F192>,
    /// In `K`: limbs 1 and 2 zero.
    pub k: bool,
    pub nz: bool,
    /// Limb 2 zero: a `KECCAK` cell.
    pub lanes: bool,
}

impl Info {
    pub const ANY: Self = Self {
        val: None,
        k: false,
        nz: false,
        lanes: false,
    };

    pub fn of(v: F192) -> Self {
        Self {
            val: Some(v),
            k: v.c1 == 0 && v.c2 == 0,
            nz: !v.is_zero(),
            lanes: v.c2 == 0,
        }
    }

    fn xor(a: Self, b: Self) -> Self {
        match (a.val, b.val) {
            (Some(x), Some(y)) => Self::of(x + y),
            _ => Self {
                val: None,
                k: a.k && b.k,
                nz: false,
                lanes: a.lanes && b.lanes,
            },
        }
    }

    fn mul(a: Self, b: Self) -> Self {
        match (a.val, b.val) {
            (Some(x), Some(y)) => Self::of(x * y),
            _ => Self {
                val: None,
                k: a.k && b.k,
                nz: a.nz && b.nz,
                lanes: a.k && b.k,
            },
        }
    }

    /// `c / a`, `a` nonzero.
    fn div(c: Self, a: Self) -> Self {
        match (c.val, a.val) {
            (Some(x), Some(y)) => Self::of(x * y.inv()),
            _ => Self {
                val: None,
                k: c.k && a.k,
                nz: c.nz,
                lanes: c.k && a.k,
            },
        }
    }
}

/// The address `g^i` as a machine word.
pub fn addr(i: u32) -> F192 {
    F192::new(isa::g_pow(i), 0, 0)
}

pub fn word(v: u64) -> F192 {
    F192::new(v, 0, 0)
}

/// What a witness word holds on every run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Any,
    Lanes,
    K,
    NzK,
    Bit,
    Zero,
}

impl Kind {
    pub fn info(self) -> Info {
        let k = Info {
            val: None,
            k: true,
            nz: false,
            lanes: true,
        };
        match self {
            Kind::Any => Info::ANY,
            Kind::Lanes => Info { k: false, ..k },
            Kind::K | Kind::Bit => k,
            Kind::NzK => Info { nz: true, ..k },
            Kind::Zero => Info::of(F192::ZERO),
        }
    }

    pub fn draw(self, src: &mut Source) -> F192 {
        match self {
            Kind::Any => src.f192(),
            Kind::Lanes => F192::new(src.edgy_u64(), src.u64(), 0),
            Kind::K => word(src.edgy_u64()),
            Kind::NzK => word(src.edgy_u64().max(1)),
            Kind::Bit => word(src.below(2) as u64),
            Kind::Zero => F192::ZERO,
        }
    }

    fn pick(src: &mut Source) -> Self {
        *src.pick(&[Kind::Any, Kind::Lanes, Kind::K, Kind::NzK, Kind::Bit, Kind::Zero])
    }
}

/// A heap buffer a frame allocated, through its pointer cell.
#[derive(Clone, Debug)]
pub struct Region {
    pub ptr: u32,
    pub size: u32,
    pub cells: BTreeMap<u32, Info>,
    /// Cells a `DEREF` linked to a frame cell, both unwritten.
    pub linked: Vec<u32>,
}

/// A function: its code's first pc, its frame's size, what its callers pass and what it leaves.
#[derive(Clone, Debug)]
pub struct Func {
    pub entry: u32,
    pub frame: u32,
    /// Arguments at cells `ARGS..`.
    pub args: Vec<Info>,
    /// Cells it writes, by offset.
    pub outs: Vec<(u32, Info)>,
    /// What one call pops and calls.
    pub per_run: PerRun,
}

/// What one run of a frame's code pops: per stream its word kinds, then the functions it calls, in order.
#[derive(Clone, Debug, Default)]
pub struct PerRun {
    pub streams: Vec<(String, Vec<Kind>)>,
    pub calls: Vec<usize>,
    pub loops: Vec<LoopRun>,
}

/// What one run of a loop pops: its streams' fixed entries, then per iteration taking the extra path an entry of two
/// words of its extra stream, then its body's, per iteration.
#[derive(Clone, Debug)]
pub struct LoopRun {
    pub fixed: Vec<(String, Vec<Vec<F192>>)>,
    pub extra: Option<(String, usize)>,
    pub body: PerRun,
    pub n: usize,
}

/// A callee's frame: the caller's frame pointer, the return pc, its own frame pointer, then the arguments.
pub const CALLER_FP: u32 = 0;
pub const RET: u32 = 1;
pub const SELF: u32 = 2;
pub const ARGS: u32 = 3;

/// The whole program being written: the code, the hints, the functions, the witness, the static frames.
pub struct Prog {
    pub code: Vec<Op>,
    pub hints: HashMap<u32, Vec<RHint>>,
    pub funcs: Vec<Func>,
    pub witness: Vec<(String, Vec<Vec<F192>>)>,
    streams: usize,
    /// The next cell a static frame may take, past main's cells.
    pub static_next: u32,
    /// `SET`s whose immediate is `g^` the halt pc, patched once the length is known.
    pub halt_fixups: Vec<usize>,
}

impl Prog {
    pub fn new(static_base: u32) -> Self {
        Self {
            code: Vec::new(),
            hints: HashMap::new(),
            funcs: Vec::new(),
            witness: Vec::new(),
            streams: 0,
            static_next: static_base,
            halt_fixups: Vec::new(),
        }
    }

    /// A fresh stream name.
    pub fn stream(&mut self) -> String {
        self.streams += 1;
        format!("s{}", self.streams)
    }

    /// `n` cells of static memory.
    pub fn static_frame(&mut self, n: u32) -> u32 {
        let base = self.static_next;
        self.static_next += n;
        base
    }

    /// Append the code and hints `f` has written so far, which start at the program's length, and go on writing it
    /// past them.
    pub fn flush(&mut self, f: &mut Frame) {
        assert_eq!(f.base as usize, self.code.len(), "a frame is placed where it starts");
        let at = self.code.len();
        self.halt_fixups.extend(f.halt_fixups.drain(..).map(|i| at + i));
        self.code.append(&mut f.code);
        for (pc, h) in f.hints.drain(..) {
            self.hints.entry(pc).or_default().push(h);
        }
        f.base = self.code.len() as u32;
    }

    /// One run's entries: every stream's next entry, then the calls', recursively.
    pub fn draw_run(&mut self, run: &PerRun, src: &mut Source) {
        for (name, kinds) in &run.streams {
            let entry = kinds.iter().map(|k| k.draw(src)).collect();
            self.push_entry(name, entry);
        }
        for &f in &run.calls {
            let run = self.funcs[f].per_run.clone();
            self.draw_run(&run, src);
        }
        for l in &run.loops {
            for (name, entries) in &l.fixed {
                for e in entries {
                    self.push_entry(name, e.clone());
                }
            }
            if let Some((name, count)) = &l.extra {
                for _ in 0..*count {
                    let e = vec![src.f192(), src.f192()];
                    self.push_entry(name, e);
                }
            }
            for _ in 0..l.n {
                self.draw_run(&l.body, src);
            }
        }
    }

    pub fn push_entry(&mut self, name: &str, entry: Vec<F192>) {
        match self.witness.iter_mut().find(|(n, _)| n == name) {
            Some((_, entries)) => entries.push(entry),
            None => self.witness.push((name.to_string(), vec![entry])),
        }
    }

    /// Pad to `len`, a power of two at least one past the code, and patch the halt pc.
    pub fn finish(&mut self, len: usize, pad: impl Fn(usize) -> Op) {
        assert!(len.is_power_of_two() && len > self.code.len());
        while self.code.len() < len {
            let i = self.code.len();
            self.code.push(pad(i));
        }
        let halt = addr(len as u32 - 1);
        for &i in &self.halt_fixups {
            if let Op::Set { o, .. } = self.code[i] {
                self.code[i] = Op::Set { o, k: halt.into() };
            }
        }
    }
}

/// One frame's code being written.
pub struct Frame {
    /// The pc of the first instruction.
    pub base: u32,
    pub code: Vec<Op>,
    /// Hints at absolute pcs.
    pub hints: Vec<(u32, RHint)>,
    pub cells: BTreeMap<u32, Info>,
    /// Cells a `DEREF` linked, unwritten: never read.
    pub linked: Vec<u32>,
    pub next: u32,
    /// A cell holding `g^fp`.
    pub self_ptr: u32,
    pub heap: Vec<Region>,
    pub per_run: PerRun,
    /// Indices into `code` of `SET`s of the halt pc.
    pub halt_fixups: Vec<usize>,
    /// Runs of cells a `KECCAK` wrote, for another to read.
    outs: Vec<(u32, usize)>,
    /// The fewest cells past `next` a step may take: the frame's limit is the caller's.
    pub limit: u32,
}

impl Frame {
    pub fn new(base: u32, first_free: u32, self_ptr: u32, limit: u32) -> Self {
        Self {
            base,
            code: Vec::new(),
            hints: Vec::new(),
            cells: BTreeMap::new(),
            linked: Vec::new(),
            next: first_free,
            self_ptr,
            heap: Vec::new(),
            per_run: PerRun::default(),
            halt_fixups: Vec::new(),
            outs: Vec::new(),
            limit,
        }
    }

    pub fn pc(&self) -> u32 {
        self.base + self.code.len() as u32
    }

    pub fn full(&self) -> bool {
        self.next + 512 >= self.limit
    }

    pub fn fresh(&mut self, n: u32) -> u32 {
        let c = self.next;
        self.next += n;
        c
    }

    pub fn op(&mut self, op: Op) {
        self.code.push(op);
    }

    pub fn hint(&mut self, h: RHint) {
        let pc = self.pc();
        self.hints.push((pc, h));
    }

    pub fn wrote(&mut self, c: u32, info: Info) {
        self.cells.insert(c, info);
    }

    pub fn set_at(&mut self, o: u32, v: F192) {
        self.op(Op::Set { o, k: v.into() });
        self.wrote(o, Info::of(v));
    }

    /// A fresh cell set to `v`.
    pub fn set(&mut self, v: F192) -> u32 {
        let o = self.fresh(1);
        self.set_at(o, v);
        o
    }

    /// A written cell whose info satisfies `ok`.
    pub fn pick(&self, src: &mut Source, ok: impl Fn(&Info) -> bool) -> Option<(u32, Info)> {
        let cells: Vec<(u32, Info)> = self
            .cells
            .iter()
            .filter(|(_, i)| ok(i))
            .map(|(&c, &i)| (c, i))
            .collect();
        (!cells.is_empty()).then(|| cells[src.below(cells.len())])
    }

    /// A written cell whose info satisfies `ok`, or a fresh one set to `make()`.
    pub fn need(&mut self, src: &mut Source, ok: impl Fn(&Info) -> bool, make: impl Fn(&mut Source) -> F192) -> u32 {
        if src.chance(3, 4)
            && let Some((c, _)) = self.pick(src, &ok)
        {
            return c;
        }
        let v = make(src);
        self.set(v)
    }

    /// A word for a `SET`.
    pub fn value(src: &mut Source) -> F192 {
        match src.below(6) {
            0 => word(src.edgy_u64()),
            1 => addr(src.below(1 << 10) as u32),
            2 => F192::new(src.u64(), src.u64(), 0),
            3 => F192::ZERO,
            _ => src.f192(),
        }
    }

    /// A stream popped by one hint here, its entries drawn per run from `kinds`.
    pub fn stream(&mut self, prog: &mut Prog, kinds: Vec<Kind>) -> String {
        let name = prog.stream();
        self.per_run.streams.push((name.clone(), kinds));
        name
    }

    /// One straight-line step: an instruction or a hint and the instructions that use it.
    pub fn step(&mut self, src: &mut Source, prog: &mut Prog) {
        if self.cells.len() < 3 || src.chance(1, 8) {
            let v = Self::value(src);
            self.set(v);
            return;
        }
        match src.below(24) {
            0..=3 => {
                let (a, ia) = self.pick(src, |_| true).unwrap();
                let (b, ib) = self.pick(src, |_| true).unwrap();
                let c = self.fresh(1);
                self.op(Op::Xor { a, b, c });
                self.wrote(c, Info::xor(ia, ib));
            }
            4..=6 => {
                let (a, ia) = self.pick(src, |_| true).unwrap();
                let (b, ib) = self.pick(src, |_| true).unwrap();
                let c = self.fresh(1);
                self.op(Op::Mul { a, b, c });
                self.wrote(c, Info::mul(ia, ib));
            }
            7 => self.back_solve(src),
            8 if src.chance(1, 4) => {
                // An announced pointer into the frame, which writes nothing.
                let offset = src.below(self.next as usize + 64) as u32;
                self.hint(RHint::FrameAddress { offset });
                let v = Self::value(src);
                self.set(v);
            }
            8 => self.assert_eq(src),
            9..=11 => self.deref(src),
            12 | 13 => self.keccak(src),
            14..=17 => self.computed_hint(src),
            18 | 19 => self.witness(src, prog),
            20 => self.alloc(src),
            21 => self.untaken(src),
            22 => self.skip(src),
            _ => self.inverse(src),
        }
    }

    /// `MUL` with its result written and one operand fresh: the executor solves for the operand.
    fn back_solve(&mut self, src: &mut Source) {
        let Some((a, ia)) = self.pick(src, |i| i.nz) else {
            return;
        };
        let (c, ic) = self.pick(src, |_| true).unwrap();
        let b = self.fresh(1);
        self.op(if src.bool() {
            Op::Mul { a, b, c }
        } else {
            Op::Mul { a: b, b: a, c }
        });
        self.wrote(b, Info::div(ic, ia));
    }

    /// `XOR` into a written cell that holds the sum already: an `assert`.
    fn assert_eq(&mut self, src: &mut Source) {
        let Some((a, ia)) = self.pick(src, |i| i.val.is_some()) else {
            return;
        };
        let (c, ic) = self.pick(src, |i| i.val.is_some()).unwrap();
        let b = self.set(ic.val.unwrap() + ia.val.unwrap());
        self.op(Op::Xor { a, b, c });
    }

    /// `DEREF` through this frame's own pointer or a buffer's: a copy either way, or a link of two unwritten cells that
    /// a later write resolves.
    fn deref(&mut self, src: &mut Source) {
        let heap: Vec<usize> = (0..self.heap.len()).filter(|&r| self.heap[r].size > 0).collect();
        if heap.is_empty() || src.chance(1, 3) {
            // Within the frame: `fp[self] · g^o2` is cell `o2`.
            let (w, iw) = self.pick(src, |_| true).unwrap();
            let f = self.fresh(1);
            let p = self.self_ptr;
            self.op(if src.bool() {
                Op::Deref { o1: p, o2: w, o3: f }
            } else {
                Op::Deref { o1: p, o2: f, o3: w }
            });
            self.wrote(f, iw);
            return;
        }
        let r = heap[src.below(heap.len())];
        let (ptr, size) = (self.heap[r].ptr, self.heap[r].size);
        let off = src.below(size as usize) as u32;
        let state = if self.heap[r].cells.contains_key(&off) {
            1
        } else if self.heap[r].linked.contains(&off) {
            2
        } else {
            0
        };
        match state {
            // Copy into the buffer, or link the fresh buffer cell to a fresh frame cell.
            0 if src.chance(1, 3) => {
                let f = self.fresh(1);
                self.op(Op::Deref {
                    o1: ptr,
                    o2: off,
                    o3: f,
                });
                self.heap[r].linked.push(off);
                self.linked.push(f);
                if src.bool() {
                    // Write the frame side: the buffer cell follows.
                    let v = Self::value(src);
                    self.set_at(f, v);
                    self.heap[r].linked.retain(|&c| c != off);
                    self.linked.retain(|&c| c != f);
                    self.heap[r].cells.insert(off, Info::of(v));
                }
            }
            0 => {
                let (w, iw) = self.pick(src, |_| true).unwrap();
                self.op(Op::Deref {
                    o1: ptr,
                    o2: off,
                    o3: w,
                });
                self.heap[r].cells.insert(off, iw);
            }
            1 => {
                let iw = self.heap[r].cells[&off];
                let f = self.fresh(1);
                self.op(Op::Deref {
                    o1: ptr,
                    o2: off,
                    o3: f,
                });
                self.wrote(f, iw);
            }
            // A linked buffer cell: never read, but touched again it links one more cell.
            _ => {
                let f = self.fresh(1);
                self.op(Op::Deref {
                    o1: ptr,
                    o2: off,
                    o3: f,
                });
                self.linked.push(f);
            }
        }
    }

    /// A fresh `KECCAK` cell holding only the bits `mask` allows.
    fn kcell(&mut self, src: &mut Source, mask: u128) -> u32 {
        self.set(F192::new(src.u64() & mask as u64, src.u64() & (mask >> 64) as u64, 0))
    }

    /// Whether every run's word in a cell of `info` holds only the bits `mask` allows.
    fn fits(info: &Info, mask: u128) -> bool {
        info.lanes
            && match info.val {
                Some(v) => (u128::from(v.c0) | u128::from(v.c1) << 64) & !mask == 0,
                None => mask == u128::MAX,
            }
    }

    /// A cell for one `KECCAK` read of `mask`: a written one that fits, or a fresh one.
    fn kread(&mut self, src: &mut Source, mask: u128) -> u32 {
        if src.chance(2, 3)
            && let Some((o, _)) = self.pick(src, |i| Self::fits(i, mask))
        {
            return o;
        }
        self.kcell(src, mask)
    }

    /// A run of cells for consecutive `KECCAK` reads of `masks`: a previous output run that fits, or fresh cells.
    fn krun(&mut self, src: &mut Source, masks: &[u128]) -> u32 {
        let n = masks.len();
        if src.bool() {
            let runs: Vec<u32> = (self.outs.iter())
                .flat_map(|&(o, len)| (0..(len + 1).saturating_sub(n)).map(move |s| o + s as u32))
                .filter(|&o| (0..n).all(|k| self.cells.get(&(o + k as u32)).is_some_and(|i| Self::fits(i, masks[k]))))
                .collect();
            if !runs.is_empty() {
                return runs[src.below(runs.len())];
            }
        }
        let o = self.next;
        for &mask in masks {
            self.kcell(src, mask);
        }
        o
    }

    /// `KECCAK` of every flag word, its message from written cells where the flags leave a cell free and from fresh
    /// cells shaped as they pin it elsewhere.
    pub fn keccak(&mut self, src: &mut Source) {
        let flags = *src.pick(valid_flags());
        self.keccak_with(src, flags);
    }

    /// `KECCAK` of `flags`.
    pub fn keccak_with(&mut self, src: &mut Source, flags: KeccakFlags) {
        let masks = read_masks(flags);
        let m: [u32; 4] = std::array::from_fn(|k| self.kread(src, masks[k]));
        let tail = self.krun(src, &masks[4..8]);
        let b8 = self.kread(src, masks[8]);
        let cap = self.krun(src, &masks[9..13]);
        let x = [self.krun(src, &masks[13..15]), self.krun(src, &masks[15..17])];
        let out = self.fresh(STATE_CELLS as u32);
        let op = Op::Keccak {
            m,
            tail,
            b8,
            cap,
            out,
            x,
            flags,
        };
        self.op(op);
        let k = isa::KeccakOp::of(&op);
        let reads: Vec<Info> = (0..verifier::layout::KECCAK_READ_CELLS)
            .map(|c| {
                let (o, step) = k.cell_parts(c);
                self.cells[&(o + step)]
            })
            .collect();
        let written = flags.written();
        let outs: Vec<Info> = match reads.iter().map(|i| i.val).collect::<Option<Vec<F192>>>() {
            Some(vals) => {
                let limbs: [[u64; 2]; verifier::layout::KECCAK_READ_CELLS] =
                    std::array::from_fn(|c| [vals[c].c0, vals[c].c1]);
                let (mut lanes, _) = isa::keccak_input(flags, &limbs).expect("a read the masks allow");
                keccak256::keccak_f(&mut lanes);
                let cells: Vec<[u64; 2]> = match flags.place {
                    Some(o) => isa::place_value(&vec![[0; 2]; written], &lanes, o.into()).0,
                    None => isa::cells_of_state(flags.out_odd, &lanes)[..written].to_vec(),
                };
                cells.iter().map(|&[a, b]| Info::of(F192::new(a, b, 0))).collect()
            }
            None => vec![Kind::Lanes.info(); written],
        };
        for (j, info) in outs.into_iter().enumerate() {
            self.wrote(out + j as u32, info);
        }
        self.outs.push((out, written));
    }

    /// A hint that computes advice from a cell: bits, limbs, digits, windows, a log.
    fn computed_hint(&mut self, src: &mut Source) {
        match src.below(6) {
            0 => {
                let (value, iv) = self.pick(src, |_| true).unwrap();
                let nbits = src.range(1, 192) as u32;
                let (dest, base) = self.bits_dest(src);
                self.hint(RHint::BitDecompose {
                    value,
                    bits: dest,
                    nbits,
                });
                self.bits_written(
                    dest,
                    base,
                    nbits,
                    |j| iv.val.map(|v| word(v.to_limbs()[j as usize / 64] >> (j % 64) & 1)),
                    Kind::Bit,
                );
            }
            1 => {
                let nbits = src.range(1, 22) as u32;
                let n = src.below(1 << nbits) as u32;
                let value = self.set(addr(n));
                let (dest, base) = self.bits_dest(src);
                self.hint(RHint::BitDecomposeExp {
                    value,
                    bits: dest,
                    nbits,
                });
                self.bits_written(dest, base, nbits, |j| Some(word(u64::from(n >> j & 1))), Kind::Bit);
            }
            2 => {
                let nbits = src.range(1, 22) as u32;
                let n = src.below(1 << nbits) as u128;
                let value = self.set(addr(n as u32));
                let digit_bits = src.range(1, 12) as u32;
                let ndigits = src.range(1, 8) as u32;
                let (start, start_cell) = if src.bool() {
                    (src.below(40) as u32, None)
                } else {
                    let s = src.below(1 << 7) as u32;
                    (0, Some((s, self.set(addr(s)))))
                };
                let s = start_cell.map_or(start, |(s, _)| s);
                let (dest, base) = self.bits_dest(src);
                self.hint(RHint::DigitDecomposeExp {
                    value,
                    dst: dest,
                    nbits,
                    ndigits,
                    digit_bits,
                    start,
                    start_cell: start_cell.map(|(_, c)| c),
                });
                let mask = (1u128 << digit_bits) - 1;
                self.bits_written(
                    dest,
                    base,
                    ndigits,
                    |j| {
                        let from = u64::from(s) + u64::from(digit_bits) * u64::from(j);
                        let d = if from >= 128 { 0 } else { (n >> from) & mask };
                        Some(addr(d as u32))
                    },
                    Kind::NzK,
                );
            }
            3 => {
                let (value, iv) = self.pick(src, |_| true).unwrap();
                let width = src.range(1, 12) as u32;
                let count = src.range(1, (192 / width).min(8) as usize) as u32;
                let start = src.below((192 - width * count) as usize + 1) as u32;
                let at = src.below(4) as u32;
                let (dest, base) = self.bits_dest(src);
                self.hint(RHint::WindowsExp {
                    value,
                    dest,
                    at,
                    start,
                    width,
                    count,
                });
                // The run checked spans `at + count` cells from the base; the cells written are its last `count`.
                self.bits_written(
                    dest,
                    base,
                    at + count,
                    |j| {
                        let i = j.checked_sub(at)?;
                        let v = iv.val?;
                        let bit = |b: u32| v.to_limbs()[b as usize / 64] >> (b % 64) & 1;
                        let n = (0..width).fold(0u32, |n, b| n | (bit(start + i * width + b) as u32) << b);
                        Some(addr(n))
                    },
                    Kind::NzK,
                );
                // The first `at` cells of the run are not written.
                self.unwrite(dest, base, at);
            }
            4 => {
                let (value, iv) = self.pick(src, |_| true).unwrap();
                let len = src.range(1, 3) as u32;
                let base = self.fresh(len);
                self.hint(RHint::FieldLimbs { value, base, len });
                for j in 0..len {
                    let info = iv
                        .val
                        .map_or(Kind::K.info(), |v| Info::of(word(v.to_limbs()[j as usize])));
                    self.wrote(base + j, info);
                }
            }
            _ => {
                // The log of the integer whose bits are the run's nonzero cells.
                // Cells of this frame only: past it, another run's cells.
                let nbits = src.range(1, 128.min(self.next as usize - 1)) as u32;
                let bits = self.next - nbits;
                let floor = src.below(70) as u32;
                let dst = self.fresh(1);
                let value = (0..nbits).map(|j| {
                    let c = bits + j;
                    // A cell the frame did not write may hold what another run wrote, as a loop's previous
                    // iteration.
                    match self.cells.get(&c) {
                        Some(i) if i.nz => Some(true),
                        Some(i) => i.val.map(|v| !v.is_zero()),
                        None => None,
                    }
                });
                let value: Option<u128> = value
                    .enumerate()
                    .try_fold(0, |w, (j, b)| b.map(|b| w | u128::from(b) << j));
                self.hint(RHint::Log2Ceil {
                    bits: BitsDest::Stack(bits),
                    dst,
                    nbits,
                    floor,
                });
                let info = match value {
                    Some(w) => {
                        let cl = if w <= 1 {
                            0
                        } else {
                            u128::BITS - (w - 1).leading_zeros()
                        };
                        Info::of(addr(cl.max(floor)))
                    }
                    None => Kind::NzK.info(),
                };
                self.wrote(dst, info);
            }
        }
        // A hint runs before an instruction.
        let v = Self::value(src);
        self.set(v);
    }

    /// Where a computed hint writes: fresh frame cells, or a buffer's fresh cells.
    fn bits_dest(&mut self, src: &mut Source) -> (BitsDest, u32) {
        if src.chance(1, 3) {
            // Room for the longest run a computed hint writes.
            let size = src.range(192, 256) as u32;
            let ptr = self.fresh(1);
            self.hint(RHint::Alloc { ptr, size });
            self.wrote(ptr, Kind::NzK.info());
            self.heap.push(Region {
                ptr,
                size,
                cells: BTreeMap::new(),
                linked: Vec::new(),
            });
            (BitsDest::Heap(ptr), u32::MAX)
        } else {
            (BitsDest::Stack(self.next), self.next)
        }
    }

    /// Record a computed hint's `n` cells at `dest`, cell `j` holding `val(j)` on every run, or else `kind`.
    fn bits_written(&mut self, dest: BitsDest, base: u32, n: u32, val: impl Fn(u32) -> Option<F192>, kind: Kind) {
        let info = |j| val(j).map_or(kind.info(), Info::of);
        match dest {
            BitsDest::Stack(_) => {
                let b = self.fresh(n);
                debug_assert_eq!(b, base);
                for j in 0..n {
                    self.wrote(b + j, info(j));
                }
            }
            BitsDest::Heap(ptr) => {
                let r = self.heap.iter_mut().find(|r| r.ptr == ptr).unwrap();
                for j in 0..n {
                    r.cells.insert(j, info(j));
                }
            }
        }
    }

    /// Forget cells `0..n` of a computed hint's run at `dest`, which it does not write.
    fn unwrite(&mut self, dest: BitsDest, base: u32, n: u32) {
        match dest {
            BitsDest::Stack(_) => {
                for j in 0..n {
                    self.cells.remove(&(base + j));
                }
            }
            BitsDest::Heap(ptr) => {
                let r = self.heap.iter_mut().find(|r| r.ptr == ptr).unwrap();
                for j in 0..n {
                    r.cells.remove(&j);
                }
            }
        }
    }

    /// `Inverse`, and the `MUL` that checks it.
    fn inverse(&mut self, src: &mut Source) {
        let (value, iv) = self.pick(src, |i| i.nz).unwrap_or_else(|| {
            let o = self.set(word(src.u64() | 1));
            (o, self.cells[&o])
        });
        let dst = self.fresh(1);
        self.hint(RHint::Inverse { value, dst });
        let inv = match iv.val {
            Some(v) => Info::of(v.inv()),
            None => Info { val: None, ..iv },
        };
        self.wrote(dst, inv);
        let c = self.fresh(1);
        self.op(Op::Mul { a: value, b: dst, c });
        self.wrote(c, Info::of(F192::ONE));
    }

    /// A witness hint: frame cells or a buffer's, its words drawn per run.
    fn witness(&mut self, src: &mut Source, prog: &mut Prog) {
        let len = src.range(1, 6) as u32;
        let kinds: Vec<Kind> = (0..len).map(|_| Kind::pick(src)).collect();
        let name = self.stream(prog, kinds.clone());
        let heap: Vec<usize> = (0..self.heap.len())
            .filter(|&r| self.heap[r].size >= len && self.heap[r].cells.is_empty() && self.heap[r].linked.is_empty())
            .collect();
        if !heap.is_empty() && src.bool() {
            let r = heap[src.below(heap.len())];
            let lo = src.below((self.heap[r].size - len) as usize + 1) as u32;
            let ptr = self.heap[r].ptr;
            self.hint(RHint::WitnessHeap { name, ptr, lo, len });
            for (j, k) in kinds.iter().enumerate() {
                self.heap[r].cells.insert(lo + j as u32, k.info());
            }
        } else {
            let base = self.fresh(len);
            self.hint(RHint::WitnessStack { name, base, len });
            for (j, k) in kinds.iter().enumerate() {
                self.wrote(base + j as u32, k.info());
            }
        }
        let v = Self::value(src);
        self.set(v);
    }

    /// A buffer: of a constant size, of a size a cell holds as a g-power, or of an arm's size.
    fn alloc(&mut self, src: &mut Source) {
        let ptr = self.fresh(1);
        let size = match src.below(3) {
            0 => {
                let size = src.below(64) as u32;
                self.hint(RHint::Alloc { ptr, size });
                size
            }
            1 => {
                let size = src.below(64) as u32;
                let c = self.set(addr(size));
                self.hint(RHint::AllocDyn { ptr, size: c });
                size
            }
            _ => {
                let sizes: Vec<u32> = (0..src.range(1, 5)).map(|_| src.below(64) as u32).collect();
                let k = src.below(sizes.len());
                let sel = self.set(addr(k as u32));
                let size = sizes[k];
                self.hint(RHint::AllocArm { ptr, sel, sizes });
                size
            }
        };
        self.wrote(ptr, Kind::NzK.info());
        self.heap.push(Region {
            ptr,
            size,
            cells: BTreeMap::new(),
            linked: Vec::new(),
        });
        let v = Self::value(src);
        self.set(v);
    }

    /// A `JUMP` whose condition is zero: its target and frame cells any words of `K`.
    fn untaken(&mut self, src: &mut Source) {
        let oc = self.need(src, |i| i.val == Some(F192::ZERO), |_| F192::ZERO);
        let od = self.need(src, |i| i.k, |src| word(src.edgy_u64()));
        let of = self.need(src, |i| i.k, |src| word(src.edgy_u64()));
        self.op(Op::Jump { oc, od, of });
    }

    /// A taken `JUMP` forward over instructions that never run, in this frame.
    fn skip(&mut self, src: &mut Source) {
        let n = src.range(0, 6) as u32;
        let oc = self.need(src, |i| i.k && i.nz, |src| word(src.edgy_u64().max(1)));
        let t = self.fresh(1);
        // The target: past the `SET` of it, the `JUMP` and the dead code.
        let target = self.pc() + 2 + n;
        self.set_at(t, addr(target));
        self.op(Op::Jump {
            oc,
            od: t,
            of: self.self_ptr,
        });
        for _ in 0..n {
            self.op(garbage(src));
        }
    }

    /// A call of `f` in a frame at `base` (static) or a fresh buffer (allocated), its arguments from written cells,
    /// its results copied back. `own_fp` is this frame's `g^fp` cell.
    pub fn call(&mut self, src: &mut Source, prog: &Prog, f: usize, base: Option<u32>) {
        let func = &prog.funcs[f];
        let args: Vec<u32> = func
            .args
            .iter()
            .map(|want| {
                let want = *want;
                self.need(
                    src,
                    |i| (!want.k || i.k) && (!want.nz || i.nz) && (!want.lanes || i.lanes),
                    |src| {
                        let v = Kind::Lanes.draw(src);
                        match (want.k, want.nz) {
                            (true, true) => word(v.c0.max(1)),
                            (true, false) => word(v.c0),
                            (false, true) => F192::new(v.c0.max(1), v.c1, 0),
                            _ => v,
                        }
                    },
                )
            })
            .collect();
        let ptr = self.fresh(1);
        match base {
            Some(b) => self.set_at(ptr, addr(b)),
            None => {
                self.hint(RHint::Alloc { ptr, size: func.frame });
                self.wrote(ptr, Kind::NzK.info());
            }
        }
        let one = self.need(src, |i| i.val == Some(F192::ONE), |_| F192::ONE);
        let target = self.set(addr(func.entry));
        self.op(Op::Deref {
            o1: ptr,
            o2: CALLER_FP,
            o3: self.self_ptr,
        });
        self.op(Op::Deref {
            o1: ptr,
            o2: SELF,
            o3: ptr,
        });
        for (i, &a) in args.iter().enumerate() {
            self.op(Op::Deref {
                o1: ptr,
                o2: ARGS + i as u32,
                o3: a,
            });
        }
        // The return pc: past its own `SET`, the `DEREF` storing it and the `JUMP`.
        let ret = self.set(addr(self.pc() + 3));
        self.op(Op::Deref {
            o1: ptr,
            o2: RET,
            o3: ret,
        });
        self.op(Op::Jump {
            oc: one,
            od: target,
            of: ptr,
        });
        self.per_run.calls.push(f);
        // Copy some results back.
        let outs = func.outs.clone();
        for _ in 0..src.below(outs.len().min(4) + 1) {
            let (o, info) = outs[src.below(outs.len())];
            let c = self.fresh(1);
            self.op(Op::Deref { o1: ptr, o2: o, o3: c });
            self.wrote(c, info);
        }
    }
}

/// A function's frame being written: its arguments' infos chosen here. `entry` is its first pc.
/// With `halts`, it ends by jumping to the halt pc in `main`'s frame instead of returning; with `inner_loop`, it runs a
/// loop among its steps.
pub fn function(src: &mut Source, prog: &mut Prog, entry: u32, steps: usize, halts: bool, inner_loop: bool) -> Func {
    let nargs = src.below(4) as u32;
    let mut f = Frame::new(entry, ARGS + nargs, SELF, 1 << 12);
    f.wrote(CALLER_FP, Kind::NzK.info());
    f.wrote(RET, Kind::NzK.info());
    f.wrote(SELF, Kind::NzK.info());
    let args: Vec<Info> = (0..nargs)
        .map(|_| Kind::pick(src).info())
        .map(|i| Info { val: None, ..i })
        .collect();
    for (i, &a) in args.iter().enumerate() {
        f.wrote(ARGS + i as u32, a);
    }
    let at = inner_loop.then(|| src.below(steps + 1));
    for i in 0..=steps {
        if at == Some(i) {
            let funcs = prog.funcs.len();
            let run = super::loops::one_loop(src, &mut Vec::new(), prog, &mut f, funcs, true);
            f.per_run.loops.extend(run);
        }
        if f.full() || i == steps {
            break;
        }
        if !prog.funcs.is_empty() && src.chance(1, 12) {
            // A nested call, in a buffer: this code may run more than once.
            let g = src.below(prog.funcs.len());
            f.call(src, prog, g, None);
        } else {
            f.step(src, prog);
        }
    }
    if halts {
        let one = f.need(src, |i| i.val == Some(F192::ONE), |_| F192::ONE);
        let t = f.fresh(1);
        f.halt_fixups.push(f.code.len());
        f.set_at(t, F192::ZERO);
        f.op(Op::Jump {
            oc: one,
            od: t,
            of: one,
        });
    } else {
        let one = f.need(src, |i| i.k && i.nz, |_| F192::ONE);
        // Return: to the pc in cell `RET`, in the frame in cell `CALLER_FP`.
        f.op(Op::Jump {
            oc: one,
            od: RET,
            of: CALLER_FP,
        });
    }
    let outs: Vec<(u32, Info)> = f
        .cells
        .iter()
        .filter(|&(&c, _)| c >= ARGS)
        .map(|(&c, &i)| (c, i))
        .collect();
    let frame = f.next + src.below(8) as u32;
    prog.flush(&mut f);
    let per_run = f.per_run;
    Func {
        entry,
        frame,
        args,
        outs,
        per_run,
    }
}

/// Every flag combination a bytecode word encodes.
pub fn valid_flags() -> &'static [KeccakFlags] {
    static FLAGS: std::sync::OnceLock<Vec<KeccakFlags>> = std::sync::OnceLock::new();
    FLAGS.get_or_init(|| {
        let mut all = Vec::new();
        for bits in 0..32u8 {
            for place in [
                None,
                Some(0),
                Some(2),
                Some(4),
                Some(6),
                Some(8),
                Some(10),
                Some(12),
                Some(14),
            ] {
                let f = KeccakFlags {
                    in_odd: bits & 1 != 0,
                    out_odd: bits & 2 != 0,
                    val: bits & 4 != 0,
                    state: bits & 8 != 0,
                    two: bits & 16 != 0,
                    place,
                };
                if f.word().is_some() {
                    all.push(f);
                }
            }
        }
        all
    })
}

/// Per read of a `KECCAK` of `flags`, the bits (low limb first) its cell may hold.
fn read_masks(flags: KeccakFlags) -> [u128; verifier::layout::KECCAK_READ_CELLS] {
    std::array::from_fn(|c| {
        (0..16).fold(0u128, |mask, byte| {
            let mut reads = [[0u64; 2]; verifier::layout::KECCAK_READ_CELLS];
            reads[c][byte / 8] = 0xff << (8 * (byte % 8));
            if isa::keccak_input(flags, &reads).is_ok() {
                mask | 0xff << (8 * byte)
            } else {
                mask
            }
        })
    })
}

/// A random instruction, never run: any operands, valid flags.
pub fn garbage(src: &mut Source) -> Op {
    let o = |src: &mut Source| match src.below(4) {
        // Below `MAX_TOUCH`, or past every cell, which faults before it allocates.
        0 => src.below(super::MAX_TOUCH as usize) as u32,
        1 => u32::MAX - src.below(16) as u32,
        _ => src.below(64) as u32,
    };
    match src.below(6) {
        0 => Op::Xor {
            a: o(src),
            b: o(src),
            c: o(src),
        },
        1 => Op::Mul {
            a: o(src),
            b: o(src),
            c: o(src),
        },
        2 => Op::Set {
            o: o(src),
            k: src.f192().into(),
        },
        3 => Op::Deref {
            o1: o(src),
            o2: o(src),
            o3: o(src),
        },
        4 => Op::Jump {
            oc: o(src),
            od: o(src),
            of: o(src),
        },
        _ => Op::Keccak {
            m: std::array::from_fn(|_| o(src)),
            tail: o(src),
            b8: o(src),
            cap: o(src),
            out: o(src),
            x: [o(src), o(src)],
            flags: *src.pick(valid_flags()),
        },
    }
}
