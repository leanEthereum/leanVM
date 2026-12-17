//! Lower a fixed-shape verifier evaluation to the existing write-once ISA.
//! A run of consecutive cells is one allocation, so moving the run preserves
//! each instruction's implicit offsets.

use crate::field::E;
use isa::{CompiledProgram, KeccakFlags, Op, Program, RHint};
use std::cell::RefCell;
use std::collections::HashMap;
use verifier::E as Value;

#[derive(Default)]
pub struct Builder {
    pub rows: Vec<(Vec<RHint>, Op)>,
    pub pending: Vec<RHint>,
    pub sizes: [u64; 8],
    pub next: u32,
    pub runs: Vec<(u32, u32)>,
    pub literals: HashMap<Value, u32>,
    memo: HashMap<(bool, u32, u32), u32>,
}

thread_local! {
    static GUEST: RefCell<Builder> = RefCell::default();
}

pub fn with<T>(f: impl FnOnce(&mut Builder) -> T) -> T {
    GUEST.with_borrow_mut(f)
}

impl Builder {
    pub fn init(sizes: [u64; 8], input: [Value; 2]) {
        with(|b| {
            *b = Builder {
                next: 2,
                sizes,
                ..Builder::default()
            };
            for (i, k) in input.into_iter().enumerate() {
                b.emit(Op::Set { o: i as u32, k });
            }
            // The two slot cells are zero on every permutation.
            let zero = b.alloc(2);
            b.emit(Op::Set {
                o: zero,
                k: Value::ZERO,
            });
            b.emit(Op::Set {
                o: zero + 1,
                k: Value::ZERO,
            });
            b.literals.insert(Value::ZERO, zero);
            b.literal(Value::ONE);
        });
    }

    pub fn alloc(&mut self, len: usize) -> u32 {
        let base = self.next;
        self.next += len as u32;
        self.runs.push((base, len as u32));
        base
    }

    pub fn emit(&mut self, op: Op) {
        self.rows.push((std::mem::take(&mut self.pending), op));
    }

    pub fn literal(&mut self, k: Value) -> u32 {
        if let Some(&i) = self.literals.get(&k) {
            return i;
        }
        let o = self.alloc(1);
        self.emit(Op::Set { o, k });
        self.literals.insert(k, o);
        o
    }

    pub fn binary(&mut self, a: u32, b: u32, mul: bool) -> E {
        let key = (mul, a.min(b), a.max(b));
        if let Some(&c) = self.memo.get(&key) {
            return E::local(c);
        }
        let c = self.alloc(1);
        self.emit(if mul { Op::Mul { a, b, c } } else { Op::Xor { a, b, c } });
        self.memo.insert(key, c);
        E::local(c)
    }

    pub fn counts(&self) -> [usize; 6] {
        let mut n = [0; 6];
        for (_, op) in &self.rows {
            n[match op {
                Op::Xor { .. } => 0,
                Op::Mul { .. } => 1,
                Op::Set { .. } => 2,
                Op::Deref { .. } => 3,
                Op::Jump { .. } => 4,
                Op::Keccak { .. } => 5,
            }] += 1;
        }
        n
    }

    pub fn compact(mut self) -> Program {
        let len = (self.rows.len() + 2).next_power_of_two();
        let oc = self.literal(Value::ONE);
        let od = self.literal(Value::new(isa::g_pow(len as u32 - 1), 0, 0));
        self.emit(Op::Jump { oc, od, of: oc });
        let mut hints = HashMap::new();
        let mut prog = Vec::new();
        for (h, op) in self.rows {
            if !h.is_empty() {
                hints.insert(prog.len() as u32, h);
            }
            prog.push(op);
        }
        assert!(prog.len() < len);
        prog.resize(len, Op::Set { o: 0, k: Value::ZERO });
        CompiledProgram {
            prog,
            hints,
            main_frame: self.next,
            fn_ranges: vec![],
            src_lines: vec![],
        }
        .into()
    }
}

pub fn emit(op: Op) {
    with(|b| b.emit(op));
}
pub fn hint(h: RHint) {
    with(|b| b.pending.push(h));
}
pub fn alloc(n: usize) -> u32 {
    with(|b| b.alloc(n))
}

pub fn advice(name: &str, n: usize) -> Vec<E> {
    let base = alloc(n);
    hint(RHint::WitnessStack {
        name: name.into(),
        base,
        len: n as u32,
    });
    (0..n).map(|i| E::local(base + i as u32)).collect()
}

fn consecutive(words: &[E]) -> u32 {
    let first = words[0].at();
    if words.iter().enumerate().all(|(i, x)| x.at() == first + i as u32) {
        return first;
    }
    let base = alloc(words.len());
    for (i, &x) in words.iter().enumerate() {
        emit(Op::Mul {
            a: x.at(),
            b: E::ONE.at(),
            c: base + i as u32,
        });
    }
    base
}

pub fn perm(input: [E; 13]) -> [E; 13] {
    let out = alloc(13);
    emit(Op::Keccak {
        m: std::array::from_fn(|i| input[i].at()),
        tail: consecutive(&input[4..8]),
        b8: input[8].at(),
        cap: consecutive(&input[9..13]),
        out,
        x: [E::ZERO.at(); 2],
        flags: KeccakFlags {
            state: true,
            ..KeccakFlags::default()
        },
    });
    std::array::from_fn(|i| E::local(out + i as u32))
}
