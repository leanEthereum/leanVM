//! `isa-edge`: corner programs, each built from a few drawn sizes: the empty program, table rows at and either side of
//! a power of two, memory at a power of two and either side, bytecode at a power of two, `DEREF` past every cell the
//! run uses, links of unwritten cells, `KECCAK` rows of every flag word and rows writing their own input, and
//! programs that must fault without a panic: witnesses that do not fit, hints out of range, a halt in another frame.

use super::asm::{Frame, Prog, addr, valid_flags, word};
use super::random::ONE;
use super::{Case, STATIC_BASE, check, program};
use crate::honest::Witness;
use crate::{Ctx, Outcome, Severity, Source};
use isa::{BitsDest, KeccakFlags, Op, RHint};
use primitives::field::F192;
use std::collections::HashMap;

const CORNERS: &[&str] = &[
    "empty",
    "tables",
    "memory",
    "bytecode",
    "deref far",
    "links",
    "keccak flags",
    "keccak in place",
    "witness misfit",
    "hint out of range",
    "halt elsewhere",
];

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let which = src.below(CORNERS.len());
    ctx.note(CORNERS[which]);
    let case = match which {
        0 => empty(src),
        1 => tables(src, ctx),
        2 => memory(src, ctx),
        3 => bytecode(src, ctx),
        4 => deref_far(src),
        5 => links(src),
        6 => keccak_flags(src),
        7 => keccak_in_place(src),
        8 => witness_misfit(src, ctx),
        9 => hint_out_of_range(src, ctx),
        _ => halt_elsewhere(src),
    };
    let outcome = check(src, ctx, &case, "isa-edge");
    if which != 9 {
        return outcome;
    }
    // A hint's parameters out of range reach the executor only from a hand-built program: `lean_vm` exposes no
    // program, and the guest's are the compiler's, pinned by `guest/digests.txt`. So a panic there is Low.
    outcome.map_err(|f| {
        if f.key
            .starts_with("isa-edge: execute: panic at crates/prover/lean_vm_core/src/cpu/execute.rs")
        {
            f.with_severity(Severity::Low)
        } else {
            f
        }
    })
}

/// `ops`, then a `SET` of cell `pad` to `1` up to a power of two at least `2^min_log` long, then the halt slot.
fn padded(mut ops: Vec<Op>, pad: u32, min_log: usize) -> Vec<Op> {
    let len = (ops.len() + 1).next_power_of_two().max(1 << min_log);
    ops.resize(
        len,
        Op::Set {
            o: pad,
            k: F192::ONE.into(),
        },
    );
    ops
}

fn simple(
    ops: Vec<Op>,
    hints: HashMap<u32, Vec<RHint>>,
    main_frame: u32,
    public_input: [F192; 2],
    valid: bool,
) -> Case {
    Case {
        program: program(ops, hints, main_frame),
        witness: Vec::new(),
        public_input,
        valid,
    }
}

/// A size at or either side of `2^k`, `k` in `lo..=hi`.
fn near_pow2(src: &mut Source, lo: usize, hi: usize) -> usize {
    let k = src.range(lo, hi);
    ((1usize << k) + src.below(3)).saturating_sub(1)
}

/// No instruction runs: one slot, the halt, and any main frame.
fn empty(src: &mut Source) -> Case {
    let main_frame = match src.below(3) {
        0 => src.below(4) as u32,
        1 => near_pow2(src, 1, 16) as u32,
        _ => src.u32() % (1 << 20),
    };
    let len = 1 << src.below(3);
    let ops = vec![
        Op::Set {
            o: 0,
            k: F192::ONE.into()
        };
        len
    ];
    // With more than one slot, the first jumps to the halt slot.
    let mut ops = ops;
    if len > 1 {
        ops[0] = Op::Jump { oc: 0, od: 1, of: 0 };
    }
    let public_input = if len > 1 {
        [word(1), addr(len as u32 - 1)]
    } else {
        src.public_input()
    };
    // `JUMP` takes `fp` from cell 0 too: `g^0 = 1`.
    simple(ops, HashMap::new(), main_frame, public_input, true)
}

/// Each table's rows drawn among `0`, `1` and `2^k - 1 ..= 2^k + 1`: `SET`s of constants, `XOR`s, `MUL`s, `DEREF`
/// copies, untaken `JUMP`s and `KECCAK` rows of one input, and a padding table that takes the rest of the length.
fn tables(src: &mut Source, ctx: &Ctx) -> Case {
    let count = |src: &mut Source, max_log: usize| match src.below(4) {
        0 => 0,
        1 => 1,
        _ => near_pow2(src, 1, max_log),
    };
    let [xor, mul, deref, jump] = [(); 4].map(|_| count(src, 12));
    let keccak = if src.bool() {
        near_pow2(src, 8, 10)
    } else {
        count(src, 6)
    };
    let mut ops = Vec::new();
    // Cells: 2 = 1, 3 = 0, 4 = a word, 5.. the KECCAK input, then outputs and results.
    let set = |o: u32, v: F192| Op::Set { o, k: v.into() };
    ops.extend([set(2, F192::ONE), set(3, F192::ZERO), set(4, word(src.u64() | 1))]);
    let input = 5;
    for c in 0..17u32 {
        // The value slots, cells 13..17 of the run, hold zero.
        let v = if c >= 13 {
            F192::ZERO
        } else {
            F192::new(src.u64(), src.u64(), 0)
        };
        ops.push(set(input + c, v));
    }
    let out = input + 17;
    // Each flag word without `val` writes its own run of 13 cells: rows of one word write the same words.
    let words: Vec<KeccakFlags> = valid_flags().iter().copied().filter(|f| !f.val).collect();
    let results = out + 13 * words.len() as u32;
    for i in 0..xor as u32 {
        ops.push(Op::Xor {
            a: 4,
            b: 2,
            c: results + i,
        });
    }
    let r2 = results + xor as u32;
    for i in 0..mul as u32 {
        ops.push(Op::Mul { a: 4, b: 4, c: r2 + i });
    }
    let r3 = r2 + mul as u32;
    for i in 0..deref as u32 {
        ops.push(Op::Deref {
            o1: 2,
            o2: 4,
            o3: r3 + i,
        });
    }
    for _ in 0..jump {
        ops.push(Op::Jump { oc: 3, od: 4, of: 2 });
    }
    let mixed = src.bool();
    let fixed = src.below(words.len());
    for _ in 0..keccak {
        let w = if mixed { src.below(words.len()) } else { fixed };
        ops.push(Op::Keccak {
            m: [input, input + 1, input + 2, input + 3],
            tail: input + 4,
            b8: input + 8,
            cap: input + 9,
            out: out + 13 * w as u32,
            x: [input + 13, input + 15],
            flags: words[w],
        });
    }
    let main_frame = r3 + deref as u32 + 1;
    // The padding: one of the tables, each row as the last.
    let pad = match src.below(4) {
        0 => set(main_frame - 1, F192::ONE),
        1 => Op::Xor { a: 3, b: 2, c: 2 },
        2 => Op::Mul { a: 2, b: 2, c: 2 },
        _ => Op::Deref { o1: 2, o2: 2, o3: 2 },
    };
    let len = (ops.len() + 1).next_power_of_two();
    ops.resize(len, pad);
    ctx.note(format!("tables len 2^{}", len.trailing_zeros()));
    simple(ops, HashMap::new(), main_frame, src.public_input(), true)
}

/// A main frame of `2^k - 1 ..= 2^k + 1` cells, the last of which a `SET` writes, and a buffer that ends there too.
fn memory(src: &mut Source, ctx: &Ctx) -> Case {
    let cells = near_pow2(src, 1, 20).max(5) as u32;
    let k = cells.next_power_of_two().trailing_zeros();
    let mut ops = vec![Op::Set {
        o: 2,
        k: F192::ONE.into(),
    }];
    let mut hints = HashMap::new();
    let main_frame = if src.bool() {
        ops.push(Op::Set {
            o: cells - 1,
            k: word(7).into(),
        });
        cells
    } else {
        // The frame is small; a buffer reaches the size.
        let size = cells - 4;
        hints.insert(1, vec![RHint::Alloc { ptr: 3, size }]);
        ops.push(Op::Set {
            o: 4,
            k: word(size as u64 - 1).into(),
        });
        ops.push(Op::Deref {
            o1: 3,
            o2: size - 1,
            o3: 4,
        });
        5 + src.below(2) as u32
    };
    ctx.note(format!("memory 2^{k}"));
    simple(padded(ops, 2, 0), hints, main_frame, src.public_input(), true)
}

/// Bytecode of `2^k` slots: all of it run (one `SET` repeated), or jumped over.
fn bytecode(src: &mut Source, ctx: &Ctx) -> Case {
    let k = src.range(2, 17);
    ctx.note(format!("bytecode 2^{k}"));
    let run_all = src.bool();
    let ops = if run_all {
        padded(
            vec![Op::Set {
                o: 2,
                k: F192::ONE.into(),
            }],
            2,
            k,
        )
    } else {
        let mut ops = padded(
            vec![
                Op::Set {
                    o: 2,
                    k: F192::ONE.into(),
                },
                Op::Set {
                    o: 3,
                    k: addr((1 << k) - 1).into(),
                },
                Op::Jump { oc: 2, od: 3, of: 2 },
            ],
            2,
            k,
        );
        let n = ops.len();
        for op in &mut ops[3..n] {
            *op = super::asm::garbage(src);
        }
        ops
    };
    simple(ops, HashMap::new(), 4, src.public_input(), true)
}

/// A `DEREF` whose `o2` passes every cell the run uses: its pointer `g^(x - o2)` is no address, and it reaches cell
/// `x` through the product.
fn deref_far(src: &mut Source) -> Case {
    let o2 = match src.below(3) {
        0 => src.range(100, 1 << 16) as u32,
        1 => (1 << src.range(16, 29)) + src.below(3) as u32,
        _ => u32::MAX - src.below(4) as u32,
    };
    let x = src.below(6) as u32;
    let p = addr(x) * addr(o2).inv();
    let ops = vec![
        Op::Set {
            o: 2,
            k: F192::ONE.into(),
        },
        Op::Set {
            o: 3,
            k: word(9).into(),
        },
        Op::Set {
            o: 4,
            k: word(9).into(),
        },
        Op::Set {
            o: 5,
            k: word(5).into(),
        },
        Op::Set { o: 6, k: p.into() },
        Op::Deref {
            o1: 6,
            o2,
            o3: 7 + src.below(2) as u32,
        },
    ];
    simple(padded(ops, 2, 0), HashMap::new(), 10, src.public_input(), true)
}

/// Chains of `DEREF`s between unwritten cells, written at the end or never.
fn links(src: &mut Source) -> Case {
    let n = src.range(1, 40) as u32;
    let mut ops = vec![Op::Set {
        o: 2,
        k: F192::ONE.into(),
    }];
    let base = 8;
    // Cell `base + i` linked to `base + n + i` and, every other, to the next.
    for i in 0..n {
        let to = if src.bool() { base + n + i } else { base + (i + 1) % n };
        ops.push(Op::Deref {
            o1: 2,
            o2: base + i,
            o3: to,
        });
    }
    if src.bool() {
        let c = base + src.below(2 * n as usize) as u32;
        ops.push(Op::Set {
            o: c,
            k: word(src.u64()).into(),
        });
    }
    simple(
        padded(ops, 2, 0),
        HashMap::new(),
        base + 2 * n + 1,
        src.public_input(),
        true,
    )
}

/// A `KECCAK` row of every flag word, in a random order.
fn keccak_flags(src: &mut Source) -> Case {
    let mut prog = Prog::new(STATIC_BASE);
    let mut main = Frame::new(0, 3, ONE, STATIC_BASE);
    main.set_at(ONE, F192::ONE);
    let mut flags = valid_flags().to_vec();
    for i in (1..flags.len()).rev() {
        flags.swap(i, src.below(i + 1));
    }
    for f in flags {
        main.keccak_with(src, f);
    }
    let main_frame = main.next + 1;
    prog.flush(&mut main);
    let len = (prog.code.len() + 1).next_power_of_two();
    prog.finish(len, |_| Op::Set {
        o: ONE,
        k: F192::ONE.into(),
    });
    super::case(prog, main_frame, src.public_input(), true)
}

/// A `KECCAK` row whose output run overlaps its own input: a placed write into its `b8` cell, as
/// `identical_proofs.rs`'s row does, with the cell holding beforehand what the row writes.
fn keccak_in_place(src: &mut Source) -> Case {
    let a: [u64; 25] = std::array::from_fn(|_| src.u64());
    let mut h = a;
    keccak256::keccak_f(&mut h);
    let kept = src.u64();
    let mut cells: Vec<(u32, (u64, u64))> = (0..8)
        .map(|c| (2 + c, (a[2 * c as usize], a[2 * c as usize + 1])))
        .collect();
    cells.push((10, (a[16], h[0])));
    cells.push((11, (h[1], h[2] & 0xffff_ffff | kept << 32)));
    cells.extend((0..4).map(|k| (12 + k, (a[17 + 2 * k as usize], a[18 + 2 * k as usize]))));
    cells.extend((16..20).map(|c| (c, (0, 0))));
    let mut ops: Vec<Op> = cells
        .iter()
        .map(|&(o, (lo, hi))| Op::Set {
            o,
            k: F192::new(lo, hi, 0).into(),
        })
        .collect();
    ops.push(Op::Keccak {
        m: [2, 3, 4, 5],
        tail: 6,
        b8: 10,
        cap: 12,
        out: 10,
        x: [16, 18],
        flags: KeccakFlags {
            place: Some(8),
            ..KeccakFlags::default()
        },
    });
    ops.push(Op::Set {
        o: 21,
        k: F192::ONE.into(),
    });
    simple(padded(ops, 21, 0), HashMap::new(), 64, src.public_input(), true)
}

/// A witness stream missing, given twice, exhausted, or with an entry of the wrong length: a fault, never a panic.
fn witness_misfit(src: &mut Source, ctx: &Ctx) -> Case {
    let len = src.range(1, 4) as u32;
    let pops = src.range(1, 3);
    let mut ops = vec![Op::Set {
        o: 2,
        k: F192::ONE.into(),
    }];
    let mut hints: HashMap<u32, Vec<RHint>> = HashMap::new();
    for i in 0..pops {
        hints.entry(ops.len() as u32).or_default().push(RHint::WitnessStack {
            name: "w".into(),
            base: 8 + i as u32 * len,
            len,
        });
        ops.push(Op::Set {
            o: 3,
            k: F192::ONE.into(),
        });
    }
    let entry = || vec![word(1); len as usize];
    let (witness, what): (Witness, &str) = match src.below(5) {
        0 => (vec![], "missing"),
        1 => (
            vec![("w".into(), vec![entry(); pops]), ("w".into(), vec![entry(); pops])],
            "twice",
        ),
        2 => (vec![("w".into(), vec![entry(); pops - 1])], "exhausted"),
        3 => (
            vec![("w".into(), vec![vec![word(1); len as usize + 1]; pops])],
            "long entry",
        ),
        _ => (
            vec![("w".into(), vec![entry(); pops]), ("x".into(), vec![entry()])],
            "an extra stream",
        ),
    };
    ctx.note(format!("witness {what}"));
    Case {
        program: program(padded(ops, 3, 0), hints, 64),
        witness,
        public_input: src.public_input(),
        // A stream no hint pops is no fault.
        valid: what == "an extra stream",
    }
}

/// A computed hint with a size out of its range: a fault or a run, never a panic or a hang.
fn hint_out_of_range(src: &mut Source, ctx: &Ctx) -> Case {
    let big = |src: &mut Source| match src.below(3) {
        0 => src.range(129, 256) as u32,
        1 => u32::MAX - src.below(4) as u32,
        _ => src.below(1 << 12) as u32,
    };
    let hint = match src.below(7) {
        0 => RHint::BitDecompose {
            value: 4,
            bits: BitsDest::Stack(16),
            nbits: big(src),
        },
        1 => RHint::WindowsExp {
            value: 4,
            dest: BitsDest::Stack(16),
            at: src.below(4) as u32,
            start: big(src),
            width: src.range(1, 64) as u32,
            count: src.range(1, 8) as u32,
        },
        2 => RHint::FieldLimbs {
            value: 4,
            base: 16,
            len: *src.pick(&[0, 4, 5, u32::MAX]),
        },
        3 => RHint::Log2Ceil {
            bits: BitsDest::Stack(16),
            dst: 15,
            nbits: big(src),
            floor: src.u32(),
        },
        4 => RHint::DigitDecomposeExp {
            value: 5,
            dst: BitsDest::Stack(16),
            nbits: src.range(1, 24) as u32,
            ndigits: src.range(1, 8) as u32,
            digit_bits: big(src).min(1 << 10),
            start: src.u32(),
            start_cell: None,
        },
        5 => RHint::BitDecomposeExp {
            value: 4,
            bits: BitsDest::Stack(16),
            nbits: src.range(1, 40) as u32,
        },
        _ => RHint::AllocFrames {
            ptr: 15,
            // Past every cell, or below `MAX_TOUCH`: cell 5 holds `g^e` for `e` below `2^20`.
            size: if src.bool() {
                u32::MAX - src.below(4) as u32
            } else {
                src.below(1 << 6) as u32
            },
            end: 5,
            start_inverse: verifier::K(1),
            tail: if src.bool() {
                u32::MAX - src.below(4) as u32
            } else {
                src.below(1 << 10) as u32
            },
        },
    };
    ctx.note(format!(
        "hint {}",
        format!("{hint:?}").split([' ', '{']).next().unwrap_or("")
    ));
    let ops = vec![
        Op::Set {
            o: 2,
            k: F192::ONE.into(),
        },
        Op::Set {
            o: 4,
            k: F192::new(src.u64(), src.u64(), src.u64()).into(),
        },
        Op::Set {
            o: 5,
            k: addr(src.below(1 << 20) as u32).into(),
        },
        Op::Set {
            o: 3,
            k: F192::ONE.into(),
        },
    ];
    let hints = HashMap::from([(3, vec![hint])]);
    simple(padded(ops, 3, 0), hints, 512, src.public_input(), false)
}

/// The halt pc reached from a frame other than `main`'s: `HaltOutsideMain`.
fn halt_elsewhere(src: &mut Source) -> Case {
    let len = 1u32 << src.range(3, 6);
    let fp = src.range(1, 1000) as u32;
    let ops = vec![
        Op::Set {
            o: 2,
            k: F192::ONE.into(),
        },
        Op::Set {
            o: 3,
            k: addr(len - 1).into(),
        },
        Op::Set {
            o: 4,
            k: addr(fp).into(),
        },
        Op::Jump { oc: 2, od: 3, of: 4 },
    ];
    let mut ops = padded(ops, 2, len.trailing_zeros() as usize);
    ops[4..].iter_mut().for_each(|op| *op = super::asm::garbage(src));
    simple(ops, HashMap::new(), 1024, src.public_input(), false)
}
