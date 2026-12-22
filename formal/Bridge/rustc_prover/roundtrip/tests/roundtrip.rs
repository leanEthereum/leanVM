//! The shim's entries against `lean_vm_core::cpu` on every program of `crates/zkdsl_compiler/tests/programs`: the
//! flat input decodes to the program, hints and witness it encodes, `leanvm_prover_execute` writes `cpu::execute`'s
//! memory, step count and unconstrained reads, and `leanvm_prover_prove` writes `cpu::prove`'s proof, which verifies.
//! Then the statuses of malformed inputs, a small buffer and a failed run.

use isa::{BitsDest, CompiledProgram, DerefMode, Op, Program, RHint};
use lean_vm_core::cpu::{self, from_scalar};
use leanvm_prover_pin::{
    EXECUTION_HEADER_WORDS, HINT_WORDS, INSTRUCTION_WORDS, Input, Output, decode, hint, leanvm_prover_execute,
    leanvm_prover_prove, op, status,
};
use primitives::field::F192;
use std::collections::HashMap;
use zkdsl_compiler::{compile, parse, parse_const};

type Witness = Vec<(String, Vec<Vec<F192>>)>;

const RATE: usize = lean_vm_core::pcs::TEST_LOG_INV_RATE;

/// The input's areas, owned, from which [`Flat::input`] builds the [`Input`].
#[derive(Clone, Default)]
struct Flat {
    instructions: Vec<u64>,
    hints: Vec<u64>,
    arm_sizes: Vec<u64>,
    name_bytes: Vec<u8>,
    name_lengths: Vec<u64>,
    streams: Vec<u64>,
    entries: Vec<u64>,
    values: Vec<u64>,
    main_frame: u64,
    public_input: [u64; 6],
}

impl Flat {
    /// The encoding the shim documents.
    fn new(program: &CompiledProgram, witness: &Witness, public_input: [F192; 2]) -> Self {
        let mut f = Self {
            main_frame: program.main_frame.into(),
            ..Self::default()
        };
        let mut index: HashMap<String, u64> = HashMap::new();
        let mut name = |f: &mut Self, s: &str| -> u64 {
            *index.entry(s.to_string()).or_insert_with(|| {
                f.name_bytes.extend_from_slice(s.as_bytes());
                f.name_lengths.push(s.len() as u64);
                f.name_lengths.len() as u64 - 1
            })
        };
        for o in &program.prog {
            let mut rec = [0u64; INSTRUCTION_WORDS];
            let words: Vec<u64> = match *o {
                Op::Xor { a, b, c } => vec![op::XOR, a.into(), b.into(), c.into()],
                Op::Mul { a, b, c } => vec![op::MUL, a.into(), b.into(), c.into()],
                Op::Jump { oc, od, of } => vec![op::JUMP, oc.into(), od.into(), of.into()],
                Op::Set { o, k } => vec![op::SET, o.into(), k.c0, k.c1, k.c2],
                Op::Deref { o1, o2, o3, mode } => {
                    let m = match mode {
                        DerefMode::Cell => 0,
                        DerefMode::Pc => 1,
                        DerefMode::Fp => 2,
                    };
                    vec![op::DEREF, o1.into(), o2.into(), o3.into(), m]
                }
                Op::Keccak {
                    m,
                    tail,
                    b8,
                    cap,
                    out,
                    x,
                    flags,
                } => {
                    let mut w = vec![op::KECCAK];
                    w.extend([m[0], m[1], m[2], m[3], tail, b8, cap, out, x[0], x[1]].map(u64::from));
                    w.push(flags.word().unwrap());
                    w
                }
            };
            rec[..words.len()].copy_from_slice(&words);
            f.instructions.extend(rec);
        }
        let dest = |d: BitsDest| match d {
            BitsDest::Stack(o) => [0, o.into()],
            BitsDest::Heap(o) => [1, o.into()],
        };
        let mut pcs: Vec<_> = program.hints.iter().collect();
        pcs.sort_by_key(|(pc, _)| **pc);
        for (&pc, hs) in pcs {
            for h in hs {
                let (kind, payload): (u64, Vec<u64>) = match h {
                    RHint::FrameAddress { offset } => (hint::FRAME_ADDRESS, vec![(*offset).into()]),
                    RHint::AllocFrames {
                        ptr,
                        size,
                        end,
                        start_inverse,
                        tail,
                    } => (
                        hint::ALLOC_FRAMES,
                        vec![
                            (*ptr).into(),
                            (*size).into(),
                            (*end).into(),
                            start_inverse.0,
                            (*tail).into(),
                        ],
                    ),
                    RHint::Alloc { ptr, size } => (hint::ALLOC, vec![(*ptr).into(), (*size).into()]),
                    RHint::AllocDyn { ptr, size } => (hint::ALLOC_DYN, vec![(*ptr).into(), (*size).into()]),
                    RHint::AllocArm { ptr, sel, sizes } => {
                        f.arm_sizes.extend(sizes.iter().map(|&s| u64::from(s)));
                        (hint::ALLOC_ARM, vec![(*ptr).into(), (*sel).into(), sizes.len() as u64])
                    }
                    RHint::CellAddress { ptr, cell } => (hint::CELL_ADDRESS, vec![(*ptr).into(), (*cell).into()]),
                    RHint::WitnessStack { name: n, base, len } => (
                        hint::WITNESS_STACK,
                        vec![name(&mut f, n), (*base).into(), (*len).into()],
                    ),
                    RHint::WitnessHeap { name: n, ptr, lo, len } => (
                        hint::WITNESS_HEAP,
                        vec![name(&mut f, n), (*ptr).into(), (*lo).into(), (*len).into()],
                    ),
                    RHint::Log2Ceil {
                        bits,
                        dst,
                        nbits,
                        floor,
                    } => {
                        let mut w = dest(*bits).to_vec();
                        w.extend([*dst, *nbits, *floor].map(u64::from));
                        (hint::LOG2_CEIL, w)
                    }
                    RHint::BitDecompose { value, bits, nbits } | RHint::BitDecomposeExp { value, bits, nbits } => {
                        let kind = if matches!(h, RHint::BitDecompose { .. }) {
                            hint::BIT_DECOMPOSE
                        } else {
                            hint::BIT_DECOMPOSE_EXP
                        };
                        let [k, o] = dest(*bits);
                        (kind, vec![(*value).into(), k, o, (*nbits).into()])
                    }
                    RHint::DigitDecomposeExp {
                        value,
                        dst,
                        nbits,
                        ndigits,
                        digit_bits,
                        start,
                        start_cell,
                    } => {
                        let [k, o] = dest(*dst);
                        let (t, c) = start_cell.map_or((0, 0), |c| (1, c.into()));
                        let w = [*nbits, *ndigits, *digit_bits, *start].map(u64::from);
                        let mut v = vec![(*value).into(), k, o];
                        v.extend(w);
                        v.extend([t, c]);
                        (hint::DIGIT_DECOMPOSE_EXP, v)
                    }
                    RHint::WindowsExp {
                        value,
                        dest: d,
                        at,
                        start,
                        width,
                        count,
                    } => {
                        let [k, o] = dest(*d);
                        let mut v = vec![(*value).into(), k, o];
                        v.extend([*at, *start, *width, *count].map(u64::from));
                        (hint::WINDOWS_EXP, v)
                    }
                    RHint::FieldLimbs { value, base, len } => {
                        (hint::FIELD_LIMBS, vec![(*value).into(), (*base).into(), (*len).into()])
                    }
                    RHint::Inverse { value, dst } => (hint::INVERSE, vec![(*value).into(), (*dst).into()]),
                    RHint::Print { label, cell } => (hint::PRINT, vec![name(&mut f, label), (*cell).into()]),
                };
                let mut rec = [0u64; HINT_WORDS];
                rec[0] = pc.into();
                rec[1] = kind;
                rec[2..2 + payload.len()].copy_from_slice(&payload);
                f.hints.extend(rec);
            }
        }
        for (n, entries) in witness {
            let i = name(&mut f, n);
            f.streams.extend([i, entries.len() as u64]);
            for e in entries {
                f.entries.push(e.len() as u64);
                f.values.extend(e.iter().flat_map(|w| w.to_limbs()));
            }
        }
        let [a, b] = public_input;
        f.public_input = [a.c0, a.c1, a.c2, b.c0, b.c1, b.c2];
        f
    }

    fn input(&self, log_inv_rate: usize) -> Input {
        let area = |v: &[u64], size: usize| (v.as_ptr() as u64, (v.len() / size) as u64);
        let (instructions, instruction_count) = area(&self.instructions, INSTRUCTION_WORDS);
        let (hints, hint_count) = area(&self.hints, HINT_WORDS);
        let (arm_sizes, arm_size_count) = area(&self.arm_sizes, 1);
        let (name_lengths, name_count) = area(&self.name_lengths, 1);
        let (streams, stream_count) = area(&self.streams, 2);
        let (entries, entry_count) = area(&self.entries, 1);
        let (values, value_count) = area(&self.values, 3);
        Input {
            instructions,
            instruction_count,
            hints,
            hint_count,
            arm_sizes,
            arm_size_count,
            name_bytes: self.name_bytes.as_ptr() as u64,
            name_byte_count: self.name_bytes.len() as u64,
            name_lengths,
            name_count,
            streams,
            stream_count,
            entries,
            entry_count,
            values,
            value_count,
            main_frame: self.main_frame,
            public_input: self.public_input,
            log_inv_rate: log_inv_rate as u64,
        }
    }
}

/// `leanvm_prover_prove`: the status, the output and the proof's bytes written.
fn prove(flat: &Flat, rate: usize, capacity: usize) -> (u32, Output, Vec<u8>) {
    let input = flat.input(rate);
    let mut buf = vec![0u8; capacity];
    let mut out = Output {
        buffer: buf.as_mut_ptr() as u64,
        capacity: capacity as u64,
        length: 7,
        fault_pc: 7,
    };
    // SAFETY: the input's areas live in `flat`, the buffer in `buf`.
    let s = unsafe { leanvm_prover_prove(&input, &mut out) };
    buf.truncate(if s == status::OK { out.length as usize } else { 0 });
    (s, out, buf)
}

/// `leanvm_prover_execute`: the status, the output and the words written.
fn execute(flat: &Flat, capacity: usize) -> (u32, Output, Vec<u64>) {
    let input = flat.input(0);
    let mut buf = vec![0u64; capacity];
    let mut out = Output {
        buffer: buf.as_mut_ptr() as u64,
        capacity: capacity as u64,
        length: 7,
        fault_pc: 7,
    };
    // SAFETY: the input's areas live in `flat`, the buffer in `buf`.
    let s = unsafe { leanvm_prover_execute(&input, &mut out) };
    buf.truncate(if s == status::OK { out.length as usize } else { 0 });
    (s, out, buf)
}

/// A program's `# public_input:` and `# witness` annotations (`crates/zkdsl_compiler/tests/suite/py_source.rs`).
fn annotations(src: &str) -> ([F192; 2], Witness) {
    let elt = |s: &str| from_scalar(parse_const(s).unwrap());
    let pi = src
        .lines()
        .find_map(|l| l.trim().strip_prefix("# public_input:"))
        .map_or([F192::ZERO; 2], |r| {
            let (a, b) = r.split_once(',').unwrap();
            [elt(a), elt(b)]
        });
    let mut w: Witness = Vec::new();
    for rest in src.lines().filter_map(|l| l.trim().strip_prefix("# witness ")) {
        let (name, vals) = rest.split_once(':').unwrap();
        let entry = vals.split(',').map(elt).collect();
        match w.iter_mut().find(|(s, _)| s == name.trim()) {
            Some((_, es)) => es.push(entry),
            None => w.push((name.trim().to_string(), vec![entry])),
        }
    }
    (pi, w)
}

/// The compiler's test programs, by name, with their public input and witness.
fn programs() -> Vec<(String, CompiledProgram, [F192; 2], Witness)> {
    let dir = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../crates/zkdsl_compiler/tests/programs"
    );
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "py"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty());
    paths
        .into_iter()
        .map(|p| {
            let src = std::fs::read_to_string(&p).unwrap();
            let (pi, w) = annotations(&src);
            (
                p.file_name().unwrap().to_string_lossy().into_owned(),
                compile(&parse(&src).unwrap()),
                pi,
                w,
            )
        })
        .collect()
}

/// A program's instructions and hints by `pc`, as text, for comparison.
fn shape(p: &CompiledProgram) -> String {
    let mut hints: Vec<_> = p.hints.iter().filter(|(_, hs)| !hs.is_empty()).collect();
    hints.sort_by_key(|(pc, _)| **pc);
    format!("{:?} {hints:?} {}", p.prog, p.main_frame)
}

#[test]
fn the_entries_match_the_prover() {
    let mut hint_kinds = std::collections::BTreeSet::new();
    for (name, compiled, pi, witness) in programs() {
        let flat = Flat::new(&compiled, &witness, pi);
        hint_kinds.extend(flat.hints.iter().skip(1).step_by(HINT_WORDS).copied());

        // SAFETY: the input's areas live in `flat`.
        let d = unsafe { decode(&flat.input(RATE)) }.unwrap_or_else(|s| panic!("{name}: decode: {s}"));
        assert_eq!(shape(&d.program), shape(&compiled), "{name}: program");
        assert_eq!(format!("{:?}", d.witness), format!("{witness:?}"), "{name}: witness");
        assert_eq!(d.public_input, pi, "{name}: public input");

        let program = Program::from(compiled);
        let exec = cpu::execute(&program, &witness, pi).unwrap();
        let (s, out, words) = execute(&flat, 1 << 24);
        assert_eq!(s, status::OK, "{name}: execute");
        let cells = exec.mem.len();
        assert_eq!(
            words[..EXECUTION_HEADER_WORDS],
            [exec.cycles as u64, cells as u64, 0],
            "{name}: header"
        );
        let mem = &words[EXECUTION_HEADER_WORDS..];
        assert_eq!(mem.len(), 3 * cells, "{name}: length");
        for i in 0..cells {
            assert_eq!(mem[3 * i..3 * i + 3], exec.mem.word(i).to_limbs(), "{name}: cell {i}");
        }
        assert_eq!(out.fault_pc, 0);

        let (want, _) = cpu::prove(&program, &witness, pi, RATE).unwrap();
        let (s, out, proof) = prove(&flat, RATE, 1 << 24);
        assert_eq!(s, status::OK, "{name}: prove");
        assert_eq!(out.length as usize, want.len(), "{name}: proof length");
        assert!(proof == want, "{name}: the proof differs from cpu::prove's");
        cpu::verify(&program, &pi, &proof).unwrap_or_else(|e| panic!("{name}: verify: {e:?}"));
        println!(
            "{name}: {} steps, {} cells, {} proof bytes",
            exec.cycles,
            cells,
            proof.len()
        );
    }
    println!("hint kinds exercised: {hint_kinds:?}");
}

/// Every hint kind and every `KECCAK` write mode decode to what they encode, the programs above lacking some.
#[test]
fn every_kind_decodes() {
    use isa::KeccakFlags;
    let keccak = |flags| Op::Keccak {
        m: [1, 2, 3, 4],
        tail: 5,
        b8: 6,
        cap: 7,
        out: 8,
        x: [9, 10],
        flags,
    };
    let base = KeccakFlags::default();
    let prog = vec![
        keccak(KeccakFlags {
            state: true,
            out_odd: true,
            in_odd: true,
            ..base
        }),
        keccak(KeccakFlags {
            two: true,
            val: true,
            ..base
        }),
        keccak(KeccakFlags {
            place: Some(14),
            ..base
        }),
        Op::Set {
            o: 3,
            k: verifier::E {
                c0: 1,
                c1: u64::MAX,
                c2: 5,
            },
        },
        Op::Deref {
            o1: 1,
            o2: u32::MAX,
            o3: 3,
            mode: DerefMode::Fp,
        },
        Op::Deref {
            o1: 1,
            o2: 2,
            o3: 3,
            mode: DerefMode::Pc,
        },
        Op::Mul { a: 1, b: 2, c: 3 },
        Op::Jump { oc: 1, od: 2, of: 3 },
    ];
    let (s, h) = (BitsDest::Stack(4), BitsDest::Heap(u32::MAX));
    let hints = HashMap::from([
        (
            0,
            vec![
                RHint::Log2Ceil {
                    bits: s,
                    dst: 1,
                    nbits: 2,
                    floor: 3,
                },
                RHint::BitDecompose {
                    value: 1,
                    bits: h,
                    nbits: 192,
                },
                RHint::BitDecomposeExp {
                    value: 1,
                    bits: s,
                    nbits: 64,
                },
            ],
        ),
        (
            3,
            vec![
                RHint::DigitDecomposeExp {
                    value: 1,
                    dst: h,
                    nbits: 2,
                    ndigits: 3,
                    digit_bits: 4,
                    start: 5,
                    start_cell: None,
                },
                RHint::DigitDecomposeExp {
                    value: 1,
                    dst: s,
                    nbits: 2,
                    ndigits: 3,
                    digit_bits: 4,
                    start: 5,
                    start_cell: Some(0),
                },
                RHint::WindowsExp {
                    value: 1,
                    dest: h,
                    at: 2,
                    start: 3,
                    width: 4,
                    count: 5,
                },
                RHint::FieldLimbs {
                    value: 1,
                    base: 2,
                    len: 3,
                },
                RHint::Inverse { value: 1, dst: 2 },
                RHint::Print {
                    label: "ünïcode".into(),
                    cell: 7,
                },
                RHint::AllocArm {
                    ptr: 1,
                    sel: 2,
                    sizes: vec![],
                },
                RHint::AllocArm {
                    ptr: 1,
                    sel: 2,
                    sizes: vec![3, u32::MAX],
                },
                RHint::AllocFrames {
                    ptr: 1,
                    size: 2,
                    end: 3,
                    start_inverse: verifier::K(u64::MAX),
                    tail: 4,
                },
            ],
        ),
        (
            7,
            vec![RHint::WitnessHeap {
                name: "".into(),
                ptr: 1,
                lo: 2,
                len: 3,
            }],
        ),
    ]);
    let compiled = CompiledProgram {
        prog,
        hints,
        main_frame: u32::MAX,
        fn_ranges: vec![],
        src_lines: vec![],
    };
    let witness: Witness = vec![
        ("".into(), vec![vec![], vec![F192::new(1, 2, 3)]]),
        ("ünïcode".into(), vec![]),
    ];
    let pi = [F192::new(4, 5, 6), F192::new(u64::MAX, 0, 1)];
    let flat = Flat::new(&compiled, &witness, pi);
    // SAFETY: the input's areas live in `flat`.
    let d = unsafe { decode(&flat.input(RATE)) }.unwrap();
    assert_eq!(shape(&d.program), shape(&compiled));
    assert_eq!(format!("{:?}", d.witness), format!("{witness:?}"));
    assert_eq!(d.public_input, pi);

    // Shapes the executor would panic on, and a hint out of `pc` order.
    let refuse = |h: RHint| {
        let mut c = compiled.clone();
        c.hints.insert(5, vec![h]);
        let f = Flat::new(&c, &witness, pi);
        // SAFETY: as above.
        unsafe { decode(&f.input(RATE)) }.err()
    };
    assert_eq!(
        refuse(RHint::BitDecompose {
            value: 1,
            bits: s,
            nbits: 193
        }),
        Some(status::BAD_INPUT)
    );
    let windows = RHint::WindowsExp {
        value: 1,
        dest: s,
        at: 0,
        start: 1,
        width: 64,
        count: 3,
    };
    assert_eq!(refuse(windows), Some(status::BAD_INPUT));
    assert_eq!(
        refuse(RHint::FieldLimbs {
            value: 1,
            base: 2,
            len: 0
        }),
        Some(status::BAD_INPUT)
    );
    assert_eq!(
        refuse(RHint::FieldLimbs {
            value: 1,
            base: 2,
            len: 4
        }),
        Some(status::BAD_INPUT)
    );
    let mut f = flat.clone();
    f.hints[0] = 4;
    // SAFETY: as above.
    assert_eq!(unsafe { decode(&f.input(RATE)) }.err(), Some(status::BAD_INPUT));
}

#[test]
fn bad_inputs_have_statuses() {
    let (_, compiled, pi, witness) = programs().into_iter().find(|(n, ..)| n == "hint.py").expect("hint.py");
    let flat = Flat::new(&compiled, &witness, pi);

    // A small buffer: the size needed, then the proof in a buffer of that size.
    let (s, out, _) = prove(&flat, RATE, 0);
    assert_eq!(s, status::BUFFER_TOO_SMALL);
    let (s, _, proof) = prove(&flat, RATE, out.length as usize);
    assert_eq!((s, proof.len() as u64), (status::OK, out.length));
    let (s, out, _) = execute(&flat, 2);
    assert_eq!(s, status::BUFFER_TOO_SMALL);
    assert_eq!(execute(&flat, out.length as usize).0, status::OK);

    assert_eq!(prove(&flat, 9, 1 << 20).0, status::INVALID_RATE);

    // No witness: the first pop faults, at its `pc`.
    let bare = Flat::new(&compiled, &Vec::new(), pi);
    let (s, out, _) = execute(&bare, 1 << 20);
    assert_eq!(s, status::FAULT_WITNESS);
    let pop = compiled
        .hints
        .iter()
        .filter(|(_, hs)| {
            hs.iter()
                .any(|h| matches!(h, RHint::WitnessStack { .. } | RHint::WitnessHeap { .. }))
        })
        .map(|(pc, _)| u64::from(*pc))
        .min();
    assert_eq!(Some(out.fault_pc), pop);
    assert_eq!(prove(&bare, RATE, 1 << 20).0, status::FAULT_WITNESS);

    // A wrong public input: the program's assert fails.
    let mut wrong = flat.clone();
    wrong.public_input[0] ^= 1;
    assert_eq!(execute(&wrong, 1 << 20).0, status::FAULT_CONFLICT);

    let bad = |edit: &dyn Fn(&mut Flat)| {
        let mut f = flat.clone();
        edit(&mut f);
        (execute(&f, 1 << 20).0, prove(&f, RATE, 1 << 20).0)
    };
    let malformed = (status::BAD_INPUT, status::BAD_INPUT);
    assert_eq!(bad(&|f| f.instructions[0] = 6), malformed, "an unknown tag");
    assert_eq!(
        bad(&|f| f.instructions[INSTRUCTION_WORDS - 1] = 1),
        malformed,
        "a nonzero unused word"
    );
    assert_eq!(
        bad(&|f| f.instructions[1] = 1 << 32),
        malformed,
        "an offset past 32 bits"
    );
    assert_eq!(bad(&|f| f.hints[0] = 1 << 40), malformed, "a hint past the program");
    assert_eq!(bad(&|f| f.hints[1] = 16), malformed, "an unknown hint");
    assert_eq!(bad(&|f| f.name_lengths[0] += 1), malformed, "names past their bytes");
    assert_eq!(bad(&|f| f.name_bytes[0] = 0xff), malformed, "a name not UTF-8");
    assert_eq!(bad(&|f| f.values.extend([0; 3])), malformed, "a value no entry holds");
    assert_eq!(bad(&|f| f.main_frame = 1 << 32), malformed, "a frame past 32 bits");
    assert_eq!(
        bad(&|f| f.instructions.truncate(f.instructions.len() - INSTRUCTION_WORDS)),
        (status::BAD_PROGRAM, status::BAD_PROGRAM),
        "a program not a power of two long"
    );

    // A misaligned pointer and a count of 2^32.
    let mut input = flat.input(RATE);
    input.instructions += 4;
    let mut out = Output {
        buffer: 0,
        capacity: 0,
        length: 0,
        fault_pc: 0,
    };
    // SAFETY: the shim rejects the input before it reads an area.
    assert_eq!(unsafe { leanvm_prover_execute(&input, &mut out) }, status::BAD_INPUT);
    let mut input = flat.input(RATE);
    input.value_count = 1 << 32;
    // SAFETY: as above.
    assert_eq!(unsafe { leanvm_prover_prove(&input, &mut out) }, status::BAD_INPUT);
}
