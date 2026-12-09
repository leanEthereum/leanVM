//! The stable prover and the experimental one, in every CPU tier this machine runs, give the same proof of the same
//! statement, byte for byte: three leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and
//! blobs, with enough signatures of each that experimental runs both signature loops as parallel segments), a recursion
//! node over them, at the four rates, and a second-level node over that node, a leaf and a raw signature; the same
//! refusal of a forged signature the native pre-check misses; every compiler test program, or the same refusal; a
//! hand-assembled `DEREF` past the cells its run used; the same refusal of a `KECCAK` token's misuse; and the same
//! proof or the same fault of hand-assembled `KECCAK` rows.
//! Both trees' thread pools live in this one process, and libtest may run the tests at once: both pools can then be
//! busy together, and either can take dispatches from several tests, which its dispatch lock serializes.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use experimental_dispatch::{__tiers_here, __with_tier, ExperimentalProver};
use isa::{CompiledProgram, DerefMode, KeccakFlags, Op, Program, Prover, RHint};
use stable_lean_vm_core::StableProver;
use verifier::E;

/// The proofs `P` gives, the three leaves', the node's and the second-level node's, then why it refuses a
/// forged signature.
fn proofs<P: Prover>() -> ([Vec<u8>; 5], Option<AggregateError>) {
    P::init();
    let aggregate = |children: &[(AggregateClaims, AggregateProof)], xmss, sphincs, blobs, rate| {
        aggregation::aggregate::<P>(children, xmss, sphincs, blobs, OutputClaims::All, rate).map(|(c, p, _)| (c, p))
    };
    let symbols: Vec<u128> = (0..2 * lean_da::BLOB_SYMBOLS as u128)
        .map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .collect();
    let blobs = lean_da::BlobMatrix::build(symbols.as_chunks().0).unwrap();
    let (xmss, sphincs) = (
        signers_cache::get_signers::<P>(23),
        signers_cache::get_lean_sphincs_signers::<P>(20),
    );
    let left = aggregate(&[], xmss[..3].to_vec(), vec![], Some(&blobs), 1).unwrap();
    let right = aggregate(&[], vec![], sphincs[..1].to_vec(), None, 2).unwrap();
    let mixed = aggregate(&[], xmss[3..22].to_vec(), sphincs[1..].to_vec(), Some(&blobs), 3).unwrap();
    let children = [left.clone(), right.clone(), mixed.clone()];
    let node = aggregate(&children, vec![], vec![], None, 4).unwrap();
    // The node's carried deferred claim is at a non-zero point, unlike a leaf's.
    let children = [node.clone(), right.clone()];
    let top = aggregate(&children, xmss[22..].to_vec(), vec![], None, 1).unwrap();
    // A leanXMSS signature with its last path node changed: the native pre-check passes, the guest fails.
    let (pk, message, signature) = &xmss[0];
    let mut bytes = signature.to_bytes();
    bytes[lean_xmss::SIG_SIZE - 1] ^= 1;
    let forged = vec![(*pk, *message, lean_xmss::LeanXmssSignature::from_bytes(&bytes))];
    let refusal = aggregate(&[], forged, vec![], None, 1).err();
    (
        [left, right, mixed, node, top].map(|(_, proof)| proof.to_bytes()),
        refusal,
    )
}

#[test]
fn stable_and_experimental_proofs_are_identical() {
    let (stable, stable_refusal) = proofs::<StableProver>();
    assert_eq!(stable_refusal, Some(AggregateError::ProvingFailed));
    for tier in __tiers_here() {
        let (experimental, experimental_refusal) = __with_tier(tier, proofs::<ExperimentalProver>);
        for (name, (e, s)) in ["left leaf", "right leaf", "mixed leaf", "node", "second-level node"]
            .iter()
            .zip(experimental.iter().zip(&stable))
        {
            assert!(
                e == s,
                "{tier:?}: the {name}'s proofs differ ({} and {} bytes)",
                e.len(),
                s.len()
            );
        }
        assert_eq!(experimental_refusal, stable_refusal, "{tier:?}");
    }
}

/// `program`'s proof at rate `2^-log_inv_rate` on `public_input`, or why there is none.
fn prove<P: Prover>(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    log_inv_rate: usize,
) -> Result<Vec<u8>, String> {
    P::init();
    P::prove(program, witness, public_input, log_inv_rate).map(|(proof, _)| proof)
}

/// The compiler suite runs on stable alone; this runs its programs, with their annotated inputs (`# public_input:`,
/// `# witness name:`) and with a wrong public input, through experimental's interpreter and hints too, at every rate.
#[test]
fn compiler_programs_prove_identically() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/../crates/zkdsl_compiler/tests/programs");
    let mut paths: Vec<_> = std::fs::read_dir(dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.retain(|path| path.extension().is_some_and(|ext| ext == "py"));
    paths.sort();
    assert!(!paths.is_empty());
    let constants = |values: &str| -> Vec<E> {
        values
            .split(',')
            .map(|v| zkdsl_compiler::parse_const(v).unwrap())
            .collect()
    };
    for path in paths {
        let src = std::fs::read_to_string(&path).unwrap();
        let program = Program::from(zkdsl_compiler::compile(&zkdsl_compiler::parse(&src).unwrap()));
        let annotation = |tag: &'static str| src.lines().filter_map(move |line| line.trim().strip_prefix(tag));
        let public_input = annotation("# public_input:")
            .next()
            .map_or([E::new(0, 0); 2], |v| constants(v).try_into().unwrap());
        // Each line is the next entry of its stream.
        let mut witness: Vec<(String, Vec<Vec<E>>)> = Vec::new();
        for (name, values) in annotation("# witness ").map(|rest| rest.split_once(':').unwrap()) {
            match witness.iter_mut().find(|(stream, _)| stream == name.trim()) {
                Some((_, entries)) => entries.push(constants(values)),
                None => witness.push((name.trim().to_string(), vec![constants(values)])),
            }
        }
        let wrong = [public_input[0] + E::new(1, 0), public_input[1]];
        let runs = (1..=4).map(|rate| (public_input, rate)).chain([(wrong, 1)]);
        for (input, rate) in runs {
            let annotated = input == public_input;
            let stable = prove::<StableProver>(&program, input, &witness, rate);
            for tier in __tiers_here() {
                let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, input, &witness, rate));
                let path = path.display();
                assert!(
                    experimental == stable,
                    "{tier:?}: {path} at rate {rate}: the provers disagree"
                );
            }
            assert!(!annotated || stable.is_ok(), "{}: {:?}", path.display(), stable.err());
        }
    }
}

/// A `DEREF` whose `o2` exceeds every cell the run used: its pointer `g^-o2` is no address, so it reads the cell at the
/// product, `g^0`. Both provers prove it, and the proof verifies.
#[test]
fn deref_offset_past_the_used_cells_proves_identically() {
    let o2 = 100_000;
    let set = Op::Set {
        o: 2,
        k: E::new(isa::g_pow(o2), 0).inv(),
    };
    let deref = Op::Deref {
        o1: 2,
        o2,
        o3: 3,
        mode: DerefMode::Cell,
    };
    let program = Program::from(CompiledProgram {
        prog: vec![set, deref, set, set],
        hints: Default::default(),
        main_frame: 4,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    });
    let public_input = [E::new(7, 0), E::new(9, 0)];
    let stable = prove::<StableProver>(&program, public_input, &[], 1);
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
    verifier::verify_execution(program.bytecode(), &statement, stable.as_ref().unwrap()).unwrap();
    for tier in __tiers_here() {
        let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, public_input, &[], 1));
        assert!(experimental == stable, "{tier:?}: the provers disagree");
    }
}

/// A `KECCAK` token is only copied or continued: a token written to a written cell, or used as data, is refused, by
/// both provers alike.
#[test]
fn token_misuse_is_refused_identically() {
    let first = "st = StackBuf(3)\n    keccak_cells([1, 2], st, final=0)";
    let cases = [
        ("keccak_cells([1, 2], st, final=0)", "no token goes there"),
        ("d = StackBuf(2)\n    keccak([st[2], 0], [0, 0], d)", "used as data"),
        ("y = StackBuf(1)\n    y[0] = st[2] + 1", "used as data"),
        ("y = StackBuf(1)\n    y[0] = st[2] * GEN", "used as data"),
        ("p = GEN ** 0\n    p[1] = st[2]", "used as data"),
    ];
    let public_input = [E::new(0, 0); 2];
    for (misuse, fault) in cases {
        let src = format!("def main():\n    {first}\n    {misuse}\n    return\n");
        let program = Program::from(zkdsl_compiler::compile(&zkdsl_compiler::parse(&src).unwrap()));
        let stable = prove::<StableProver>(&program, public_input, &[], 1);
        assert!(
            stable.as_ref().is_err_and(|e| e.contains(fault)),
            "{misuse}: {:?}",
            stable.map(drop)
        );
        for tier in __tiers_here() {
            let experimental = __with_tier(tier, || prove::<ExperimentalProver>(&program, public_input, &[], 1));
            assert!(experimental == stable, "{tier:?}: {misuse}: the provers disagree");
        }
    }
}

/// A program of one `KECCAK` with `flags` at pc 8 reading cells `m`, 8, 9 and 10 and writing from cell 11, after `SET`s
/// of cells 3 to 10 (cell 3 to `cell3`), its hints at pc 8 `hints`.
fn keccak_program(
    m: [u32; 6],
    flags: KeccakFlags,
    cell3: E,
    hints: Vec<RHint>,
) -> Result<Program, verifier::VerifierError> {
    let mut prog: Vec<Op> = (3..11)
        .map(|o| Op::Set {
            o,
            k: if o == 3 { cell3 } else { E::new(u64::from(o), 0) },
        })
        .collect();
    let (run, b8, tok, out, imm) = (8, 10, 0, 11, 0);
    prog.push(Op::Keccak {
        m,
        run,
        b8,
        tok,
        out,
        imm,
        flags,
    });
    while prog.len() < 16 {
        prog.push(Op::Set {
            o: 4 + prog.len() as u32,
            k: E::new(1, 0),
        });
    }
    Program::new(CompiledProgram {
        prog,
        hints: [(8, hints)].into(),
        main_frame: 32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    })
}

/// A `KECCAK` row both provers run alike: a message digest, which reads no port 0, so its address may lie past any
/// memory, proves and verifies; one with a set bit its form pins, with no hinted value, or with a hinted value that
/// sets bits past its 18 bytes faults, with the same text. A `KECCAK` whose flag word no verifier accepts, the key
/// pair word with the odd layout's continuation, is no program.
#[test]
fn keccak_rows_run_identically() {
    let dig = KeccakFlags {
        dig: true,
        w0: true,
        ..Default::default()
    };
    let m = [1 << 31, 3, 4, 5, 6, 7];
    let hint = || vec![RHint::KeccakFree { name: "v".into() }];
    let entry = |tail: E| vec![("v".to_string(), vec![vec![E::new(1, 2), tail]])];
    let cases = [
        (E::new(1 << 16, 5), hint(), entry(E::new(3, 0)), None),
        (
            E::new(1, 5),
            hint(),
            entry(E::new(3, 0)),
            Some("KECCAK: cell 3 holds bits its form pins otherwise"),
        ),
        (
            E::new(1 << 16, 5),
            vec![],
            vec![],
            Some("a KECCAK with no hinted value"),
        ),
        (
            E::new(1 << 16, 5),
            hint(),
            entry(E::new(1 << 16, 0)),
            Some("sets a bit past its 18 bytes"),
        ),
        (
            E::new(1 << 16, 5),
            hint(),
            entry(E::new(3, 1)),
            Some("sets a bit past its 18 bytes"),
        ),
    ];
    let public_input = [E::new(7, 0), E::new(9, 0)];
    for (cell3, hints, witness, fault) in cases {
        let program = keccak_program(m, dig, cell3, hints).unwrap();
        let stable = prove::<StableProver>(&program, public_input, &witness, 1);
        match fault {
            None => {
                let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
                verifier::verify_execution(program.bytecode(), &statement, stable.as_ref().unwrap()).unwrap();
            }
            Some(fault) => assert!(
                stable.as_ref().is_err_and(|e| e.contains(fault)),
                "{fault}: {:?}",
                stable.as_ref().map(Vec::len)
            ),
        }
        for tier in __tiers_here() {
            let experimental = __with_tier(tier, || {
                prove::<ExperimentalProver>(&program, public_input, &witness, 1)
            });
            assert!(experimental == stable, "{tier:?}: {fault:?}: the provers disagree");
        }
    }
    let kp_cont = KeccakFlags {
        in_odd: true,
        cont: true,
        kp: true,
        ..Default::default()
    };
    assert_eq!(kp_cont.word(), None);
    assert!(keccak_program([3, 4, 5, 6, 7, 8], kp_cont, E::new(0, 0), vec![]).is_err());
}

/// A `KECCAK`'s hinted value popped by a `KeccakFree` hint on an earlier instruction, with a long stream popped in
/// between, where experimental's walk may stop: both provers carry the value to the `KECCAK` and prove alike.
#[test]
fn a_hinted_value_crosses_a_walk_stop() {
    let mut prog: Vec<Op> = (2..14)
        .map(|o| Op::Set {
            o,
            k: E::new(if o == 3 { 1 << 16 } else { u64::from(o) }, 0),
        })
        .collect();
    let dig = KeccakFlags {
        dig: true,
        w0: true,
        ..Default::default()
    };
    prog.push(Op::Keccak {
        m: [2, 3, 4, 5, 6, 7],
        run: 8,
        b8: 10,
        tok: 0,
        out: 20,
        imm: 0,
        flags: dig,
    });
    while prog.len() < 16 {
        prog.push(Op::Set {
            o: 12,
            k: E::new(12, 0),
        });
    }
    let hints = [
        (10, vec![RHint::KeccakFree { name: "v".into() }]),
        (
            11,
            vec![RHint::WitnessStack {
                name: "w".into(),
                base: 14,
                len: 1,
            }],
        ),
    ];
    let program = Program::new(CompiledProgram {
        prog,
        hints: hints.into(),
        main_frame: 32,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    })
    .unwrap();
    let witness = vec![
        ("v".to_string(), vec![vec![E::new(1, 2), E::new(3, 0)]]),
        ("w".to_string(), (0..40).map(|i| vec![E::new(i, 0)]).collect()),
    ];
    let public_input = [E::new(7, 0), E::new(9, 0)];
    let stable = prove::<StableProver>(&program, public_input, &witness, 1);
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
    verifier::verify_execution(program.bytecode(), &statement, stable.as_ref().unwrap()).unwrap();
    for tier in __tiers_here() {
        let experimental = __with_tier(tier, || {
            prove::<ExperimentalProver>(&program, public_input, &witness, 1)
        });
        assert!(experimental == stable, "{tier:?}: the provers disagree");
    }
}

// ---- KECCAK rows against the specification ----
//
// Rows built from `doc/leanvm/body/02-vm-specification.tex`, read independently of both executors: their expected
// output cells are set before the row runs, so an executor computing anything else faults on a written cell.

/// A xorshift generator, seeded per test.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn cell(&mut self) -> (u64, u64) {
        (self.next(), self.next())
    }
}

/// A state's value: its first 18 bytes.
fn value(h: &[u64; 25]) -> [u8; 18] {
    let mut v = [0u8; 18];
    v[..8].copy_from_slice(&h[0].to_le_bytes());
    v[8..16].copy_from_slice(&h[1].to_le_bytes());
    v[16..].copy_from_slice(&h[2].to_le_bytes()[..2]);
    v
}

/// The value window `W_s`: byte `b` is the value's byte `s + b`, zero outside the value.
fn window(v: &[u8; 18], s: isize) -> u64 {
    (0..8isize)
        .filter(|b| (0..18).contains(&(s + b)))
        .fold(0, |w, b| w | u64::from(v[(s + b) as usize]) << (8 * b))
}

/// Up to eight bytes, little endian.
fn le(b: &[u8]) -> u64 {
    let mut x = [0u8; 8];
    x[..b.len()].copy_from_slice(b);
    u64::from_le_bytes(x)
}

/// The lanes of message cell `cell`'s low and high limbs: in the even layout cell `c < 8` holds lanes `2c` and `2c + 1`
/// and cell 8 lane 16, in the odd one cell 0's high limb lane 0 and cell `c >= 1` lanes `2c - 1` and `2c`.
fn cell_lanes(odd: bool, cell: usize) -> (Option<usize>, Option<usize>) {
    match (odd, cell) {
        (true, 0) => (None, Some(0)),
        (true, c) => (Some(2 * c - 1), Some(2 * c)),
        (false, 8) => (Some(16), None),
        (false, c) => (Some(2 * c), Some(2 * c + 1)),
    }
}

/// One `KECCAK` row and the cells around it, as the specification gives them.
struct Case {
    flags: KeccakFlags,
    /// The message cells, `None` for one the row does not read.
    cells: [Option<(u64, u64)>; 9],
    imm: u64,
    /// The hinted value's entry, if the row takes one.
    hint: Option<[(u64, u64); 2]>,
    /// The message of the fresh even row whose token a linked row reads.
    anchor: Option<[(u64, u64); 9]>,
    /// The cells `out` and `out + 1` hold after the row, `None` for one it does not write.
    out: [Option<(u64, u64)>; 2],
}

/// A random row of `fl`, from the specification.
fn case(rng: &mut Rng, fl: KeccakFlags) -> Case {
    let linked = fl.cont || fl.chain || fl.node_l || fl.node_r;
    // The anchor: a fresh even row, its output `prev` the previous row's.
    let (anchor, prev) = if linked {
        let cells: [(u64, u64); 9] = std::array::from_fn(|_| rng.cell());
        let mut s = [0u64; 25];
        for (c, &(lo, hi)) in cells.iter().enumerate() {
            let (l, h) = cell_lanes(false, c);
            s[l.unwrap()] = lo;
            if let Some(h) = h {
                s[h] = hi;
            }
        }
        keccak256::keccak_f(&mut s);
        (Some(cells), s)
    } else {
        (None, [0u64; 25])
    };
    let pv = value(&prev);
    let mut hinted = [0u8; 18];
    let hinted_len = if fl.enc { 4 } else { 18 };
    for b in &mut hinted[..hinted_len] {
        *b = rng.next() as u8;
    }
    let mut a: [u64; 25] = std::array::from_fn(|l| match l {
        0..17 => rng.next(),
        _ if fl.cont => prev[l],
        _ => 0,
    });
    let lo16 = |x: u64| x & 0xffff;
    let lo32 = |x: u64| x & 0xffff_ffff;
    let mid = |x: u64| x & 0x0000_ffff_ffff_0000;
    if fl.start || fl.node_r {
        (a[5], a[6], a[7]) = (le(&hinted[..8]), le(&hinted[8..16]), a[7] & !0xffff | le(&hinted[16..]));
    }
    if fl.node_l {
        a[7] = le(&pv[16..]) | le(&hinted[..6]) << 16;
        (a[8], a[9]) = (le(&hinted[6..14]), a[9] & !0xffff_ffff | le(&hinted[14..]));
    }
    if fl.enc {
        a[7] = a[7] & !mid(u64::MAX) | le(&hinted[..4]) << 16;
    }
    if fl.dig {
        (a[0], a[1], a[2]) = (le(&hinted[..8]), le(&hinted[8..16]), a[2] & !0xffff | le(&hinted[16..]));
    }
    let imm = rng.next();
    // Under `sh_s`, cell 2's high limb is `x^(8 - s)` times lane 4 read big endian.
    let shifted = fl
        .shift
        .map(|s| (verifier::K(1 << (8 - s)) * verifier::K(a[4].swap_bytes())).0);
    let unread = |c: usize| (c == 0 && fl.dig) || (c == 3 && (fl.start || fl.node_r)) || (c == 4 && fl.node_l);
    let mut cells = [None; 9];
    for (c, cell) in cells.iter_mut().enumerate().filter(|(c, _)| !unread(*c)) {
        let mut limb = |lane: Option<usize>, high: bool| -> u64 {
            let Some(l) = lane else {
                // The fill limb: free, but zero under a stream write.
                return if fl.sw.is_some() { 0 } else { rng.next() };
            };
            let term = match (c, high) {
                (2, false) if fl.kp => a[3].swap_bytes(),
                (2, true) => shifted.unwrap_or(a[l]),
                (4, false) if fl.start => a[7] ^ lo16(a[7]),
                (3, _) if fl.chain || fl.node_l => a[l] ^ if high { prev[1] } else { prev[0] },
                (4, false) if fl.chain => a[7] ^ lo16(prev[2]) ^ if fl.enc { mid(a[7]) } else { 0 },
                (5, false) if fl.node_l => a[9] ^ lo32(a[9]),
                (4, false) if fl.node_r => a[7] ^ lo16(a[7]) ^ window(&pv, -2),
                (4, true) if fl.node_r => a[8] ^ window(&pv, 6),
                (5, false) if fl.node_r => a[9] ^ window(&pv, 14),
                (1, false) if fl.dig => a[2] ^ lo16(a[2]),
                _ => a[l],
            };
            let cont = if fl.cont { prev[l] } else { 0 };
            term ^ cont ^ if c == 2 && high { imm } else { 0 }
        };
        let (lo, hi) = cell_lanes(fl.in_odd, c);
        *cell = Some((limb(lo, false), limb(hi, true)));
    }
    let mut h = a;
    keccak256::keccak_f(&mut h);
    let mut out = [None; 2];
    if let Some(c) = fl.sw {
        // The value at bytes `2c..2c + 18` of cells already holding random bytes.
        let mut bytes: Vec<u8> = (0..32).map(|_| rng.next() as u8).collect();
        bytes[2 * c as usize..][..18].copy_from_slice(&value(&h));
        out = [0, 16].map(|at| Some((le(&bytes[at..at + 8]), le(&bytes[at + 8..at + 16]))));
    } else {
        out[0] = fl.w0.then_some((h[0], h[1]));
        out[1] = fl.w1.then_some(if fl.trunc { (lo16(h[2]), 0) } else { (h[2], h[3]) });
    }
    let free = fl.start || fl.node_l || fl.node_r || fl.dig || fl.enc;
    let hint = free.then(|| [(le(&hinted[..8]), le(&hinted[8..16])), (le(&hinted[16..]), 0)]);
    Case {
        flags: fl,
        cells,
        imm,
        hint,
        anchor,
        out,
    }
}

/// Every `KECCAK` flag combination a bytecode word encodes.
fn valid_flags() -> Vec<KeccakFlags> {
    let mut out = Vec::new();
    for bits in 0u32..1 << 13 {
        let b = |k: u32| bits >> k & 1 == 1;
        for shift in std::iter::once(None).chain((0..8).map(Some)) {
            for sw in std::iter::once(None).chain((0..8).map(Some)) {
                let flags = KeccakFlags {
                    in_odd: b(0),
                    w0: b(1),
                    w1: b(2),
                    trunc: b(3),
                    more: b(4),
                    cont: b(5),
                    kp: b(6),
                    start: b(7),
                    chain: b(8),
                    node_l: b(9),
                    node_r: b(10),
                    dig: b(11),
                    enc: b(12),
                    shift,
                    sw,
                };
                if flags.word().is_some() {
                    out.push(flags);
                }
            }
        }
    }
    out
}

/// A program's witness streams, by name.
type Witness = Vec<(String, Vec<Vec<E>>)>;

/// An offset past any memory: a port the row does not read sits there, so reading it would fault.
const WILD: u32 = 1 << 31;

/// A program running `cases`, case `i`'s cells from `64 + 32 i`, each linked row's anchor right before it or all
/// anchors first, and the witness of their hinted values.
fn spec_program(cases: &[Case], anchors_first: bool) -> (Program, Witness) {
    let mut prog = Vec::new();
    let mut hints: std::collections::BTreeMap<u32, Vec<RHint>> = Default::default();
    let mut entries = Vec::new();
    let base = |i: usize| 64 + 32 * i as u32;
    let set = |o: u32, (lo, hi): (u64, u64)| Op::Set { o, k: E::new(lo, hi) };
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        let message = c.cells.iter().enumerate().map(|(k, v)| (b + k as u32, v));
        let out = c.out.iter().enumerate().map(|(k, v)| (b + 9 + k as u32, v));
        prog.extend(message.chain(out).filter_map(|(o, v)| Some(set(o, (*v)?))));
        prog.extend(
            c.anchor
                .iter()
                .flatten()
                .enumerate()
                .map(|(k, &v)| set(b + 12 + k as u32, v)),
        );
    }
    let anchor = |b: u32| Op::Keccak {
        m: [b + 12, b + 13, b + 14, b + 15, b + 16, b + 17],
        run: b + 18,
        b8: b + 20,
        tok: WILD,
        out: b + 21,
        imm: 0,
        flags: KeccakFlags {
            more: true,
            ..Default::default()
        },
    };
    let anchored = |i: &usize| cases[*i].anchor.is_some();
    if anchors_first {
        prog.extend((0..cases.len()).filter(anchored).map(|i| anchor(base(i))));
    }
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        if !anchors_first && anchored(&i) {
            prog.push(anchor(b));
        }
        let fl = c.flags;
        let port = |k: usize| if c.cells[k].is_some() { b + k as u32 } else { WILD };
        if let Some(h) = c.hint {
            hints.insert(prog.len() as u32, vec![RHint::KeccakFree { name: "v".into() }]);
            entries.push(h.map(|(lo, hi)| E::new(lo, hi)).to_vec());
        }
        prog.push(Op::Keccak {
            m: std::array::from_fn(port),
            run: b + 6,
            b8: b + 8,
            tok: if c.anchor.is_some() { b + 23 } else { WILD },
            out: b + 9,
            imm: c.imm,
            flags: fl,
        });
    }
    let main_frame = base(cases.len()) + 64;
    while !(prog.len() + 1).is_power_of_two() {
        prog.push(Op::Set {
            o: main_frame - 60 + prog.len() as u32 % 50,
            k: E::new(1, 0),
        });
    }
    prog.push(Op::Set {
        o: main_frame - 2,
        k: E::new(1, 0),
    });
    let program = Program::new(CompiledProgram {
        prog,
        hints: hints.into_iter().collect(),
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    })
    .unwrap();
    (program, vec![("v".to_string(), entries)])
}

/// Stable proves `program` at each rate, the verifier accepts, and experimental gives the same bytes in every tier.
fn assert_proves_identically(program: &Program, witness: &[(String, Vec<Vec<E>>)], rates: &[usize], what: &str) {
    let public_input = [E::new(3, 0), E::new(5, 0)];
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
    for &rate in rates {
        let stable = prove::<StableProver>(program, public_input, witness, rate);
        let proof = stable.as_ref().unwrap_or_else(|e| panic!("{what}, rate {rate}: {e}"));
        verifier::verify_execution(program.bytecode(), &statement, proof).unwrap();
        for tier in __tiers_here() {
            let experimental = __with_tier(tier, || {
                prove::<ExperimentalProver>(program, public_input, witness, rate)
            });
            assert!(
                experimental == stable,
                "{tier:?}: {what}, rate {rate}: the provers disagree"
            );
        }
    }
}

/// A row of every valid flag word, after random cells, computes what the specification says: both provers prove it,
/// with the linked rows' anchors right before them or all first, and the proof verifies.
#[test]
fn keccak_rows_of_every_flag_word_follow_the_specification() {
    let flags = valid_flags();
    assert_eq!(flags.len(), 1248, "the valid flag words");
    for anchors_first in [true, false] {
        let mut rng = Rng(0x1234_5678_9abc_def1 ^ u64::from(anchors_first));
        let cases: Vec<Case> = flags.iter().map(|&f| case(&mut rng, f)).collect();
        for (k, chunk) in cases.chunks(400).enumerate() {
            let (program, witness) = spec_program(chunk, anchors_first);
            assert_proves_identically(&program, &witness, &[1], &format!("chunk {k}"));
        }
    }
}

/// Tables of `KECCAK` rows on both sides of each power of two, at every rate, prove identically.
#[test]
fn keccak_tables_at_height_boundaries_prove_identically() {
    let unlinked: Vec<KeccakFlags> = (valid_flags().into_iter())
        .filter(|f| !(f.cont || f.chain || f.node_l || f.node_r))
        .collect();
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let heights = [1, 2]
        .into_iter()
        .chain((2..12).flat_map(|k| [(1 << k) - 1, 1 << k, (1 << k) + 1]));
    for (i, rows) in heights.enumerate() {
        let cases: Vec<Case> = (0..rows)
            .map(|_| {
                let f = unlinked[(rng.next() % unlinked.len() as u64) as usize];
                case(&mut rng, f)
            })
            .collect();
        let (program, witness) = spec_program(&cases, false);
        assert_proves_identically(&program, &witness, &[1 + i % 4], &format!("{rows} rows"));
    }
}

/// A block's nine message cells.
type Block = [(u64, u64); 9];

/// Chains of one to five blocks, in either layout, interleaved in run order and some tokens read through a copy: both
/// provers prove them, the proof verifies, and each chain's digest is the reference sponge's.
#[test]
fn interleaved_keccak_chains_prove_identically() {
    let mut rng = Rng(0x5555_aaaa_1234_9876);
    for round in 0..6 {
        let n_chains = 3 + round * 7;
        // Each chain's blocks: the layout, odd or not, and the message.
        let chains: Vec<Vec<(bool, Block)>> = (0..n_chains)
            .map(|_| {
                let blocks = 1 + rng.next() % 5;
                (0..blocks)
                    .map(|_| (rng.next() & 1 == 1, std::array::from_fn(|_| rng.cell())))
                    .collect()
            })
            .collect();
        // Block `j` of chain `k`: its nine message cells, the digest's two, the token, the token's copy.
        let block = |k: usize, j: usize| 64 + 80 * k as u32 + 16 * j as u32;
        let zero = 8;
        let mut prog = vec![Op::Set { o: zero, k: E::ZERO }];
        for (k, chain) in chains.iter().enumerate() {
            let mut state = [0u64; 25];
            for (j, (odd, message)) in chain.iter().enumerate() {
                for (c, &(lo, hi)) in message.iter().enumerate() {
                    prog.push(Op::Set {
                        o: block(k, j) + c as u32,
                        k: E::new(lo, hi),
                    });
                    let (l, h) = cell_lanes(*odd, c);
                    if let Some(l) = l {
                        state[l] ^= lo;
                    }
                    if let Some(h) = h {
                        state[h] ^= hi;
                    }
                }
                keccak256::keccak_f(&mut state);
            }
            // The digest the last block must write.
            let last = block(k, chain.len() - 1);
            prog.push(Op::Set {
                o: last + 9,
                k: E::new(state[0], state[1]),
            });
            prog.push(Op::Set {
                o: last + 10,
                k: E::new(state[2], state[3]),
            });
        }
        let mut next = vec![0; n_chains];
        let mut left: Vec<usize> = (0..n_chains).collect();
        while !left.is_empty() {
            let i = (rng.next() % left.len() as u64) as usize;
            let (k, j) = (left[i], next[left[i]]);
            let (b, last) = (block(k, j), j + 1 == chains[k].len());
            let tok = match j {
                0 => WILD,
                _ if rng.next() & 1 == 1 => {
                    prog.push(Op::Xor {
                        a: block(k, j - 1) + 11,
                        b: zero,
                        c: b + 12,
                    });
                    b + 12
                }
                _ => block(k, j - 1) + 11,
            };
            prog.push(Op::Keccak {
                m: [b, b + 1, b + 2, b + 3, b + 4, b + 5],
                run: b + 6,
                b8: b + 8,
                tok,
                out: b + 9,
                imm: 0,
                flags: KeccakFlags {
                    in_odd: chains[k][j].0,
                    cont: j > 0,
                    more: !last,
                    w0: last,
                    w1: last,
                    ..Default::default()
                },
            });
            next[k] += 1;
            if last {
                left.remove(i);
            }
        }
        let main_frame = block(n_chains, 0) + 64;
        while !(prog.len() + 1).is_power_of_two() {
            prog.push(Op::Set {
                o: main_frame - 3,
                k: E::new(1, 0),
            });
        }
        prog.push(Op::Set {
            o: main_frame - 2,
            k: E::new(1, 0),
        });
        let program = Program::new(CompiledProgram {
            prog,
            hints: Default::default(),
            main_frame,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
        })
        .unwrap();
        assert_proves_identically(&program, &[], &[1], &format!("{n_chains} chains"));
    }
}
