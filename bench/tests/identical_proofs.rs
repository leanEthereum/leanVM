//! The stable prover and the experimental one, in every CPU tier this machine runs, give the same proof of the same
//! statement, byte for byte: three leaves (leanXMSS signatures and blobs, leanSPHINCS signatures, both schemes and
//! blobs, with enough signatures of each that experimental runs both signature loops as parallel segments), a recursion
//! node over them, at the four rates, and a second-level node over that node, a leaf and a raw signature; the same
//! refusal of a forged signature the native pre-check misses; every compiler test program, or the same refusal; a
//! hand-assembled `DEREF` past the cells its run used; and the same proof or the same fault of hand-assembled `KECCAK`
//! rows, every valid flag word's among them.
//! Both trees' thread pools live in this one process, and libtest may run the tests at once: both pools can then be
//! busy together, and either can take dispatches from several tests, which its dispatch lock serializes.

use aggregation::{AggregateClaims, AggregateError, AggregateProof, OutputClaims, signers_cache};
use experimental_dispatch::{__tiers_here, __with_tier, ExperimentalProver};
use isa::{CompiledProgram, DerefMode, KeccakFlags, Op, Program, Prover, RHint};
use stable_lean_vm_core::StableProver;
use verifier::E;

// The verifier's layout tests read the flags this file does not.
#[allow(dead_code)]
#[path = "../../crates/verifier/tests/support/keccak_model.rs"]
mod keccak_model;
use keccak_model::{Flags, Rng, cell_lanes, lo_cell, message_limb, writes};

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

/// `program`'s proof by stable, or why there is none, experimental's being the same in every tier.
fn prove_identically(
    program: &Program,
    public_input: [E; 2],
    witness: &[(String, Vec<Vec<E>>)],
    rate: usize,
    what: &str,
) -> Result<Vec<u8>, String> {
    let stable = prove::<StableProver>(program, public_input, witness, rate);
    for tier in __tiers_here() {
        let experimental = __with_tier(tier, || {
            prove::<ExperimentalProver>(program, public_input, witness, rate)
        });
        assert!(experimental == stable, "{tier:?}: {what}: the provers disagree");
    }
    stable
}

/// Stable proves `program` at each rate, the verifier accepts, and experimental gives the same bytes in every tier.
fn assert_proves_identically(program: &Program, witness: &[(String, Vec<Vec<E>>)], rates: &[usize], what: &str) {
    let public_input = [E::new(3, 0), E::new(5, 0)];
    let statement = verifier::Digest::from_halves(public_input[0], public_input[1]).0;
    for &rate in rates {
        let stable = prove_identically(program, public_input, witness, rate, &format!("{what}, rate {rate}"));
        let proof = stable.unwrap_or_else(|e| panic!("{what}, rate {rate}: {e}"));
        verifier::verify_execution(program.bytecode(), &statement, &proof).unwrap();
    }
}

/// A program of `prog`, its hints `hints`, padded to a power of two with `SET`s of cell `main_frame - 2`, at least
/// one: the last slot is where the run halts, so every instruction of `prog` runs.
fn program(
    mut prog: Vec<Op>,
    hints: impl IntoIterator<Item = (u32, Vec<RHint>)>,
    main_frame: u32,
) -> Result<Program, verifier::VerifierError> {
    let pad = Op::Set {
        o: main_frame - 2,
        k: E::new(1, 0),
    };
    prog.push(pad);
    while !prog.len().is_power_of_two() {
        prog.push(pad);
    }
    Program::new(CompiledProgram {
        prog,
        hints: hints.into_iter().collect(),
        main_frame,
        fn_ranges: Vec::new(),
        src_lines: Vec::new(),
    })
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
            let what = format!("{} at rate {rate}", path.display());
            let stable = prove_identically(&program, input, &witness, rate, &what);
            assert!(!annotated || stable.is_ok(), "{what}: {:?}", stable.err());
        }
    }
}

/// A `DEREF` whose `o2` exceeds every cell the run used: its pointer `g^-o2` is no address, so it reads the cell at the
/// product, `g^0`. Both provers prove it alike, and the proof verifies.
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
    let program = program(vec![set, deref, set], [], 4).unwrap();
    assert_proves_identically(&program, &[], &[1], "DEREF");
}

// ---- KECCAK rows against the row model ----
//
// Rows built from the row model (`keccak_model`), independently of both executors: their expected output cells are set
// before the row runs, so an executor computing anything else faults on a written cell.

/// One `KECCAK` row and the cells around it, as the row model gives them.
struct Case {
    flags: KeccakFlags,
    /// The message cells.
    cells: [(u64, u64); 9],
    /// The capacity cells.
    cap: [(u64, u64); 4],
    /// The low part.
    lo: (u64, u64),
    /// The cells from `out` after the row, `None` for one it does not write.
    out: [Option<(u64, u64)>; 13],
}

/// A random row of `fl`, with a random immediate under `be`, from the row model. A placed write's cells hold random
/// bytes around the value.
fn case(rng: &mut Rng, fl: KeccakFlags) -> Case {
    let imm = rng.next() >> verifier::layout::KECCAK_IMM_SHIFT;
    let fl = KeccakFlags {
        imm: if fl.be { imm } else { 0 },
        ..fl
    };
    let model = Flags::of(fl.word().expect("a valid flag word"));
    let a: [u64; 25] = std::array::from_fn(|_| rng.next());
    let fill = rng.next();
    let cells = std::array::from_fn(|c| {
        let limb = |lane, high| message_limb(model, &a, c, lane, high, fill);
        let (lo, hi) = cell_lanes(fl.in_odd, c);
        (limb(lo, false), limb(hi, true))
    });
    let cap = std::array::from_fn(|k| (a[17 + 2 * k], a[18 + 2 * k]));
    let [lo, hi] = lo_cell(model, &a);
    let mut h = a;
    keccak256::keccak_f(&mut h);
    let prior = std::array::from_fn(|_| rng.next());
    let mut out = [None; 13];
    for (k, [lo, hi]) in writes(model, &h, prior) {
        out[k as usize] = Some((lo, hi));
    }
    Case {
        flags: fl,
        cells,
        cap,
        lo: (lo, hi),
        out,
    }
}

/// Every `KECCAK` flag combination a bytecode word encodes.
fn valid_flags() -> Vec<KeccakFlags> {
    let words = (0..1u64 << verifier::layout::KECCAK_FLAGS).filter(|&w| verifier::keccak_flags_are_valid(w));
    words
        .map(|word| {
            let f = Flags::of(word);
            let flags = KeccakFlags {
                in_odd: f.odd,
                out_odd: f.out_odd,
                out_two: f.out_two,
                out_all: f.out_all,
                be: f.be,
                place: f.place.map(|o| o as u8),
                split: f.split.map(|p| p as u8),
                imm: f.imm,
            };
            assert_eq!(flags.word(), Some(word), "{f:?}");
            flags
        })
        .collect()
}

/// A program running `cases`, case `i`'s cells from `64 + 32 i`: its nine message cells, four capacity cells, low
/// part and thirteen output cells.
fn model_program(cases: &[Case]) -> Program {
    let mut prog = Vec::new();
    let base = |i: usize| 64 + 32 * i as u32;
    let set = |o: u32, (lo, hi): (u64, u64)| Op::Set { o, k: E::new(lo, hi) };
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        let read = c.cells.iter().chain(&c.cap).chain([&c.lo]).map(|&v| Some(v));
        let cells = read.chain(c.out.iter().copied()).enumerate();
        prog.extend(cells.filter_map(|(k, v)| Some(set(b + k as u32, v?))));
    }
    for (i, c) in cases.iter().enumerate() {
        let b = base(i);
        prog.push(Op::Keccak {
            m: std::array::from_fn(|k| b + k as u32),
            run: b + 6,
            b8: b + 8,
            cap: b + 9,
            out: b + 14,
            lo: b + 13,
            flags: c.flags,
        });
    }
    program(prog, [], base(cases.len()) + 64).unwrap()
}

/// A row of every valid flag word, after random cells, computes what the row model says: both provers prove it, and
/// the proof verifies.
#[test]
fn keccak_rows_of_every_flag_word_follow_the_model() {
    let flags = valid_flags();
    assert_eq!(flags.len(), 98, "the valid flag words");
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let cases: Vec<Case> = flags.iter().map(|&f| case(&mut rng, f)).collect();
    assert_proves_identically(&model_program(&cases), &[], &[1], "every flag word");
}

/// A row whose cells break its split, or whose low part is not zero with no split, is refused by both provers alike:
/// a split cell with a byte below the split point set, a low part with a byte from the split point on or a high limb
/// set. A flag word no verifier accepts, `be` on an even row, is no program.
#[test]
fn keccak_rows_breaking_a_split_are_refused_identically() {
    /// The regular cell's low limb, or the low part's limb.
    enum At {
        Cell(usize),
        Lo(bool),
    }
    let flags = valid_flags();
    let split = |p: u8| *flags.iter().find(|f| f.split == Some(p)).unwrap();
    let none = *flags.iter().find(|f| f.split.is_none()).unwrap();
    let forgeries = [
        (split(58), At::Cell(4), 0),
        (split(58), At::Lo(false), 16),
        (split(58), At::Lo(true), 0),
        (split(76), At::Cell(5), 24),
        (split(76), At::Lo(false), 32),
        (none, At::Lo(false), 0),
        (none, At::Lo(true), 63),
    ];
    let mut rng = Rng(0x0f0f_1234_5678_9abc);
    for (f, at, bit) in forgeries {
        let mut row = case(&mut rng, f);
        match at {
            At::Cell(c) => row.cells[c].0 ^= 1 << bit,
            At::Lo(false) => row.lo.0 ^= 1 << bit,
            At::Lo(true) => row.lo.1 ^= 1 << bit,
        }
        let public_input = [E::new(3, 0), E::new(5, 0)];
        let refused = prove_identically(&model_program(&[row]), public_input, &[], 1, &format!("{f:?}"));
        assert!(
            refused
                .as_ref()
                .is_err_and(|e| e.contains("holds bits its form pins otherwise")),
            "{f:?}: {:?}",
            refused.map(drop)
        );
    }
    let be_even = KeccakFlags {
        be: true,
        ..Default::default()
    };
    assert_eq!(be_even.word(), None);
    let keccak = Op::Keccak {
        m: [3, 4, 5, 6, 7, 8],
        run: 9,
        b8: 11,
        cap: 12,
        out: 20,
        lo: 16,
        flags: be_even,
    };
    assert!(program(vec![keccak], [], 32).is_err());
}

/// Tables of `KECCAK` rows on both sides of each power of two, at every rate, prove identically.
#[test]
fn keccak_tables_at_height_boundaries_prove_identically() {
    let flags = valid_flags();
    let mut rng = Rng(0x0123_4567_89ab_cdef);
    let heights = [1, 2]
        .into_iter()
        .chain((2..12).flat_map(|k| [(1 << k) - 1, 1 << k, (1 << k) + 1]));
    for (i, rows) in heights.enumerate() {
        let cases: Vec<Case> = (0..rows)
            .map(|_| {
                let f = flags[(rng.next() % flags.len() as u64) as usize];
                case(&mut rng, f)
            })
            .collect();
        assert_proves_identically(&model_program(&cases), &[], &[1 + i % 4], &format!("{rows} rows"));
    }
}

/// A block's nine message cells.
type Block = [(u64, u64); 9];

/// Chains of one to five blocks, in either layout, interleaved in run order: each block but the first adds its message
/// to the rate of the state the block before wrote, in its layout, and reads that state's capacity. Both provers prove
/// them, the proof verifies, and each chain's digest is the reference sponge's.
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
                    .map(|_| (rng.next() & 1 == 1, std::array::from_fn(|_| (rng.next(), rng.next()))))
                    .collect()
            })
            .collect();
        // Block `j` of chain `k`: its nine message cells, the nine it reads, then the thirteen it writes.
        let block = |k: usize, j: usize| 64 + 160 * k as u32 + 32 * j as u32;
        let (read, written) = (9, 18);
        // Four zero cells, a fresh hash's capacity, then the zero low part.
        let zero = 8;
        let mut prog: Vec<Op> = (zero..zero + 5).map(|o| Op::Set { o, k: E::ZERO }).collect();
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
            let last = block(k, chain.len() - 1) + written;
            prog.push(Op::Set {
                o: last,
                k: E::new(state[0], state[1]),
            });
            prog.push(Op::Set {
                o: last + 1,
                k: E::new(state[2], state[3]),
            });
        }
        let mut next = vec![0; n_chains];
        let mut left: Vec<usize> = (0..n_chains).collect();
        while !left.is_empty() {
            let i = (rng.next() % left.len() as u64) as usize;
            let (k, j) = (left[i], next[left[i]]);
            let (b, last) = (block(k, j), j + 1 == chains[k].len());
            let (m, cap) = match j {
                0 => (b, zero),
                _ => {
                    // The message added to the state the block before wrote, in this block's layout.
                    let state = block(k, j - 1) + written;
                    prog.extend((0..9).map(|c| Op::Xor {
                        a: b + c,
                        b: state + c,
                        c: b + read + c,
                    }));
                    (b + read, state + 9)
                }
            };
            prog.push(Op::Keccak {
                m: [m, m + 1, m + 2, m + 3, m + 4, m + 5],
                run: m + 6,
                b8: m + 8,
                cap,
                out: b + written,
                lo: zero + 4,
                flags: KeccakFlags {
                    in_odd: chains[k][j].0,
                    out_all: !last,
                    out_odd: !last && chains[k][j + 1].0,
                    out_two: last,
                    ..Default::default()
                },
            });
            next[k] += 1;
            if last {
                left.remove(i);
            }
        }
        let program = program(prog, [], block(n_chains, 0) + 64).unwrap();
        assert_proves_identically(&program, &[], &[1], &format!("{n_chains} chains"));
    }
}
