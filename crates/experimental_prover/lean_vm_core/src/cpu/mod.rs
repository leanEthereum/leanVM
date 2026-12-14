//! The whole program: its run ([`execute`]), its public layout, and [`prove`], which binds the six instruction tables
//! to one commitment through Hotwire's links ([`crate::link`]) (`doc/leanvm/main.tex`). [`verify`] wraps the
//! `verifier` crate.

use crate::form::ColumnClaim;
use crate::pcs;
use crate::tables::{self, FillCtx};
use crate::witness;
use primitives::field::{F64, F192};
use primitives::transcript::ProverState;
use verifier::layout::{MEMORY_0, MEMORY_1, MEMORY_2, NUM_GLOBAL_COLUMNS};

mod execute;
pub mod hints;
pub mod layout;
mod segments;
mod trace;
pub(crate) use execute::Cell;
#[cfg(test)]
pub(crate) use execute::cheat;
pub use execute::{ExecError, Execution, Fault, Memory, execute};

use isa::Program;
pub use isa::{DerefMode, Op, Stats};
pub use layout::*;
pub(crate) use trace::{Drow, Krow, Row, Rows, Trace};

/// Loops this thread has run as parallel segments, and of those the ones merged, since it started: what a test checks
/// to know its loops took that path.
#[doc(hidden)]
pub fn __segmented_loops() -> (usize, usize) {
    segments::LOOPS.get()
}

/// Announce the prover's sizes (`log_mem`, every table's row count, the PCS rate) by
/// writing them onto the scalar stream, which binds them into the state and lets the
/// verifier reconstruct the layout, every table's height following from its rows
/// ([`layout::table_logs`]). The public statement (program + input) is not announced
/// here; it seeds the transcript at construction (the program's Fiat-Shamir IV). The boundary
/// states are derived from the program, so they need no binding.
fn announce_public(ps: &mut ProverState, log_mem: usize, rows: [usize; tables::N_TABLES], log_inv_rate: usize) {
    ps.add_scalar(F192::new(log_mem as u64, 0, 0));
    for n in rows {
        ps.add_scalar(F192::new(n as u64, 0, 0));
    }
    ps.add_scalar(F192::new(log_inv_rate as u64, 0, 0));
}

/// Why [`prove`] produced no proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// `log_inv_rate` is outside the range the WHIR configuration accepts (1, 2, 3 or 4).
    InvalidRate { log_inv_rate: usize },
    /// The program has no execution on this input and advice: a failed `assert`,
    /// a wild pointer, advice that does not fit, ...
    Execution(ExecError),
    /// The run read these cells before anything wrote them, so their values would be
    /// the prover's ([`Execution::unconstrained_reads`]).
    UnconstrainedReads(Vec<u32>),
    /// The committed witness is `2^log_committed` words, outside the
    /// `2^MIN_STACKED_LOG..=2^MAX_STACKED_LOG` every verifier accepts
    WitnessOutOfRange { log_committed: usize },
    /// A pointer needs more than the [`verifier::MAX_POINTER_WIDTH`] bits one word holds.
    PointerWidth { width: usize },
}

impl std::fmt::Display for ProveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidRate { log_inv_rate } => write!(f, "log_inv_rate {log_inv_rate} is not supported"),
            Self::Execution(e) => write!(f, "{e}"),
            Self::UnconstrainedReads(cells) => write!(
                f,
                "the program read {} cell(s) before anything wrote them, first at {:?}: a source read \
                 of a cell nothing stores, or a store the lowering dropped or misplaced",
                cells.len(),
                &cells[..cells.len().min(8)]
            ),
            Self::PointerWidth { width } => write!(
                f,
                "a pointer needs {width} bits, more than the {} one word holds",
                verifier::MAX_POINTER_WIDTH
            ),
            Self::WitnessOutOfRange { log_committed } => write!(
                f,
                "the committed witness would be 2^{log_committed} words, outside the verifiable 2^{}..=2^{}",
                pcs::MIN_STACKED_LOG,
                pcs::MAX_STACKED_LOG
            ),
        }
    }
}

impl std::error::Error for ProveError {}

/// Prove the program on the given public input and witness ([`execute`]): run it (witness generation),
/// then write the proof's bytes, everything the verifier reads. Returns the proof and the
/// run [`Stats`], or why no proof was made ([`ProveError`]). `log_inv_rate`
/// selects the PCS rate and is announced in the Fiat-Shamir transcript before
/// the commitment.
pub fn prove(
    program: &Program,
    witness: &[(String, Vec<Vec<F192>>)],
    public_input: [F192; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), ProveError> {
    prove_tampered(program, witness, public_input, log_inv_rate, |_| {})
}

/// [`prove`], with `tamper` changing the witness after it is built and before it is committed: the negative tests'
/// way to give the honest prover a bad witness.
#[tracing::instrument(name = "Prove", skip_all, fields(log_inv_rate))]
pub(crate) fn prove_tampered(
    program: &Program,
    witness: &[(String, Vec<Vec<F192>>)],
    public_input: [F192; 2],
    log_inv_rate: usize,
    tamper: impl FnOnce(&mut Witness),
) -> Result<(Vec<u8>, Stats), ProveError> {
    if !(pcs::MIN_LOG_INV_RATE..=pcs::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate { log_inv_rate });
    }
    let (exec, keccak_blocks) = crate::stage!("Execute program", || {
        crate::keccak::while_executing(|step| execute::execute_with(program, witness, public_input, step))
    });
    let exec = exec.map_err(ProveError::Execution)?;
    prove_execution(program, exec, keccak_blocks, public_input, log_inv_rate, tamper)
}

/// [`prove_tampered`], from the program's run and the Keccak states [`crate::keccak::while_executing`] built behind it.
fn prove_execution(
    program: &Program,
    exec: Execution,
    keccak_blocks: crate::keccak::Blocks,
    public_input: [F192; 2],
    log_inv_rate: usize,
    tamper: impl FnOnce(&mut Witness),
) -> Result<(Vec<u8>, Stats), ProveError> {
    // A live value that came from outside the constraint system would make the proof
    // about a weaker statement than the program text, so it is refused here, on the one
    // path every proof takes, rather than left to whichever test happens to look.
    if !exec.unconstrained_reads.is_empty() {
        return Err(ProveError::UnconstrainedReads(exec.unconstrained_reads));
    }
    // The layout follows from the run's sizes alone: a run past the verifiable stack sizes is refused
    // before its witness is built.
    let layout = layout_of(
        crate::log2_strict_usize(program.prog.len()),
        crate::log2_strict_usize(exec.mem.len()),
        exec.trace.row_counts(),
        public_input,
    );
    if layout.shape.mu > pcs::MAX_STACKED_LOG {
        return Err(ProveError::WitnessOutOfRange {
            log_committed: layout.shape.mu,
        });
    }
    if layout.pointer_width > crate::link::pointer::MAX_WIDTH {
        return Err(ProveError::PointerWidth {
            width: layout.pointer_width,
        });
    }
    let cycles = exec.cycles;
    let mut w = crate::stage!("Build witness", || build(program, &exec, layout, keccak_blocks));
    tamper(&mut w);
    let memory_used = exec.mem_used;
    drop(exec);
    let committed_size = w.committed_size();
    // The public statement (program digest + input) seeds the transcript, so
    // every challenge depends on the exact program and public input.
    let mut ps = ProverState::new(
        verifier::Digest(program.bytecode().fiat_shamir_iv()).words(),
        verifier::Digest(public_input_bytes(&public_input)).words(),
    );

    // Announce the prover's sizes, then commit and take the commitment's OOD sample, before sampling any other challenge.
    announce_public(&mut ps, w.log_mem, w.layout.rows, log_inv_rate);
    let committed = crate::stage!("Commit", || {
        pcs::commit(&mut ps, &w.q, w.layout.shape.mu, log_inv_rate)
    });

    // Hotwire (§sec:link): the pointer links, and JUMP's identities with them. Its claims, the public input's and the
    // Keccak reduction's are discharged together by ONE WHIR over this commitment (below). The KECCAK value columns
    // are virtual: the input lanes are q_keccak's slots, and the output and input words' values at the row point
    // are the reduction's claims.
    let link = {
        let cols = w.columns();
        crate::stage!("Prove link", || {
            crate::link::prove::prove(&mut ps, &w.layout, &cols, program.stacked_bytecode())
        })
    };
    // The link was the last reader of the virtual columns.
    w.virt = Vec::new();
    let l = &w.layout;

    // The PI binding (§sec:e2e-pi) transmits nothing: its claims are the public
    // input's limb lines at `r_pi`, which the verifier evaluates itself. `r_pi`
    // is still a challenge, squeezed after the commitment so the memory cannot
    // be chosen to fit it.
    let r_pi = ps.sample();
    // The KECCAK table's values on its output and input words, at its row point, are the Keccak reduction's claims.
    let output = crate::keccak::claims(&mut ps, &link.keccak_point, &link.keccak_outputs);
    let mut slots = vec![link.memory];
    slots.extend(slot_claims(l, link.columns));
    slots.extend(slot_claims(l, bind_pi_claim(r_pi, l).into()));

    // Run the Keccak reduction over the witness rebuilt from q_keccak's input
    // states; it ends on a ring-switched claim on the committed `q_keccak`,
    // discharged by the PCS below in the SAME WHIR as every leanVM point claim.
    let keccak_reduction = w.keccak_reduction;
    let q_keccak = w.layout.placements[QKECCAK].view(&w.q);
    let opening = crate::stage!("Keccak reduction", || {
        keccak_reduction.prove(&mut ps, q_keccak, &output)
    });
    let q_keccak = w.layout.placements[QKECCAK];
    // The reduction's slices are the opening's first projection of `q_keccak`, when it lies in one lane block.
    let slices = (q_keccak.n_vars <= w.layout.shape.mu - crate::pcs::LOG_BATCH).then(|| opening.slices.clone());
    let mut ring = opening.into_pcs_claims(q_keccak.offset);
    ring.claims[0].pieces[0].slices = slices;
    ring.claims.push(link.ring);
    crate::stage!("PCS open", || { pcs::open(&mut ps, committed, w.q, &slots, &ring) });
    Ok((
        ps.into_proof(),
        Stats {
            cycles,
            table_heights: w.layout.rows,
            total_committed: committed_size,
            memory_used,
        },
    ))
}

/// The public-input binding (§sec:e2e-pi): each committed `MEM` limb at `(r, 0,…,0)` must equal the line through
/// that limb of `pi[0]` and `pi[1]`. The public input is the statement, so both sides evaluate the lines themselves and
/// build byte-identical claims from their layouts; the prover sends nothing.
fn bind_pi_claim(r: F192, l: &Layout) -> [ColumnClaim; 3] {
    let mut point = vec![F192::ZERO; l.placements[MEMORY_0].n_vars];
    point[0] = r;
    [MEMORY_0, MEMORY_1, MEMORY_2].map(|col| ColumnClaim {
        col,
        point: point.clone(),
    })
}

/// A field element in the `verifier` crate's type, and back: the same limbs, no arithmetic.
pub fn to_scalar(value: &F192) -> verifier::E {
    verifier::E::new(value.c0, value.c1, value.c2)
}

pub fn from_scalar(value: verifier::E) -> F192 {
    F192::new(value.c0, value.c1, value.c2)
}

/// The statement as the 32 bytes the `verifier` crate takes: the two low limbs of each half, whose top limb is zero.
pub fn public_input_bytes(public_input: &[F192; 2]) -> [u8; 32] {
    assert!(
        public_input.iter().all(|half| half.c2 == 0),
        "a public input half is 128 bits"
    );
    let mut bytes = [0; 32];
    let limbs = public_input.iter().flat_map(|half| [half.c0, half.c1]);
    for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
        *chunk = limb.to_le_bytes();
    }
    bytes
}

/// Verify a proof against the public statement (program + public input). The `verifier` crate does it: this only
/// builds its inputs.
#[tracing::instrument(name = "Verify", skip_all)]
pub fn verify(
    program: &Program,
    public_input: &[F192; 2],
    proof: &[u8],
) -> Result<verifier::Summary, verifier::VerifierError> {
    verifier::verify_execution(program.bytecode(), &public_input_bytes(public_input), proof)
}

/// Each column claim as a claim on the stack, where [`Layout::rows_of`] puts its column (a `q_keccak` slot's rows for
/// a virtual one).
fn slot_claims(l: &Layout, claims: Vec<ColumnClaim>) -> Vec<pcs::StackClaim> {
    claims
        .into_iter()
        .map(|c| l.rows_of(c.col, c.point.len()).claim(c.point))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use primitives::field::g_pow;

    /// `SET` of a prover word.
    fn set(o: u32, k: F192) -> Op {
        Op::Set { o, k: to_scalar(&k) }
    }

    /// A K-embedded immediate (extension limbs zero).
    fn w(x: u64) -> F192 {
        F192::new(x, 0, 0)
    }

    /// A hand-assembled program: no hints, no debug information, started at `(pc, fp) = (0, 0)`. Straight-line
    /// programs that never change the frame pointer and touch only the first `main_frame` cells need no
    /// allocation. It halts on reaching the final state `(g^{len-1}, g^0)`, the last slot in main's frame
    /// (§sec:state).
    fn from_bytecode(prog: Vec<Op>, main_frame: u32) -> Program {
        Program::from(isa::CompiledProgram {
            prog,
            hints: Default::default(),
            main_frame,
            fn_ranges: Vec::new(),
            src_lines: Vec::new(),
        })
    }

    /// The run of `program` and each `KECCAK` row's input lanes.
    fn run_with_inputs(program: &Program, pi: [F192; 2]) -> (Execution, Vec<execute::Lanes>) {
        let mut inputs = Vec::new();
        let exec = execute::execute_with(program, &[], pi, &mut |l: &execute::Lanes| inputs.push(*l)).unwrap();
        (exec, inputs)
    }

    /// Prove `exec`, its `KECCAK` rows' inputs `inputs`.
    fn prove_with_inputs(
        program: &Program,
        exec: Execution,
        inputs: &[execute::Lanes],
        pi: [F192; 2],
    ) -> Result<(Vec<u8>, Stats), ProveError> {
        let ((), blocks) = crate::keccak::while_executing(|steps| steps.steps(&[inputs]));
        prove_execution(program, exec, blocks, pi, crate::pcs::TEST_LOG_INV_RATE, |_| {})
    }

    /// A `KECCAK` with no values, its slots cells 19 and 21, zero cells.
    fn keccak(m: [u32; 4], tail: u32, b8: u32, cap: u32, out: u32, flags: isa::KeccakFlags) -> Op {
        Op::Keccak {
            m,
            tail,
            b8,
            cap,
            out,
            x: [19, 21],
            flags,
        }
    }

    /// A two-block hash through the state in memory, then a duplex step from that state. The message is 200 bytes in
    /// cells 2..19, padded, and cells 19..23 are a zero run. The first block (even, capacity the zero run) writes its
    /// state at 32..45 in the odd layout, nine `XOR`s add the second block's cells to its rate (cells 50..59), and the
    /// second block (odd, capacity cells 41..45) writes the digest at 60 and 61. The duplex step reads cells 2..10 and
    /// 40 as its rate, 41..45 as its capacity, and writes its state at 64..77. Every block lies in one window.
    fn sponge_program() -> (Program, Vec<u8>) {
        use primitives::hash::{PAD_FIRST, PAD_LAST};
        let msg: Vec<u8> = (0..200u32).map(|i| (i * 7 + 3) as u8).collect();
        let mut padded = msg.clone();
        padded.resize(272, 0);
        padded[200] ^= PAD_FIRST;
        padded[271] ^= PAD_LAST;
        let cells = cells_of(&padded);
        let mut prog: Vec<Op> = cells
            .into_iter()
            .enumerate()
            .map(|(i, c)| set(2 + i as u32, c))
            .collect();
        prog.extend((19..23).map(|c| set(c, F192::ZERO)));
        let flags = isa::KeccakFlags::default();
        let first = isa::KeccakFlags {
            out_all: true,
            out_odd: true,
            ..flags
        };
        prog.push(keccak([2, 3, 4, 5], 6, 10, 19, 32, first));
        prog.extend((0..9).map(|c| Op::Xor {
            a: 32 + c,
            b: 10 + c,
            c: 50 + c,
        }));
        let second = isa::KeccakFlags {
            in_odd: true,
            out_two: true,
            ..flags
        };
        prog.push(keccak([50, 51, 52, 53], 54, 58, 41, 60, second));
        let duplex = isa::KeccakFlags { out_all: true, ..flags };
        prog.push(keccak([2, 3, 4, 5], 6, 40, 41, 64, duplex));
        while prog.len() < 63 {
            prog.push(set(100 + prog.len() as u32, F192::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        (from_bytecode(prog, 200), msg)
    }

    /// A message hashed over two blocks through the state in memory is its Keccak-256, the duplex step writes the
    /// permutation of the state its cells give, and the proof verifies. A row whose capacity is not its cells' is
    /// refused.
    #[test]
    fn keccak_rows_hash_through_memory() {
        let pi = [w(7), w(11)];
        let (program, msg) = sponge_program();
        let exec = execute(&program, &[], pi).unwrap();
        let digest: Vec<u8> = [exec.mem.word(60), exec.mem.word(61)]
            .iter()
            .flat_map(|c| [c.c0, c.c1])
            .flat_map(u64::to_le_bytes)
            .collect();
        assert_eq!(digest, primitives::hash::hash(&msg).to_vec());
        // The duplex step's state, from its cells in the even layout: cells 2..10, 40, then 41..45.
        let even = verifier::layout::keccak_cell_lanes(false);
        let mut state = [0u64; primitives::hash::STATE_LANES];
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let word = exec.mem.word(match c {
                0..8 => 2 + c,
                8 => 40,
                _ => 32 + c,
            });
            state[lo.unwrap()] = word.c0;
            if let Some(hi) = hi {
                state[hi] = word.c1;
            }
        }
        primitives::hash::keccak_f(&mut state);
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let limb = |lane: Option<usize>| lane.map_or(0, |l| state[l]);
            assert_eq!(
                exec.mem.word(64 + c),
                F192::new(limb(lo), limb(hi), 0),
                "state cell {c}"
            );
        }
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a two-block hash verifies");
        // The second block's input with a capacity bit flipped, its digest that input's.
        let (mut exec, mut inputs) = run_with_inputs(&program, pi);
        inputs[1][20] ^= 1;
        let mut out = inputs[1];
        primitives::hash::keccak_f(&mut out);
        exec.mem.cell_mut(60).word = F192::new(out[0], out[1], 0);
        exec.mem.cell_mut(61).word = F192::new(out[2], out[3], 0);
        let (proof, _) = prove_with_inputs(&program, exec, &inputs, pi).unwrap();
        verify(&program, &pi, &proof).expect_err("a capacity off its cells verifies");
    }

    /// A `KECCAK` cell is two lanes in its low limbs: a read cell with a nonzero top limb is refused.
    #[test]
    fn keccak_refuses_a_top_limb() {
        let mut prog = sponge_program().0.prog.clone();
        let Op::Set { o, k } = prog[0] else {
            unreachable!("the program opens with the message's first cell")
        };
        prog[0] = Op::Set {
            o,
            k: verifier::E::new(k.c0, k.c1, 1),
        };
        let err = execute(&from_bytecode(prog, 200), &[], [w(7), w(11)])
            .err()
            .expect("the run must fail");
        assert_eq!(err.fault, Fault::KeccakInput { cell: o }, "{err}");
    }

    /// Keccak-256 of `input`, its first 18 bytes.
    fn th(input: &[u8]) -> [u8; 18] {
        primitives::hash::hash(input)[..18].try_into().unwrap()
    }

    /// `msg` padded to one block, then eight zero bytes.
    fn padded(msg: &[u8]) -> [u8; 144] {
        let mut b = [0u8; 144];
        b[..msg.len()].copy_from_slice(msg);
        b[msg.len()] ^= primitives::hash::PAD_FIRST;
        b[primitives::hash::RATE - 1] ^= primitives::hash::PAD_LAST;
        b
    }

    /// Eight bytes from `at`, little endian.
    fn limb(b: &[u8], at: usize) -> u64 {
        u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
    }

    /// The nine message cells holding the block `block` in the even layout, cell `c` its bytes `16c..16c + 16`, the
    /// limb with no lane `fill`.
    fn message_cells(block: &[u8; 144], fill: u64) -> [F192; 9] {
        std::array::from_fn(|c| match c {
            8 => F192::new(limb(block, 128), fill, 0),
            c => F192::new(limb(block, 16 * c), limb(block, 16 * c + 8), 0),
        })
    }

    /// The message cells of a row under `val`: `block`'s, zero at the values' bytes 40..76.
    fn value_cells(block: &[u8; 144], fill: u64) -> [F192; 9] {
        let mut b = *block;
        b[40..76].fill(0);
        message_cells(&b, fill)
    }

    /// Cells holding `bytes`, 16 to a cell.
    fn cells_of(bytes: &[u8]) -> Vec<F192> {
        bytes.chunks(16).map(|c| F192::new(limb(c, 0), limb(c, 8), 0)).collect()
    }

    /// A value slot holding `v`: its bytes at 0.., zeros to byte 32.
    fn slot(v: &[u8]) -> Vec<F192> {
        let mut b = [0u8; 32];
        b[..v.len()].copy_from_slice(v);
        cells_of(&b)
    }

    /// Rows reading values: two chain steps, each reading its value from a slot and byte 58's padding from a second,
    /// the first's value hinted and the second's the first's output, each placing its value at byte 0 of two fresh
    /// cells; a node reading a sibling and the second step's output, placing its value at byte 4 of two fresh cells;
    /// and an even row without values placing its value at byte 10 of two cells holding other bytes. Each writes its
    /// Keccak-256, and the proof verifies. An input bit a slot's read pins, flipped, does not verify.
    #[test]
    fn value_and_placed_rows_prove() {
        let pi = [w(7), w(11)];
        let bytes = |n: usize, seed: u32| -> Vec<u8> { (0..n as u32).map(|i| (i * seed + 5) as u8).collect() };
        // `P`, then the address fields.
        let prefix = |tag: u8| [&bytes(39, 13)[..], &[tag]].concat();
        let (x0, sib, around) = (bytes(18, 29), bytes(18, 31), bytes(32, 37));
        let s1 = th(&[&prefix(1)[..], &x0].concat());
        let s2 = th(&[&prefix(2)[..], &s1].concat());
        let node = th(&[&prefix(3)[..], &sib, &s2].concat());
        let even_msg = bytes(120, 41);
        let even = th(&even_msg);
        let step = |tag: u8, x: &[u8]| value_cells(&padded(&[&prefix(tag)[..], x].concat()), 0x5a5a);
        let (c1, c2) = (step(1, &x0), step(2, &s1));
        let c3 = value_cells(&padded(&[&prefix(3)[..], &sib, &s2].concat()), 0x5a5a);
        let c4 = message_cells(&padded(&even_msg), 0xdead);
        // A step's message cells hold no value byte and no padding there, byte 58's in its second slot; a node's
        // tail holds byte 76's padding.
        assert!(c1[3..8].iter().all(|c| c.is_zero()) && c1[2].c1 == 0);
        assert_eq!(c3[4], F192::new(0, 1 << 32, 0));
        let mut at4 = vec![0; 32];
        at4[4..22].copy_from_slice(&node);
        let mut at10 = around.clone();
        at10[10..28].copy_from_slice(&even);
        // Rows at message cells 20, 50, 70 and 96, each block in one window; the capacity and the even row's slots zero
        // cells from 12.
        let mut prog: Vec<Op> = (12..20).map(|c| set(c, F192::ZERO)).collect();
        for (cells, at) in [(&c1, 20), (&c2, 50), (&c3, 70), (&c4, 96)] {
            prog.extend(cells.iter().zip(at..).map(|(&c, o)| set(o, c)));
        }
        let slots = [
            (slot(&x0), 40),
            (slot(&[0x01]), 44),
            (slot(&sib), 80),
            (cells_of(&at10), 110),
        ];
        for (cells, at) in slots {
            prog.extend(cells.into_iter().zip(at..).map(|(c, o)| set(o, c)));
        }
        let row = |at: u32, x: [u32; 2], out, flags| Op::Keccak {
            m: [at, at + 1, at + 2, at + 3],
            tail: at + 4,
            b8: at + 8,
            cap: 12,
            out,
            x,
            flags,
        };
        let placed = |val, place| isa::KeccakFlags {
            out_two: true,
            val,
            place: Some(place),
            ..Default::default()
        };
        prog.extend([
            row(20, [40, 44], 46, placed(true, 0)),
            row(50, [46, 44], 60, placed(true, 0)),
            row(70, [80, 60], 82, placed(true, 4)),
            row(96, [16, 18], 110, placed(false, 10)),
        ]);
        while prog.len() < 63 {
            prog.push(set(120 + prog.len() as u32, F192::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        let program = from_bytecode(prog, 200);
        let exec = execute(&program, &[], pi).unwrap();
        let cells = |at: usize| vec![exec.mem.word(at), exec.mem.word(at + 1)];
        assert_eq!(cells(46), slot(&s1), "a chain step's value into fresh cells");
        assert_eq!(cells(60), slot(&s2), "the next step's value from the first's");
        assert_eq!(cells(82), cells_of(&at4), "a node at byte 4");
        assert_eq!(cells(110), cells_of(&at10), "an even row at byte 10");
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("the rows verify");
        // The node's input with bit 0 of lane 9 flipped, its write that input's output: the slot `x1`'s read pins it.
        let (mut exec, mut inputs) = run_with_inputs(&program, pi);
        inputs[2][9] ^= 1;
        let mut out = inputs[2];
        primitives::hash::keccak_f(&mut out);
        let value: Vec<u8> = out[..3].iter().flat_map(|l| l.to_le_bytes()).collect();
        at4[4..22].copy_from_slice(&value[..18]);
        for (k, c) in cells_of(&at4).into_iter().enumerate() {
            exec.mem.cell_mut(82 + k).word = c;
        }
        let (proof, _) = prove_with_inputs(&program, exec, &inputs, pi).unwrap();
        verify(&program, &pi, &proof).expect_err("a node off its slot verifies");
    }

    /// The last slot in a frame other than main's is an ordinary slot: the machine halts in the
    /// final STATE, so this program reaches the last slot at `fp = g`, executes the JUMP there,
    /// and halts on landing back in main's frame. Its five rows are exactly the walk the state
    /// link chains (§sec:state), so the verifier accepts the run the prover proves.
    #[test]
    fn halts_in_the_final_state() {
        let pi = [w(7), w(11)];
        let (last_pc, other_fp) = (F192::from(g_pow(7)), F192::from(g_pow(1)));
        let fill = Op::Xor { a: 0, b: 0, c: 0 };
        // The last slot is reached at `fp = g`, which is not main's, so it runs like any other.
        let program = |last| {
            let code = vec![
                set(2, F192::ONE),                // the jump condition, and main's fp
                set(3, last_pc),                  // the last slot's pc
                set(4, other_fp),                 // a frame pointer other than main's
                Op::Jump { oc: 2, od: 3, of: 4 }, // -> (g^7, g)
                fill,
                fill,
                fill,
                last, // at fp = g it reads cells 2, 3, 2, so -> (g^7, g^0): the final state
            ];
            from_bytecode(code, 8)
        };

        let jumping = program(Op::Jump { oc: 1, od: 2, of: 1 });
        let exec = execute(&jumping, &[], pi).expect("the run halts in the final state");
        assert_eq!(exec.cycles, 5, "three SETs and both JUMPs, the last slot's included");
        assert_eq!(exec.rows(), [0, 0, 3, 0, 2, 0], "XOR, MUL, SET, DEREF, JUMP, KECCAK");
        let (proof, _) = prove(&jumping, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&jumping, &pi, &proof).expect("the verifier accepts the run");

        // With the compiler's SET in the last slot the run has nowhere to go from there, its
        // successor g^8 being no bytecode address.
        let err = execute(&program(set(5, F192::ONE)), &[], pi)
            .err()
            .expect("the run must fail");
        assert!(matches!(err.fault, Fault::HaltOutsideMain { fp: 1 }), "{err}");
    }

    /// A `KECCAK` block across an aligned window of 16 cells faults: the capacity at cells `cap..cap + 4`, a value slot
    /// at `x..x + 2`, the output at `out..out + 2`.
    #[test]
    fn keccak_block_across_its_window_faults() {
        let run = |cap: u32, x: u32, out: u32| {
            let mut prog = vec![set(2, w(3))];
            prog.extend((cap..cap + 4).map(|c| set(c, F192::ZERO)));
            prog.extend((x..x + 2).map(|c| set(c, F192::ZERO)));
            let flags = isa::KeccakFlags {
                out_two: true,
                ..Default::default()
            };
            prog.push(keccak_at(cap, x, out, flags));
            // A power of two of instructions, the last the halt slot.
            prog.resize(16, set(2, w(3)));
            execute(&from_bytecode(prog, 48), &[], [w(1), w(2)])
                .err()
                .map(|e| e.fault)
        };
        assert_eq!(run(12, 40, 20), None);
        assert_eq!(run(14, 40, 20), Some(Fault::KeccakAcrossWindow { cell: 14, cells: 4 }));
        assert_eq!(run(12, 47, 20), Some(Fault::KeccakAcrossWindow { cell: 47, cells: 2 }));
        assert_eq!(run(12, 40, 31), Some(Fault::KeccakAcrossWindow { cell: 31, cells: 2 }));
    }

    /// A `KECCAK` of message cells 2, its `tail` the capacity's run, its slots `x` and `x + 2`'s cells.
    fn keccak_at(cap: u32, x: u32, out: u32, flags: isa::KeccakFlags) -> Op {
        Op::Keccak {
            m: [2, 2, 2, 2],
            tail: cap,
            b8: 2,
            cap,
            out,
            x: [x, x],
            flags,
        }
    }

    /// A full-word MUL: the E-product of two machine words.
    #[test]
    fn mul_full_word() {
        let x = F192::new(0x0123_4567_89ab_cdef, 0xfeed_face_dead_beef, 0x1111_2222_3333_4444);
        let y = F192::new(0x9999_aaaa_bbbb_cccc, 0x1357_9bdf_2468_ace0, 0x5555_6666_7777_8888);
        let prog = vec![
            set(2, x),
            set(3, y),
            Op::Mul { a: 2, b: 3, c: 4 },
            Op::Xor { a: 0, b: 0, c: 0 }, // sentinel (never executed)
        ];
        let program = from_bytecode(prog, 5);
        let pi = [w(1), w(2)];
        let exec = execute(&program, &[], pi).unwrap();
        assert_eq!(exec.mem.word(4), x * y, "MUL computes the E product");
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a full-word MUL verifies");
    }
}
