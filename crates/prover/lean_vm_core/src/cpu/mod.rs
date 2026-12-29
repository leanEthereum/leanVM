//! Whole-program assembly over GF(2^64) (`doc/leanvm/main.tex`): the instruction tables
//! sharing the state / memory / bytecode buses, bound to one field-valued
//! commitment and verified oracle-free. Addresses, the program counter, and read
//! counts are g-powers, so every increment is a free ×g. Machine-word arithmetic
//! is over `E = F192 = K[y]/(y³+y+1)` (XOR degree 1, MUL_NATIVE degree 2),
//! with each word carried by three committed `K = F64` limbs. `KECCAK` adds the
//! memory/state/bytecode plumbing for one Keccak-f sponge step whose relation
//! is discharged by the Keccak reduction (see [`crate::keccak`]). All
//! challenges and transcript scalars live in the same tower E.

use crate::leaf::{self, Block, ColumnClaim, Coord};
use crate::pcs;
use crate::table_sumcheck;
use crate::tables::{self, FillCtx, SEP_BYTECODE, SEP_MEM, SEP_STATE};
use crate::witness;
use fiat_shamir_prover::ProverState;
use primitives::field::{F64, F192, g_pow};
use verifier::layout::{
    BYTECODE_FINAL_COUNTERS, GLOBAL_COLUMN_BASES, KeccakColumn, MEMORY_0, MEMORY_1, MEMORY_2, MEMORY_FINAL_COUNTERS,
    N_COLUMNS, NUM_GLOBAL_COLUMNS, TABLE_WIDTHS, block_kappa_sources, keccak_column,
};

mod execute;
pub mod hints;
mod layout;
mod segments;
mod trace;
pub(crate) use execute::Cell;
pub use execute::{ExecError, Execution, Fault, Memory, execute};
use isa::Program;
pub use isa::{DerefMode, Op, Stats};
pub use layout::*;
pub(crate) use trace::{Drow, Jrow, Krow, Rows, Srow, Trace, Xrow};

/// Announce the prover's sizes (`log_mem`, every table's row count, the PCS rate) by
/// writing them onto the scalar stream, which binds them into the state and lets the
/// verifier reconstruct the layout, every table's height following from its rows. The
/// public statement (program + input) is not announced here; it seeds the transcript at
/// construction (the program's Fiat-Shamir IV). The boundary states are derived from the
/// program, so they need no binding.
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
    /// the prover's. A placed `KECCAK` write's kept bytes escape this check:
    /// [`Execution::unconstrained_reads`] says how the program pins them.
    UnconstrainedReads(Vec<u32>),
    /// The committed witness is `2^log_committed` words, outside the
    /// `2^MIN_STACKED_LOG..=2^MAX_STACKED_LOG` every verifier accepts
    WitnessOutOfRange { log_committed: usize },
    /// A proof-of-work grind found no nonce below [`fiat_shamir_prover::GRIND_TRIES`]: the specification's prover
    /// gives no proof.
    GrindFailed,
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
            Self::WitnessOutOfRange { log_committed } => write!(
                f,
                "the committed witness would be 2^{log_committed} words, outside the verifiable 2^{}..=2^{}",
                pcs::MIN_STACKED_LOG,
                pcs::MAX_STACKED_LOG
            ),
            Self::GrindFailed => write!(f, "{}", fiat_shamir_prover::GrindFailed),
        }
    }
}

impl std::error::Error for ProveError {}

/// Per side, which table (if any) owns each bus block, as `(table, column base)`.
type BlockOwners = [Vec<Option<(usize, usize)>>; 3];
/// Each table's `(column base, committed column count)` in the global schema.
type TableSpans = Vec<(usize, usize)>;

/// Blocks sourced from a table's height belong to it; the boundary, memory and
/// bytecode blocks belong to none and keep their own column claims at ζ.
fn block_owners(log_bytecode: usize, sides: [usize; 3]) -> BlockOwners {
    let src = block_kappa_sources(log_bytecode);
    let mut it = src
        .into_iter()
        .map(|(source, _)| source.checked_sub(2).map(|t| (t, GLOBAL_COLUMN_BASES[t])));
    sides.map(|n| it.by_ref().take(n).collect())
}

/// The bus's public wiring: per side which table owns each block, and each table's
/// column span. Derived from the program and the announced layout alone, so a
/// verifier builds the same one.
fn bus_wiring(program: &Program, l: &Layout) -> (BlockOwners, TableSpans) {
    let owners = block_owners(
        crate::log2_strict_usize(program.prog.len()),
        [l.push.len(), l.pull.len(), l.count.len()],
    );
    (owners, table_spans())
}

/// The table sumcheck carries every committed column of a table: the PCS opens each at its table's point.
fn table_spans() -> TableSpans {
    GLOBAL_COLUMN_BASES.into_iter().zip(TABLE_WIDTHS).collect()
}

/// The per-table inputs to the table sumcheck (§sec:air), in schema order: each
/// table's committed columns and its summand, its bus forms, one per tree, each weighted by
/// that tree's power of `ξ`, shared by every table.
fn table_inputs<'a>(
    taus: &[usize; tables::N_TABLES],
    bus: &leaf::BusProof,
    cols: &'a [&'a [F64]],
    spans: &[(usize, usize)],
    xi: F192,
) -> Vec<table_sumcheck::TableInput<'a>> {
    let pows = primitives::field::powers(xi, verifier::N_BUS_TREES);
    (taus.iter().zip(spans).enumerate())
        .map(|(t, (&tau, &(start, n)))| {
            let bus_forms = (0..verifier::N_BUS_TREES).map(|s| bus.forms[s][t].scaled(pows[s]));
            table_sumcheck::TableInput {
                tau,
                cols: &cols[start..start + n],
                form: leaf::BusForm::sum(bus_forms),
            }
        })
        .collect()
}

/// The KECCAK table's claims on its output and input words at its point, as the Keccak reduction's claims on the
/// permutation's output and on the committed block (`verifier`'s `keccak_claims`): the powers of one challenge
/// `r_word` weigh the words, output words first.
fn keccak_output_claim(ps: &mut ProverState, table_claims: &[table_sumcheck::Claims]) -> keccak_gkr::OutputClaim {
    use verifier::keccak::{INPUT_WORDS, OUTPUT_WORDS};
    let claims = &table_claims[verifier::layout::OP_KECCAK];
    let weights = primitives::field::powers(ps.sample(), OUTPUT_WORDS + INPUT_WORDS);
    let (out, input) = weights.split_at(OUTPUT_WORDS);
    let out_evals = &claims.evals[tables::keccakt::V_OUT..][..OUTPUT_WORDS];
    // A verifier helper's weights of the word weights `words`, in the prover's field.
    let scalars = |words: &[F192], weights: fn(&[verifier::E]) -> Vec<verifier::E>| -> Vec<F192> {
        let words: Vec<_> = words.iter().map(to_scalar).collect();
        weights(&words).into_iter().map(from_scalar).collect()
    };
    keccak_gkr::OutputClaim {
        instance: claims.chi.clone(),
        weights: scalars(out, verifier::keccak::output_weights),
        value: out.iter().zip(out_evals).map(|(&w, &v)| w * v).sum(),
        block_weights: scalars(input, verifier::keccak::input_weights),
    }
}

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
    let _span = tracing::info_span!("Prove", log_inv_rate).entered();
    if !(pcs::MIN_LOG_INV_RATE..=pcs::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate { log_inv_rate });
    }
    let (exec, keccak_blocks) = crate::stage!("Execute program", || {
        let mut keccak_blocks = crate::keccak::Blocks::default();
        let exec = execute::execute_with(program, witness, public_input, &mut keccak_blocks.0);
        (exec, keccak_blocks)
    });
    prove_execution(
        program,
        exec.map_err(ProveError::Execution)?,
        keccak_blocks,
        public_input,
        log_inv_rate,
    )
}

/// [`prove`] from a run and the lanes its `KECCAK` steps read.
fn prove_execution(
    program: &Program,
    exec: Execution,
    keccak_blocks: crate::keccak::Blocks,
    public_input: [F192; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), ProveError> {
    // A live value that came from outside the constraint system would make the proof
    // about a weaker statement than the program text, so it is refused here, on the one
    // path every proof takes, rather than left to whichever test happens to look.
    if !exec.unconstrained_reads.is_empty() {
        return Err(ProveError::UnconstrainedReads(exec.unconstrained_reads));
    }
    // The layout follows from the run's sizes alone: a run past the window is refused
    // before its witness is built.
    let layout = layout_of(
        crate::log2_strict_usize(program.prog.len()),
        crate::log2_strict_usize(exec.mem.len()),
        exec.trace.row_counts(),
    );
    if layout.shape.mu > pcs::MAX_STACKED_LOG {
        return Err(ProveError::WitnessOutOfRange {
            log_committed: layout.shape.mu,
        });
    }
    let cycles = exec.cycles;
    let mut w = crate::stage!("Build witness", || build(program, &exec, layout, keccak_blocks));
    let memory_used = exec.mem_used;
    drop(exec);
    let committed_size = w.committed_size();
    // The public statement (program digest + input) seeds the transcript, so
    // every challenge depends on the exact program and public input.
    let mut ps = ProverState::new(
        verifier::Digest(program.bytecode().fiat_shamir_iv()).words(),
        verifier::Digest(public_input_bytes(&public_input)).words(),
    );

    // Announce the prover's sizes, then commit and take the commitment's OOD sample, before any other challenge.
    announce_public(&mut ps, w.log_mem, w.layout.rows, log_inv_rate);
    let committed = crate::stage!("Commit", || {
        pcs::commit(&mut ps, &w.q, w.layout.shape, log_inv_rate)
    });

    // KECCAK (§keccak), single PCS: q_keccak is ALWAYS a column in `w.q` (the
    // KECCAK table is filled to the reduction's floor, so the proof shape is uniform
    // and there is no has/hasn't-KECCAK fork). The Keccak reduction's claims and
    // EVERY leanVM point claim are discharged together by ONE
    // WHIR over this commitment (below). Input lanes and output words bind through the
    // memory bus: their value columns route to q_keccak (inputs) and to the reduction's
    // output claim (outputs), so no separate pin claims are needed.
    let (owners, spans) = bus_wiring(program, &w.layout);
    // The columns are windows into `w.q`, so both stages read them in place: the
    // table sumcheck builds a table's few `E` state columns from them on the round
    // it joins and never writes the K-columns back.
    let (bus, table_claims) = {
        let l = &w.layout;
        let cols = w.columns();
        let bus = crate::stage!("Prove bus", || {
            leaf::prove_balance(
                &l.push,
                &l.pull,
                &l.count,
                &cols,
                program.stacked_bytecode(),
                &owners,
                &spans,
                &mut ps,
            )
        });
        let table_claims = crate::stage!("Table sumcheck", || {
            // One sumcheck for every table (§sec:air), at the bus GKR's ζ, whose leaf
            // claims give its target.
            let xi = ps.sample();
            table_sumcheck::prove(&table_inputs(&l.taus, &bus, &cols, &spans, xi), &bus.point, &mut ps)
        });
        (bus, table_claims)
    };
    // The table sumcheck was the virtual columns' last reader.
    drop(std::mem::take(&mut w.virt));

    // The PI binding (§sec:e2e-pi) transmits nothing: its claims are the public
    // input's limb lines at `r_pi`, which the verifier evaluates itself. `r_pi`
    // is still a challenge, squeezed after the commitment so the memory cannot
    // be chosen to fit it.
    let r_pi = ps.sample();
    let output = keccak_output_claim(&mut ps, &table_claims);
    let l = &w.layout;
    // Memory binds every step's input and output words. Their value columns have no
    // placement: the input lanes route to q_keccak through `slot_claims`, the virtual
    // columns' claims are the Keccak reduction's.
    let slots = finish_claims(l, bus.claims, &table_claims, r_pi, public_input);

    // Run the Keccak reduction over the witness rebuilt from q_keccak's input
    // states; it ends on a ring-switched claim on the committed `q_keccak`,
    // discharged by the PCS below in the SAME WHIR as every leanVM point claim.
    let keccak_reduction = w.keccak_reduction;
    let (offset, n_vars) = w.layout.window(QKECCAK);
    let q_keccak = &w.q[offset..][..1 << n_vars];
    let opening = crate::stage!("Keccak reduction", || {
        keccak_reduction.prove(&mut ps, q_keccak, &output)
    });
    let ring = opening.into_pcs_claims(offset);
    crate::stage!("PCS open", || { pcs::open(&mut ps, committed, w.q, &slots, &ring) })
        .map_err(|fiat_shamir_prover::GrindFailed| ProveError::GrindFailed)?;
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

/// Everything the PCS has to open, in the ORDER that feeds the batch's weights:
/// the bus's framework claims, then the table sumcheck's per-table column claims (less the
/// virtual `KECCAK` columns', which go to the Keccak reduction), then the three public-input limb
/// claims, each located in its committed slot. Every verifier assembles the same list in
/// the same order.
fn finish_claims(
    l: &Layout,
    bus_claims: Vec<ColumnClaim>,
    table_claims: &[table_sumcheck::Claims],
    r_pi: F192,
    public_input: [F192; 2],
) -> Vec<pcs::StackClaim> {
    let mut claims = bus_claims;
    claims.reserve(N_COLUMNS - NUM_GLOBAL_COLUMNS);
    for (t, table) in tables::tables().iter().enumerate() {
        for c in 0..table.n_committed_columns() {
            let col = GLOBAL_COLUMN_BASES[t] + c;
            if keccak_column(col).is_some_and(KeccakColumn::is_virtual) {
                continue; // the Keccak reduction's (`keccak_output_claim`)
            }
            claims.push(ColumnClaim {
                col,
                point: table_claims[t].chi.clone(),
                value: table_claims[t].evals[c],
            });
        }
    }
    claims.extend(bind_pi_claim(r_pi, public_input, l));
    slot_claims(l, claims)
}

/// The public-input binding (§sec:e2e-pi): each committed `MEM` limb at
/// `(r, 0,…,0)` must equal the line through that limb of `public_input[0]` and `public_input[1]`.
/// The public input is the statement, so both sides evaluate the lines
/// themselves and build byte-identical claims from their layouts; the prover
/// sends nothing.
fn bind_pi_claim(r: F192, public_input: [F192; 2], l: &Layout) -> [ColumnClaim; 3] {
    let [a, b] = public_input;
    let limbs = [(a.c0, b.c0), (a.c1, b.c1), (a.c2, b.c2)];
    let mut point = vec![F192::ZERO; l.window(MEMORY_0).1];
    point[0] = r;
    [MEMORY_0, MEMORY_1, MEMORY_2].map(|col| {
        let (x, y) = limbs[col - MEMORY_0];
        ColumnClaim {
            col,
            point: point.clone(),
            value: primitives::multilinear::interp_k(F64(x), F64(y), r),
        }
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
    let words = public_input.map(|half| [half.c0, half.c1]);
    let mut bytes = [0; 32];
    for (chunk, word) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(words.as_flattened()) {
        *chunk = word.to_le_bytes();
    }
    bytes
}

/// Verify a proof against the public statement (program + public input). The `verifier` crate does it: this only
/// builds its inputs.
pub fn verify(
    program: &Program,
    public_input: &[F192; 2],
    proof: &[u8],
) -> Result<verifier::Summary, verifier::VerifierError> {
    let _span = tracing::info_span!("Verify").entered();
    verifier::verify_execution(program.bytecode(), &public_input_bytes(public_input), proof)
}

/// Lift `ColumnClaim`s to located PCS claims: a claim on column `c` lives in
/// the slot at the column's offset, with the claim's point as the low point.
///
/// The columns `q_keccak` carries are virtual: they have no committed placement. A claim
/// `col(r) = v` on one (at the `n_log`-dim instance point `r`) is re-routed to the equal
/// `q_keccak` slot evaluation: an ordinary claim on the committed `QKECCAK` column at the
/// point whose low coords are `r` and whose next `SLOT_LOG` are the slot's bits. No
/// downstream special-casing: it folds into the one opening like every other point claim.
fn slot_claims(l: &Layout, claims: Vec<ColumnClaim>) -> Vec<pcs::StackClaim> {
    claims
        .into_iter()
        .map(|c| {
            // A KECCAK value column (always virtual): its bus claim at instance point
            // `c.point` is a claim on the slot's `2^n_log` words of QKECCAK.
            if let Some(KeccakColumn::Slot(slot)) = keccak_column(c.col) {
                return pcs::StackClaim::Point {
                    offset: l.window(QKECCAK).0 + (slot << c.point.len()),
                    low_point: c.point,
                    value: c.value,
                };
            }
            pcs::StackClaim::Point {
                offset: l.window(c.col).0,
                low_point: c.point,
                value: c.value,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Access counts are `u32`: every table commits more words a row than it makes accesses, so a run of
    /// `2^32` accesses commits more than `2^32` words, past the largest stack, which `prove_execution` refuses
    /// on the row counts alone.
    #[test]
    fn a_run_whose_counts_wrap_has_no_layout() {
        // Accesses a row, in table order: XOR, MUL, SET, DEREF, JUMP, KECCAK.
        let accesses = [3, 3, 1, 3, 3, crate::keccak::ROW_CELLS];
        for (table, per_row) in accesses.into_iter().enumerate() {
            assert!(crate::tables::tables()[table].n_committed_columns() > per_row);
            let mut rows = [0; crate::tables::N_TABLES];
            rows[table] = (1usize << 32).div_ceil(per_row);
            assert!(layout_of(1, 1, rows).shape.mu > pcs::MAX_STACKED_LOG);
        }
    }

    /// `SET` of a prover word.
    fn set(o: u32, k: F192) -> Op {
        Op::Set { o, k: to_scalar(&k) }
    }

    /// A K-embedded immediate (extension limbs zero).
    fn w(x: u64) -> F192 {
        F192::from(F64(x))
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
            src_files: Vec::new(),
        })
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
    /// state at 30..43 in the odd layout, nine `XOR`s add the second block's cells to its rate (cells 50..59), and the
    /// second block (odd, capacity cells 39..43) writes the digest at 60 and 61. The duplex step reads cells 2..10 and
    /// 38 as its rate, 39..43 as its capacity, and writes its state at 62..75.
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
            state: true,
            out_odd: true,
            ..flags
        };
        prog.push(keccak([2, 3, 4, 5], 6, 10, 19, 30, first));
        prog.extend((0..9).map(|c| Op::Xor {
            a: 30 + c,
            b: 10 + c,
            c: 50 + c,
        }));
        let second = isa::KeccakFlags {
            in_odd: true,
            two: true,
            ..flags
        };
        prog.push(keccak([50, 51, 52, 53], 54, 58, 39, 60, second));
        let duplex = isa::KeccakFlags { state: true, ..flags };
        prog.push(keccak([2, 3, 4, 5], 6, 38, 39, 62, duplex));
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
        // The duplex step's state, from its cells in the even layout: cells 2..10, 38, then 39..43.
        let even = verifier::layout::keccak_cell_lanes(false);
        let mut state = [0u64; primitives::hash::STATE_LANES];
        for (c, &(lo, hi)) in even.iter().enumerate() {
            let word = exec.mem.word(match c {
                0..8 => 2 + c,
                8 => 38,
                _ => 30 + c,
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
                exec.mem.word(62 + c),
                F192::new(limb(lo), limb(hi), 0),
                "state cell {c}"
            );
        }
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a two-block hash verifies");
        // The second block's input with a capacity bit flipped, its digest that input's.
        let (mut exec, mut blocks) = run(&program, pi);
        blocks.0[1][20] ^= 1;
        let mut out = blocks.0[1];
        primitives::hash::keccak_f(&mut out);
        exec.mem.cell_mut(60).word = F192::new(out[0], out[1], 0);
        exec.mem.cell_mut(61).word = F192::new(out[2], out[3], 0);
        assert!(refused(&program, exec, blocks, pi), "a capacity off its cells verifies");
    }

    /// The prover refuses the run (its bus does not balance), or the verifier its proof.
    fn refused(program: &Program, exec: Execution, blocks: crate::keccak::Blocks, pi: [F192; 2]) -> bool {
        let prove =
            std::panic::AssertUnwindSafe(|| prove_execution(program, exec, blocks, pi, crate::pcs::TEST_LOG_INV_RATE));
        std::panic::catch_unwind(prove).map_or(true, |proved| {
            proved.map_or(true, |(proof, _)| verify(program, &pi, &proof).is_err())
        })
    }

    /// A run of `program` and the lanes its `KECCAK` steps read.
    fn run(program: &Program, pi: [F192; 2]) -> (Execution, crate::keccak::Blocks) {
        let mut blocks = crate::keccak::Blocks::default();
        let exec = execute::execute_with(program, &[], pi, &mut blocks.0).unwrap();
        (exec, blocks)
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

    /// Keccak-256 of `input`, its first 20 bytes.
    fn th(input: &[u8]) -> [u8; 20] {
        primitives::hash::hash(input)[..20].try_into().unwrap()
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

    /// The message cells of a row under `val`: `block`'s, zero at the values' bytes 42..82.
    fn val_message_cells(block: &[u8; 144], fill: u64) -> [F192; 9] {
        let mut b = *block;
        b[42..82].fill(0);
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

    /// Rows reading values: two chain steps, each reading its value from a slot and byte 62's padding from a second,
    /// the first's value hinted and the second's the first's output, each placing its value at byte 0 of a fresh slot;
    /// a node reading a sibling and the second step's output, placing its value at byte 6 of two fresh cells; and an
    /// even row without values placing its value at byte 14 of three cells holding other bytes. Each writes its
    /// Keccak-256, and the proof verifies. An input bit a slot's read pins, flipped, does not verify.
    #[test]
    fn value_and_placed_rows_prove() {
        let pi = [w(7), w(11)];
        let bytes = |n: usize, seed: u32| -> Vec<u8> { (0..n as u32).map(|i| (i * seed + 5) as u8).collect() };
        // `P`, then the address fields.
        let prefix = |tag: u8| [&bytes(41, 13)[..], &[tag]].concat();
        let (x0, sib, around) = (bytes(20, 29), bytes(20, 31), bytes(48, 37));
        let s1 = th(&[&prefix(1)[..], &x0].concat());
        let s2 = th(&[&prefix(2)[..], &s1].concat());
        let node = th(&[&prefix(3)[..], &sib, &s2].concat());
        let even_msg = bytes(120, 41);
        let even = th(&even_msg);
        let step = |tag: u8, x: &[u8]| val_message_cells(&padded(&[&prefix(tag)[..], x].concat()), 0x5a5a);
        let (c1, c2) = (step(1, &x0), step(2, &s1));
        let c3 = val_message_cells(&padded(&[&prefix(3)[..], &sib, &s2].concat()), 0x5a5a);
        let c4 = message_cells(&padded(&even_msg), 0xdead);
        // A step's message cells hold no value byte and no padding there, byte 62's in its second slot; a node's tail
        // holds byte 82's padding.
        assert!(c1[3..8].iter().all(|c| c.is_zero()) && c1[2].c1 == limb(&[&prefix(1)[40..], &[0; 6]].concat(), 0));
        assert_eq!(c3[5], F192::new(1 << 16, 0, 0));
        let mut at6 = vec![0; 32];
        at6[6..26].copy_from_slice(&node);
        let mut at14 = around.clone();
        at14[14..34].copy_from_slice(&even);
        // Rows at message cells 120, 140, 160 and 180; the capacity and the even row's slots zero cells from 12.
        let mut prog: Vec<Op> = (12..20).map(|c| set(c, F192::ZERO)).collect();
        for (cells, at) in [(&c1, 120), (&c2, 140), (&c3, 160), (&c4, 180)] {
            prog.extend(cells.iter().zip(at..).map(|(&c, o)| set(o, c)));
        }
        let slots = [
            (slot(&x0), 40),
            (slot(&[0x01]), 42),
            (slot(&sib), 50),
            (cells_of(&at14), 100),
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
            val,
            place: Some(place),
            ..Default::default()
        };
        prog.extend([
            row(120, [40, 42], 46, placed(true, 0)),
            row(140, [46, 42], 60, placed(true, 0)),
            row(160, [50, 60], 82, placed(true, 6)),
            row(180, [16, 18], 100, placed(false, 14)),
        ]);
        while prog.len() < 63 {
            prog.push(set(200 + prog.len() as u32, F192::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        let program = from_bytecode(prog, 400);
        let exec = execute(&program, &[], pi).unwrap();
        let cells = |at: usize, n: usize| (at..at + n).map(|c| exec.mem.word(c)).collect::<Vec<_>>();
        assert_eq!(cells(46, 2), slot(&s1), "a chain step's value into a fresh slot");
        assert_eq!(cells(60, 2), slot(&s2), "the next step's value from the first's");
        assert_eq!(cells(82, 2), cells_of(&at6), "a node at byte 6");
        assert_eq!(
            cells(100, 3),
            cells_of(&at14),
            "an even row at byte 14, over three cells"
        );
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("the rows verify");
        // The node's input with bit 0 of lane 9 flipped, its write that input's output: the slot `x1`'s read pins it.
        let (mut exec, mut blocks) = run(&program, pi);
        blocks.0[2][9] ^= 1;
        let mut out = blocks.0[2];
        primitives::hash::keccak_f(&mut out);
        let value: Vec<u8> = out[..3].iter().flat_map(|l| l.to_le_bytes()).collect();
        at6[6..26].copy_from_slice(&value[..20]);
        for (k, c) in cells_of(&at6).into_iter().enumerate() {
            exec.mem.cell_mut(82 + k).word = c;
        }
        assert!(refused(&program, exec, blocks, pi), "a node off its slot verifies");
    }

    /// The last slot in a frame other than main's is an ordinary slot: the machine halts in the
    /// final STATE, so this program reaches the last slot at `fp = g`, executes the JUMP there,
    /// and halts on landing back in main's frame. Its five rows are exactly the walk the state
    /// bus balances (§sec:state), so the verifier accepts the run the prover proves.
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
        assert_eq!(
            exec.trace.row_counts(),
            [0, 0, 3, 0, 2, 0],
            "XOR, MUL, SET, DEREF, JUMP, KECCAK"
        );
        let (proof, _) = prove(&jumping, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&jumping, &pi, &proof).expect("the verifier accepts the run");

        // With the compiler's SET in the last slot the run has nowhere to go from there, its
        // successor g^8 being no bytecode address.
        let err = execute(&program(set(5, F192::ONE)), &[], pi)
            .err()
            .expect("the run must fail");
        assert!(matches!(err.fault, Fault::HaltOutsideMain { fp: 1 }), "{err}");
    }
}
