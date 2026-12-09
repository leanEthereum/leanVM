//! Whole-program assembly over GF(2^64) (`doc/leanvm/main.tex`): the instruction tables
//! sharing the state / memory / bytecode buses, bound to one field-valued
//! commitment and verified oracle-free. Addresses, the program counter, and read
//! counts are g-powers, so every increment is a free ×g. Machine-word arithmetic
//! is over `E = F128 = K[y]/(y²+x·y+1)` (XOR degree 1, MUL_NATIVE degree 2),
//! with each word carried by two committed `K = F64` limbs. `KECCAK` adds the
//! memory/state/bytecode plumbing for one Keccak-f sponge step whose relation
//! is discharged by the Keccak reduction (see [`crate::keccak`]). All
//! challenges and transcript scalars live in the same tower E.

use crate::constraints;
use crate::leaf::{self, Block, ColumnClaim, Coord};
use crate::pcs;
use crate::tables::{self, FillCtx, FlushBuilder, SEP_BYTECODE, SEP_MEM, SEP_STATE};
use crate::transcript::ProverState;
use crate::witness;
use primitives::field::{F64, F128, g_pow};
use verifier::layout::{BYTECODE_FINAL_COUNTERS, MEMORY_0, MEMORY_1, MEMORY_FINAL_COUNTERS, NUM_GLOBAL_COLUMNS};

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
/// verifier reconstruct the layout, every table's height following from its rows
/// ([`layout::table_logs`]). The public statement (program + input) is not announced
/// here; it seeds the transcript at construction (the program's Fiat-Shamir IV). The boundary
/// states are derived from the program, so they need no binding.
fn announce_public(ps: &mut ProverState, log_mem: usize, rows: [usize; tables::N_TABLES], log_inv_rate: usize) {
    ps.add_scalar(F128::new(log_mem as u64, 0));
    for n in rows {
        ps.add_scalar(F128::new(n as u64, 0));
    }
    ps.add_scalar(F128::new(log_inv_rate as u64, 0));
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
    let sch = schema();
    let src = block_kappa_sources(log_bytecode);
    let mut it = src
        .into_iter()
        .map(|(source, _)| source.checked_sub(2).map(|t| (t, sch.base[t])));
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

/// The table sumcheck carries every committed column of a table, because its bus
/// forms reference the flushed ones and its constraint the rest.
fn table_spans() -> TableSpans {
    let sch = schema();
    tables::tables()
        .iter()
        .enumerate()
        .map(|(t, tb)| (sch.base[t], tb.n_committed_columns()))
        .collect()
}

/// The per-table inputs to the table sumcheck (§constraints), in schema order: each
/// table's committed columns and its summand as one form over them (its identities
/// weighted by its own `ξ`-range, its bus forms, one per tree, by the shared powers at
/// [`xi_form_base`]).
fn airs<'a>(
    taus: &[usize; tables::N_TABLES],
    bus: &leaf::BusProof,
    cols: &'a [&'a [F64]],
    spans: &[(usize, usize)],
    xi: F128,
) -> Vec<constraints::Air<'a>> {
    let base = xi_form_base();
    let pows = primitives::field::powers(xi, n_xi_powers());
    let offsets = constraints::xi_offsets(tables::tables().iter().map(|t| t.n_constraints()));
    tables::tables()
        .iter()
        .zip(taus.iter().zip(spans))
        .enumerate()
        .map(|(t, (&table, (&tau, &(start, n))))| {
            let identities = table.constraint(&pows[offsets[t]..][..table.n_constraints()]);
            let bus_forms = (0..verifier::N_BUS_TREES).map(|s| bus.forms[s][t].scaled(pows[base + s]));
            constraints::Air {
                tau,
                cols: &cols[start..start + n],
                form: leaf::BusForm::sum(bus_forms.chain([identities])),
            }
        })
        .collect()
}

/// Where the bus forms sit in the batch's `ξ`-powers: the last [`verifier::N_BUS_TREES`], one
/// per tree, AFTER every table's identity range, and shared by all tables rather than
/// one set per table. That sharing is what keeps the batch tied to the bus: with a common
/// `ξ^{base+s}` per tree, the batch's target is `Σ_s ξ^{base+s}·R_s` for
/// the trees' table shares `R_s`, which the verifier DERIVES from the leaf claims
/// (a mismatch fails its table sumcheck's terminal check). Were the
/// powers per table, the target
/// would not factor through the `R_s` and nothing would pin the tables' share of
/// the bus.
pub fn xi_form_base() -> usize {
    tables::tables().iter().map(|t| t.n_constraints()).sum()
}

/// The batch's `ξ`-powers: one per identity, then one per bus tree. Its error is their count less one over `|E|`.
pub fn n_xi_powers() -> usize {
    xi_form_base() + verifier::N_BUS_TREES
}

/// The KECCAK table's claims on its output words and on the previous row's output lanes, which the shift sumcheck
/// takes to the Keccak reduction's claim on the permutation's output.
fn keccak_output_claim(
    ps: &mut ProverState,
    table_claims: &[constraints::Claims],
    columns: &[&[F64]],
) -> keccak_gkr::OutputClaim {
    let claims = &table_claims[verifier::layout::OP_KECCAK];
    let base = schema().base[verifier::layout::OP_KECCAK];
    let out: Vec<&[F64]> = (0..verifier::keccak::OUTPUT_WORDS)
        .map(|w| columns[base + tables::keccakt::V_OUT + w])
        .collect();
    let inputs: Vec<&[F64]> = (0..verifier::keccak::INPUT_WORDS)
        .map(|v| columns[base + tables::keccakt::V_INW + v])
        .collect();
    let (instance, lanes, input_values) = crate::shift::prove_shift(ps, &claims.chi, &out, &inputs);
    keccak_gkr::OutputClaim {
        instance,
        lanes: lanes.try_into().expect("the output words"),
        input_values,
    }
}

/// Prove the program on the given public input and witness ([`execute`]): run it (witness generation),
/// then write the proof's bytes, everything the verifier reads. Returns the proof and the
/// run [`Stats`], or why no proof was made ([`ProveError`]). `log_inv_rate`
/// selects the PCS rate and is announced in the Fiat-Shamir transcript before
/// the commitment.
#[tracing::instrument(name = "Prove", skip_all, fields(log_inv_rate))]
pub fn prove(
    program: &Program,
    witness: &[(String, Vec<Vec<F128>>)],
    public_input: [F128; 2],
    log_inv_rate: usize,
) -> Result<(Vec<u8>, Stats), ProveError> {
    if !(pcs::MIN_LOG_INV_RATE..=pcs::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate { log_inv_rate });
    }
    let (exec, keccak_blocks) = crate::stage!("Execute program", || {
        crate::keccak::while_executing(|step| execute::execute_with(program, witness, public_input, step))
    });
    let exec = exec.map_err(ProveError::Execution)?;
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
        public_input,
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

    // Announce the prover's sizes, then commit and take the commitment's OOD sample, before sampling any other challenge.
    announce_public(&mut ps, w.log_mem, w.layout.rows, log_inv_rate);
    let committed = crate::stage!("Commit", || {
        pcs::commit(&mut ps, &w.q, w.layout.shape, log_inv_rate)
    });

    // KECCAK (§keccak), single PCS: q_keccak is ALWAYS a column in `w.q` (the
    // KECCAK table is filled to the reduction's floor, so the proof shape is uniform
    // and there is no has/hasn't-KECCAK fork). The Keccak reduction's claims and
    // EVERY leanVM point claim are discharged together by ONE
    // WHIR over this commitment (below). Input and output lanes bind through the
    // memory bus: their virtual value columns route to q_keccak (inputs) and to the
    // reduction's output claim (outputs), so no separate pin claims are needed.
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
        let table_claims = crate::stage!("Prove constraints", || {
            // One sumcheck for every table (§constraints).
            // The eq point is the bus GKR's ζ, not a fresh one: that is what lets the
            // batch settle the bus forms alongside the constraints.
            ps.grind(verifier::grinding_bits(n_xi_powers() as u128 - 1));
            let xi = ps.sample();
            constraints::prove(&airs(&l.taus, &bus, &cols, &spans, xi), &bus.point, &mut ps)
        });
        (bus, table_claims)
    };

    // The PI binding (§sec:e2e-pi) transmits nothing: its claims are the public
    // input's limb lines at `r_pi`, which the verifier evaluates itself. `r_pi`
    // is still a challenge, squeezed after the commitment so the memory cannot
    // be chosen to fit it. Its claims are lines in it, numerator one: no grind.
    let r_pi = ps.sample();
    let output = crate::stage!("Keccak shift", || {
        keccak_output_claim(&mut ps, &table_claims, &w.columns())
    });
    // The shift sumcheck was the output words' last reader.
    drop(std::mem::take(&mut w.virt));
    let l = &w.layout;
    // Memory binds every step's input and output words. Their value columns are
    // virtual: the inputs route to q_keccak through `slot_claims`, the outputs are
    // the reduction's claim on the permutation's output.
    let slots = finish_claims(l, bus.claims, &table_claims, r_pi);

    // Run the Keccak reduction over the witness rebuilt from q_keccak's input
    // states; it returns two claims on the committed `q_keccak`, discharged by the
    // PCS below in the SAME WHIR as every leanVM point claim: one ring-switched,
    // one appended to the point claims.
    let keccak_reduction = w.keccak_reduction;
    let witness::Placement { offset, n_vars } = w.layout.placements[QKECCAK];
    let q_keccak = &w.q[offset..][..1 << n_vars];
    let openings = crate::stage!("Keccak reduction", || {
        keccak_reduction.prove(&mut ps, q_keccak, &output)
    });
    let ring = openings.into_pcs_claims(offset);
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

/// Everything the PCS has to open, in the ORDER that feeds the batch's weights:
/// the bus's framework claims, then the table sumcheck's per-table column claims (less the
/// `KECCAK` output lanes', which go to the reduction), then the two public-input limb
/// claims, each located in its committed slot. Every verifier assembles the same list in
/// the same order.
fn finish_claims(
    l: &Layout,
    bus_claims: Vec<ColumnClaim>,
    table_claims: &[constraints::Claims],
    r_pi: F128,
) -> Vec<pcs::StackClaim> {
    let mut claims = bus_claims;
    let sch = schema();
    claims.reserve(sch.n - NUM_GLOBAL_COLUMNS);
    for (t, table) in tables::tables().iter().enumerate() {
        for c in 0..table.n_committed_columns() {
            let col = sch.base[t] + c;
            if keccak_value(col).is_some_and(KeccakLane::is_virtual) {
                continue; // the shift sumcheck's (`keccak_output_claim`), or the verifier's own
            }
            claims.push(ColumnClaim {
                col,
                point: table_claims[t].chi.clone(),
                value: table_claims[t].evals[c],
            });
        }
    }
    claims.extend(bind_pi_claim(r_pi, l));
    slot_claims(l, claims)
}

/// The public-input binding (§sec:e2e-pi): each committed `MEM` limb at
/// `(r, 0,…,0)` must equal the line through that limb of `pi[0]` and `pi[1]`.
/// The public input is the statement, so both sides evaluate the lines
/// themselves and build byte-identical claims from their layouts; the prover
/// sends nothing.
fn bind_pi_claim(r: F128, l: &Layout) -> [ColumnClaim; 2] {
    let [a, b] = l.pi;
    let limbs = [(a.c0, b.c0), (a.c1, b.c1)];
    let mut point = vec![F128::ZERO; l.placements[MEMORY_0].n_vars];
    point[0] = r;
    [MEMORY_0, MEMORY_1].map(|col| {
        let (x, y) = limbs[col - MEMORY_0];
        ColumnClaim {
            col,
            point: point.clone(),
            value: primitives::multilinear::interp_k(F64(x), F64(y), r),
        }
    })
}

/// A field element in the `verifier` crate's type, and back: the same limbs, no arithmetic.
pub fn to_scalar(value: &F128) -> verifier::E {
    verifier::E::new(value.c0, value.c1)
}

pub fn from_scalar(value: verifier::E) -> F128 {
    F128::new(value.c0, value.c1)
}

/// The statement as the 32 bytes the `verifier` crate takes: the two limbs of each half.
pub fn public_input_bytes(public_input: &[F128; 2]) -> [u8; 32] {
    verifier::Digest::from_halves(to_scalar(&public_input[0]), to_scalar(&public_input[1])).0
}

/// Verify a proof against the public statement (program + public input). The `verifier` crate does it: this only
/// builds its inputs.
#[tracing::instrument(name = "Verify", skip_all)]
pub fn verify(
    program: &Program,
    public_input: &[F128; 2],
    proof: &[u8],
) -> Result<verifier::Summary, verifier::VerifierError> {
    verifier::verify_execution(program.bytecode(), &public_input_bytes(public_input), proof)
}

/// Lift `ColumnClaim`s to located PCS claims: a claim on column `c` lives in
/// the slot at `placements[c].offset`, with the claim's point as the low point.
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
            if let Some(KeccakLane::Slot(slot)) = keccak_value(c.col) {
                return pcs::StackClaim::Point {
                    offset: l.placements[QKECCAK].offset + (slot << c.point.len()),
                    low_point: c.point,
                    value: c.value,
                };
            }
            pcs::StackClaim::Point {
                offset: l.placements[c.col].offset,
                low_point: c.point,
                value: c.value,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `SET` of a prover word.
    fn set(o: u32, k: F128) -> Op {
        Op::Set { o, k: to_scalar(&k) }
    }

    /// A K-embedded immediate (extension limb zero).
    fn w(x: u64) -> F128 {
        F128::new(x, 0)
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

    /// A two-block hash continued through a token, then the transcript's duplex step continuing it,
    /// and, with `reuse`, a third row continuing the first state again. The message is 200 bytes in cells 2..19,
    /// padded; the first block (fresh) writes its token at 22, an unrelated hash runs, the second block (odd,
    /// continued) writes the digest at 23 and 24 and a token at 25, the duplex step reads cells 2..10 as its rate
    /// and writes 26..29.
    fn chained_keccak_program(reuse: bool) -> (Program, Vec<u8>) {
        use primitives::hash::{PAD_FIRST, PAD_LAST};
        let msg: Vec<u8> = (0..200u32).map(|i| (i * 7 + 3) as u8).collect();
        let mut padded = msg.clone();
        padded.resize(272, 0);
        padded[200] ^= PAD_FIRST;
        padded[271] ^= PAD_LAST;
        let cells = padded
            .as_chunks::<16>()
            .0
            .iter()
            .map(|c| u128::from_le_bytes(*c).into());
        let mut prog: Vec<Op> = cells.enumerate().map(|(i, c)| set(2 + i as u32, c)).collect();
        prog.push(set(19, F128::ZERO));
        let keccak = |m: [u32; 6], run, b8, tok, out, flags| Op::Keccak {
            m,
            run,
            b8,
            tok,
            out,
            imm: 0,
            flags,
        };
        let flags = isa::KeccakFlags::default();
        prog.push(keccak(
            [2, 3, 4, 5, 6, 7],
            8,
            10,
            0,
            20,
            isa::KeccakFlags { more: true, ..flags },
        ));
        // An unrelated hash between the two blocks: the table moves it after the chain.
        prog.push(keccak(
            [3, 3, 3, 3, 3, 3],
            8,
            10,
            0,
            34,
            isa::KeccakFlags { w0: true, ..flags },
        ));
        let second = isa::KeccakFlags {
            in_odd: true,
            cont: true,
            w0: true,
            w1: true,
            more: true,
            ..flags
        };
        prog.push(keccak([10, 11, 12, 13, 14, 15], 16, 18, 22, 23, second));
        let duplex = isa::KeccakFlags {
            cont: true,
            w0: true,
            w1: true,
            more: true,
            ..flags
        };
        prog.push(keccak([2, 3, 4, 5, 6, 7], 8, 19, 25, 26, duplex));
        if reuse {
            prog.push(keccak(
                [2, 3, 4, 5, 6, 7],
                8,
                10,
                22,
                32,
                isa::KeccakFlags {
                    cont: true,
                    w0: true,
                    ..flags
                },
            ));
        }
        while prog.len() < 31 {
            prog.push(set(40 + prog.len() as u32, F128::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        (from_bytecode(prog, 80), msg)
    }

    /// A message hashed over two blocks through a token is its Keccak-256, the transcript's duplex step continues the
    /// state, and the proof verifies. A token continued twice is refused.
    #[test]
    fn keccak_chains_through_tokens() {
        let pi = [w(7), w(11)];
        let (program, msg) = chained_keccak_program(false);
        let exec = execute(&program, &[], pi).unwrap();
        let digest: Vec<u8> = [exec.mem.word(23), exec.mem.word(24)]
            .iter()
            .flat_map(|c| [c.c0, c.c1])
            .flat_map(u64::to_le_bytes)
            .collect();
        assert_eq!(digest, primitives::hash::hash(&msg).to_vec());
        let (proof, _) = prove(&program, &[], pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("a chained hash verifies");
        let refused = prove(&chained_keccak_program(true).0, &[], pi, crate::pcs::TEST_LOG_INV_RATE);
        assert!(
            matches!(refused, Err(ProveError::Execution(ref e)) if matches!(e.fault, Fault::NotAToken { .. })),
            "{:?}",
            refused.map(drop)
        );
    }

    /// The cell of 16 bytes.
    fn cell_of(b: &[u8]) -> F128 {
        let mut c = [0u8; 16];
        c[..b.len()].copy_from_slice(b);
        u128::from_le_bytes(c).into()
    }

    fn bytes_of(c: F128) -> [u8; 16] {
        let mut out = [0u8; 16];
        out[..8].copy_from_slice(&c.c0.to_le_bytes());
        out[8..].copy_from_slice(&c.c1.to_le_bytes());
        out
    }

    /// Keccak-256 of `input`, its first 18 bytes.
    fn th(input: &[u8]) -> [u8; 18] {
        primitives::hash::hash(input)[..18].try_into().unwrap()
    }

    /// `x^k v` in K.
    fn xk(v: u64, k: usize) -> u64 {
        (F64(v) * primitives::field::g_pow(k)).0
    }

    /// The flagged rows: a chain start (`start`, `kp`) and a step from it (`chain`), a right then a left Merkle parent
    /// from the previous row (`node_r`, `node_l`, shifts), a digest (`dig`), and a stream write (`sw`), each its
    /// Keccak-256, and the proof verifies. A cell whose bits a row's form pins to zero is refused when they are not.
    #[test]
    fn flagged_keccak_rows_prove() {
        let pi = [w(7), w(11)];
        let p: Vec<u8> = (0..18u8).map(|i| i * 13 + 5).collect();
        let v: Vec<u8> = (0..18u8).map(|i| i * 29 + 1).collect();
        let sib1: Vec<u8> = (0..18u8).map(|i| i * 31 + 7).collect();
        let sib2: Vec<u8> = (0..18u8).map(|i| i * 37 + 11).collect();
        let r: Vec<u8> = (0..18u8).map(|i| i * 41 + 3).collect();
        let (e, i, j) = (0x0102_0304u32, 5u32, 1u32);
        let adrs = |typ: u8, kp: u32, w2: u32, w3: u32| {
            let mut a = vec![0u8; 9];
            a.push(typ);
            a.extend(kp.to_be_bytes());
            a.extend(w2.to_be_bytes());
            a.extend(w3.to_be_bytes());
            a
        };
        let slot = |b: &[u8]| [cell_of(&b[..16]), cell_of(&b[16..])];
        let mut prog = vec![
            set(2, cell_of(&[&[0u8; 8][..], &p[..8]].concat())),
            set(3, cell_of(&p[8..])),
            set(4, w(u64::from(e))), // the key pair word: type 0, then e
            set(5, F128::ZERO),
            set(6, w(1 << 16)),
            set(7, F128::new(0, 0x80 << 56)),
            set(8, F128::ZERO),
            set(9, F128::ZERO),
            set(10, w(1 << 32)),
        ];
        let keccak = |m: [u32; 6], run, b8, tok, out, imm, flags| Op::Keccak {
            m,
            run,
            b8,
            tok,
            out,
            imm,
            flags,
        };
        let f = isa::KeccakFlags::default();
        let step_imm = |i: u32, j: u32| xk(u64::from(i), 24) ^ xk(u64::from(j), 56);
        let mut hints: std::collections::HashMap<u32, Vec<isa::RHint>> = Default::default();
        let free = |name: &str| vec![isa::RHint::KeccakFree { name: name.into() }];
        // A chain start, then a step from it.
        hints.insert(prog.len() as u32, free("start"));
        prog.push(keccak(
            [2, 3, 4, 5, 6, 5],
            8,
            7,
            0,
            20,
            step_imm(i, j),
            isa::KeccakFlags {
                in_odd: true,
                kp: true,
                start: true,
                more: true,
                ..f
            },
        ));
        prog.push(keccak(
            [2, 3, 4, 5, 6, 5],
            8,
            7,
            22,
            23,
            step_imm(i, j + 1),
            isa::KeccakFlags {
                in_odd: true,
                kp: true,
                chain: true,
                more: true,
                w0: true,
                w1: true,
                trunc: true,
                ..f
            },
        ));
        // A right parent at height 3 of the step's output, its left sibling hinted, then a left parent at height 4.
        let leaf = 0b1011_0100u32; // the node index bits
        let window = |z: usize| {
            let (wd, rr) = ((z - 1) / 8, (z - 1) % 8);
            let s = 7 - rr;
            let idx = leaf >> z;
            let big = leaf >> (8 * (wd + 1));
            let sub = idx & ((1 << s) - 1);
            let imm = xk((u64::from(z as u32) << 32) | u64::from(sub), 8 - s);
            (s as u8, idx, big, imm)
        };
        let (s3, i3, big3, imm3) = window(3);
        let (s4, i4, big4, imm4) = window(4);
        assert_eq!(big3, big4);
        prog.push(set(11, F128::new(1 << 25, xk(u64::from(big3), 8))));
        hints.insert(prog.len() as u32, free("sib"));
        prog.push(keccak(
            [2, 3, 11, 5, 5, 10],
            8,
            7,
            25,
            26,
            imm3,
            isa::KeccakFlags {
                in_odd: true,
                node_r: true,
                shift: Some(s3),
                more: true,
                ..f
            },
        ));
        hints.insert(prog.len() as u32, free("sib"));
        prog.push(keccak(
            [2, 3, 11, 5, 5, 10],
            8,
            7,
            28,
            29,
            imm4,
            isa::KeccakFlags {
                in_odd: true,
                node_l: true,
                shift: Some(s4),
                w0: true,
                w1: true,
                trunc: true,
                ..f
            },
        ));
        // A digest: R free, then 114 bytes from cells.
        let mut dig_in = r.clone();
        dig_in.extend((0..114u8).map(|i| i.wrapping_mul(3) ^ 0x5a));
        dig_in.extend([0x01, 0, 0, 0x80]);
        let lanes_from = |a: usize| cell_of(&dig_in[a..a + 16]);
        let d1 = {
            let mut b = dig_in[16..32].to_vec();
            b[0] = 0;
            b[1] = 0;
            cell_of(&b)
        };
        prog.extend([
            set(40, d1),
            set(41, lanes_from(32)),
            set(42, lanes_from(48)),
            set(43, lanes_from(64)),
            set(44, lanes_from(80)),
            set(45, lanes_from(96)),
            set(46, lanes_from(112)),
            set(47, cell_of(&dig_in[128..136])),
        ]);
        hints.insert(prog.len() as u32, free("r"));
        prog.push(keccak(
            [0, 40, 41, 42, 43, 44],
            45,
            47,
            0,
            50,
            0,
            isa::KeccakFlags {
                dig: true,
                w0: true,
                w1: true,
                trunc: true,
                ..f
            },
        ));
        // A stream write at byte 6 of two hinted cells, from a chain start.
        // The cells already hold the stream, the step's bytes included: the write pins them.
        let around: Vec<u8> = (0..32u8).map(|i| i * 5 + 9).collect();
        let s0 = th(&[&p[..], &adrs(0, e, i, 0), &v[..]].concat());
        let mut expect = around.clone();
        expect[6..24].copy_from_slice(&s0);
        prog.extend([set(60, cell_of(&expect[..16])), set(61, cell_of(&expect[16..]))]);
        hints.insert(prog.len() as u32, free("start"));
        prog.push(keccak(
            [2, 3, 4, 5, 6, 5],
            8,
            7,
            0,
            60,
            step_imm(i, 0),
            isa::KeccakFlags {
                in_odd: true,
                kp: true,
                start: true,
                w0: true,
                w1: true,
                sw: Some(3),
                ..f
            },
        ));
        while prog.len() < 63 {
            prog.push(set(70 + prog.len() as u32, F128::ONE));
        }
        prog.push(Op::Xor { a: 0, b: 0, c: 0 }); // sentinel
        let program_of = |prog: Vec<Op>| {
            Program::from(isa::CompiledProgram {
                prog,
                hints: hints.clone(),
                main_frame: 140,
                fn_ranges: Vec::new(),
                src_lines: Vec::new(),
            })
        };
        let program = program_of(prog.clone());
        let witness = vec![
            ("start".to_string(), vec![slot(&v).to_vec(), slot(&v).to_vec()]),
            ("sib".to_string(), vec![slot(&sib1).to_vec(), slot(&sib2).to_vec()]),
            ("r".to_string(), vec![slot(&r).to_vec()]),
        ];
        let exec = execute(&program, &witness, pi).unwrap();
        let step = |jj: u32, x: &[u8]| th(&[&p[..], &adrs(0, e, i, jj), x].concat());
        let s1 = step(j, &v);
        let s2 = step(j + 1, &s1);
        let digest = |at: usize| -> Vec<u8> {
            [bytes_of(exec.mem.word(at)), bytes_of(exec.mem.word(at + 1))].concat()[..18].to_vec()
        };
        assert_eq!(digest(23), s2.to_vec(), "chain");
        let node = |z: u32, idx: u32, l: &[u8], rr: &[u8]| th(&[&p[..], &adrs(2, 0, z, idx), l, rr].concat());
        let n3 = node(3, i3, &sib1, &s2);
        let n4 = node(4, i4, &n3, &sib2);
        assert_eq!(digest(29), n4.to_vec(), "nodes");
        assert_eq!(digest(50), th(&dig_in[..132]).to_vec(), "digest");
        assert_eq!(step(0, &v), s0);
        assert_eq!(
            [bytes_of(exec.mem.word(60)), bytes_of(exec.mem.word(61))].concat(),
            expect,
            "stream write"
        );
        let (proof, _) = prove(&program, &witness, pi, crate::pcs::TEST_LOG_INV_RATE).unwrap();
        verify(&program, &pi, &proof).expect("the flagged rows verify");
        // A set bit where a row's form pins zeros: the start's free bytes of lane 7 (cell 6), the left parent's
        // sibling bytes of lane 9 (cell 10), the digest's free bytes of lane 2 (cell 40), the stream write's
        // unused limb (cell 2).
        for (o, row) in [(6, "start"), (10, "node_l"), (40, "dig"), (2, "sw")] {
            let mut forged = prog.clone();
            let Some(Op::Set { k, .. }) = forged
                .iter_mut()
                .find(|op| matches!(op, Op::Set { o: at, .. } if *at == o))
            else {
                unreachable!()
            };
            k.c0 ^= 1;
            let refused = execute(&program_of(forged), &witness, pi).err().map(|e| e.fault);
            assert_eq!(refused, Some(Fault::KeccakInput { cell: o }), "{row}");
        }
    }

    /// The last slot in a frame other than main's is an ordinary slot: the machine halts in the
    /// final STATE, so this program reaches the last slot at `fp = g`, executes the JUMP there,
    /// and halts on landing back in main's frame. Its five rows are exactly the walk the state
    /// bus balances (§sec:state), so the verifier accepts the run the prover proves.
    #[test]
    fn halts_in_the_final_state() {
        let pi = [w(7), w(11)];
        let (last_pc, other_fp) = (F128::from(g_pow(7)), F128::from(g_pow(1)));
        let fill = Op::Xor { a: 0, b: 0, c: 0 };
        // The last slot is reached at `fp = g`, which is not main's, so it runs like any other.
        let program = |last| {
            let code = vec![
                set(2, F128::ONE),                // the jump condition, and main's fp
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
        let err = execute(&program(set(5, F128::ONE)), &[], pi)
            .err()
            .expect("the run must fail");
        assert!(matches!(err.fault, Fault::HaltOutsideMain { fp: 1 }), "{err}");
    }
}
