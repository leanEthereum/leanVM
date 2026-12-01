//! The prover: leanVM's protocol over a circuit's tables, in the transcript order `verifier::circuit` walks.

use std::ops::Range;

use keccak256::STATE_LANES;
use lean_vm_core::constraints::{self, Air, Form};
use lean_vm_core::leaf::{self, Block, Coord};
use pcs::StackClaim;
use primitives::field::{F64, F128};
use primitives::transcript::ProverState;
use verifier::circuit::{Circuit, CircuitLayout, Column, Direction, Expr, Monomial, Table};
use verifier::layout::QKECCAK_SLOTS;

use crate::witness::CircuitWitness;

/// `log2` of the lanes of the level-0 commitment's leaves: the stack is committed in that many lane blocks.
const LOG_BATCH: usize = verifier::INITIAL_FOLDING_FACTOR;

/// Why no proof was made.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProveError {
    /// The circuit is not well formed.
    Malformed(String),
    /// The rate is not one the commitment supports.
    InvalidRate(usize),
    /// The stack is larger than the commitment takes.
    TooLarge,
}

impl std::fmt::Display for ProveError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed(why) => write!(f, "malformed circuit: {why}"),
            Self::InvalidRate(rate) => write!(f, "log_inv_rate {rate} is not supported"),
            Self::TooLarge => f.write_str("the committed witness is larger than the commitment takes"),
        }
    }
}

impl std::error::Error for ProveError {}

/// The sizes a proof spent.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Words committed, before the stack's pad to a power of two.
    pub committed_words: u64,
    /// The stack's log size.
    pub stack_log: usize,
    /// Per table, its name, active rows, log height and committed columns.
    pub tables: Vec<(String, u64, usize, usize)>,
    /// Leaves of the bus's push and pull trees.
    pub bus_leaves: u64,
    /// Permutations of the Keccak component.
    pub permutations: u64,
}

impl Stats {
    fn of(circuit: &Circuit, layout: &CircuitLayout) -> Self {
        let tables = circuit
            .tables
            .iter()
            .map(|t| {
                let committed = t.columns.iter().filter(|c| **c == Column::Committed).count();
                (t.name.clone(), t.rows, t.log_height, committed)
            })
            .collect();
        let bus_leaves = circuit
            .tables
            .iter()
            .map(|t| (t.flushes.len() as u64) << t.log_height)
            .sum::<u64>()
            + 1;
        Self {
            committed_words: layout.placed_words,
            stack_log: layout.stack_log,
            tables,
            bus_leaves,
            permutations: circuit.tables[circuit.keccak.table].rows,
        }
    }
}

/// A polynomial of a table as a bus coordinate over the global columns, table `t`'s from `base`.
fn coord(e: &Expr, base: usize) -> Coord {
    Coord::Sum(
        e.terms()
            .iter()
            .map(|&(m, c)| match m {
                Monomial::One => Coord::Const(F64(c.0)),
                Monomial::Linear(a) => Coord::Lin(F64(c.0), base + a),
                Monomial::Quadratic(a, b) => Coord::Quad(F64(c.0), base + a, base + b),
            })
            .collect(),
    )
}

/// `sum_i weights[i] * constraints[i]`, as a form over a table's columns.
fn identities(table: &Table, weights: &[F128]) -> Form {
    let mut form = Form::new(table.width());
    for (e, &w) in table.constraints.iter().zip(weights) {
        for &(m, c) in e.terms() {
            let c = w.mul_base(F64(c.0));
            match m {
                Monomial::One => form.constant += c,
                Monomial::Linear(a) => form.coeffs[a] += c,
                Monomial::Quadratic(a, b) => form.prods.push((a, b, c)),
            }
        }
    }
    form
}

/// Every column of every table, height `2^log_height`, as the bus and the table sumcheck read them: the committed
/// columns in the stack, the Keccak input lanes and the columns riding spare slots in `q_keccak`, and the structure
/// columns and output lanes in buffers of their own.
struct Columns {
    owned: Vec<Vec<F64>>,
    /// Per global column, where it is: `Ok(offset)` into the stack, `Err(i)` the owned buffer `i`.
    location: Vec<Result<usize, usize>>,
    heights: Vec<usize>,
}

impl Columns {
    fn views<'a>(&'a self, stack: &'a [F64]) -> Vec<&'a [F64]> {
        self.location
            .iter()
            .zip(&self.heights)
            .map(|(location, &n)| match *location {
                Ok(offset) => &stack[offset..offset + n],
                Err(i) => &self.owned[i][..],
            })
            .collect()
    }
}

/// Prove `circuit` satisfied by `witness` on `public_input`, at the commitment's rate `2^-log_inv_rate`.
///
/// # Errors
///
/// If the circuit is not well formed, the rate is unsupported, or the witness is too large to commit.
///
/// # Panics
///
/// If the witness has the wrong shape.
/// A witness that does not satisfy the circuit gives a proof that does not verify, and the checker says where.
pub fn prove(
    circuit: &Circuit,
    witness: &CircuitWitness,
    public_input: &[u8; 32],
    log_inv_rate: usize,
) -> Result<(verifier::Proof, Stats), ProveError> {
    prove_with_iv(circuit, circuit.fiat_shamir_iv(), witness, public_input, log_inv_rate)
}

/// The proof of a circuit whose Fiat-Shamir IV was computed beforehand, once per circuit: its proving key.
///
/// # Errors
///
/// If the circuit is not well formed, the rate is unsupported, or the witness is too large to commit.
///
/// # Panics
///
/// If the witness has the wrong shape.
#[tracing::instrument(name = "Prove circuit", skip_all, fields(circuit = %circuit.name))]
pub fn prove_with_iv(
    circuit: &Circuit,
    iv: verifier::Digest,
    witness: &CircuitWitness,
    public_input: &[u8; 32],
    log_inv_rate: usize,
) -> Result<(verifier::Proof, Stats), ProveError> {
    circuit.validate().map_err(|e| ProveError::Malformed(e.0))?;
    if !(verifier::MIN_LOG_INV_RATE..=verifier::MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(ProveError::InvalidRate(log_inv_rate));
    }
    let layout = CircuitLayout::new(circuit).map_err(|_| ProveError::TooLarge)?;
    let stats = Stats::of(circuit, &layout);
    let mu = layout.stack_log;
    let n_lanes = (layout.placed_words as usize).div_ceil(1 << (mu - LOG_BATCH)).max(1);

    // The global columns: table `t`'s from `bases[t]`.
    let bases: Vec<usize> = circuit
        .tables
        .iter()
        .scan(0, |next, t| {
            let base = *next;
            *next += t.width();
            Some(base)
        })
        .collect();
    let ranges: Vec<Range<usize>> = circuit
        .tables
        .iter()
        .zip(&bases)
        .map(|(t, &b)| b..b + t.width())
        .collect();

    let (mut stack, columns, reduction) = crate::stage!("Witness", || {
        let mut stack = parallel::filled(n_lanes << (mu - LOG_BATCH), F64::ZERO);
        let mut owned = Vec::new();
        let mut location = Vec::new();
        let mut heights = Vec::new();
        let mut reduction = None;
        for (t, table) in circuit.tables.iter().enumerate() {
            let n = 1usize << table.log_height;
            let rows = table.rows as usize;
            for (c, column) in table.columns.iter().enumerate() {
                heights.push(n);
                match (column, layout.placements[t][c]) {
                    (Column::Committed, Some(p)) => {
                        let window = &mut stack[p.index as usize..p.index as usize + n];
                        let values = &witness.tables[t].columns[c];
                        assert_eq!(values.len(), rows, "column {} of {} has one value a row", c, table.name);
                        for (slot, &v) in window.iter_mut().zip(values) {
                            *slot = F64(v);
                        }
                        window[rows..].fill(F64(table.padding[c].0));
                        location.push(Ok(p.index as usize));
                    }
                    (Column::KeccakIn(_), Some(p)) => location.push(Ok(p.index as usize)),
                    (Column::Structure(s), None) => {
                        location.push(Err(owned.len()));
                        owned.push(s.values(table.log_height).into_iter().map(F64).collect());
                    }
                    (Column::KeccakOut(l), None) => {
                        location.push(Err(owned.len()));
                        let mut lane: Vec<F64> = witness.keccak.iter().map(|call| F64(call.output[*l])).collect();
                        lane.resize(n, F64(table.padding[c].0));
                        owned.push(lane);
                    }
                    _ => unreachable!("the layout places the committed columns and the input lanes"),
                }
            }
            if circuit.keccak.table == t {
                let (q, _) = layout.keccak;
                assert_eq!(witness.keccak.len(), rows, "one Keccak row per call");
                let inputs: Vec<[u64; STATE_LANES]> = witness.keccak.iter().map(|call| call.input).collect();
                let states = &mut stack[q.index as usize..][..QKECCAK_SLOTS << table.log_height];
                reduction = Some(lean_vm_core::keccak::place(&inputs, states));
            }
        }
        (
            stack,
            Columns {
                owned,
                location,
                heights,
            },
            reduction.expect("a circuit has a Keccak table"),
        )
    });

    let mut ps = ProverState::new(iv.words(), verifier::Digest(*public_input).words());
    ps.add_scalar(F128::new(log_inv_rate as u64, 0));
    let committed = crate::stage!("Commit", || pcs::commit(&mut ps, &stack, mu, log_inv_rate));

    let cols = columns.views(&stack);
    // The bus: the public tuple, then each table's pushes, on the push tree; each table's pulls on the pull tree.
    let public = circuit.public_tuple(public_input).map(|k| Coord::Const(F64(k.0)));
    let mut push = vec![Block::full(0, public.to_vec())];
    let mut pull = Vec::new();
    for (t, table) in circuit.tables.iter().enumerate() {
        for flush in &table.flushes {
            let block = Block {
                kappa: table.log_height,
                rows: table.rows as usize,
                coords: flush.coords.iter().map(|e| coord(e, bases[t])).collect(),
                padding: Vec::new(),
                owner: Some(t),
                gate: flush.gate.map(|g| bases[t] + g),
            };
            match flush.direction {
                Direction::Push => push.push(block),
                Direction::Pull => pull.push(block),
            }
        }
    }
    let bus = crate::stage!("Prove bus", || {
        leaf::prove_balance_of([&push, &pull, &[]], &cols, &ranges, None, &mut ps)
    });

    let n_constraints: usize = circuit.tables.iter().map(|t| t.constraints.len()).sum();
    let n_powers = n_constraints + verifier::N_BUS_TREES;
    let table_claims = crate::stage!("Prove constraints", || {
        ps.grind(fiat_shamir::grinding_bits(n_powers as u128 - 1));
        let xi = ps.sample();
        let pows = primitives::field::powers(xi, n_powers);
        let mut offset = 0;
        let airs: Vec<Air> = circuit
            .tables
            .iter()
            .enumerate()
            .map(|(t, table)| {
                let ids = identities(table, &pows[offset..offset + table.constraints.len()]);
                offset += table.constraints.len();
                let forms = (0..verifier::N_BUS_TREES).map(|s| bus.forms[s][t].scaled(pows[n_constraints + s]));
                Air {
                    tau: table.log_height,
                    cols: &cols[ranges[t].clone()],
                    form: Form::sum(forms.chain([ids])),
                }
            })
            .collect();
        constraints::prove(&airs, &bus.point, &mut ps)
    });
    drop(cols);

    let k = circuit.keccak.table;
    let (q, _) = layout.keccak;
    let table = &circuit.tables[k];
    let mut lanes = [F128::ZERO; STATE_LANES];
    for (c, column) in table.columns.iter().enumerate() {
        if let Column::KeccakOut(l) = column {
            lanes[*l] = table_claims[k].evals[c];
        }
    }
    let output = keccak_gkr::OutputClaim {
        instance: table_claims[k].chi.clone(),
        lanes,
    };
    let q_keccak = &stack[q.index as usize..][..1 << q.variables];
    let openings = crate::stage!("Keccak reduction", || reduction.prove(&mut ps, q_keccak, &output));
    let (ring, outputs) = openings.into_pcs_claims(q.index as usize);
    // Every committed column at its table's point, ahead of the reduction's claim on the committed outputs.
    let mut claims: Vec<StackClaim> = Vec::new();
    for (t, table_claims) in table_claims.iter().enumerate() {
        for placement in layout.placements[t].iter().flatten() {
            claims.push(StackClaim {
                offset: placement.index as usize,
                low_point: table_claims.chi.clone(),
            });
        }
    }
    claims.extend(outputs);
    drop(columns);
    stack.shrink_to_fit();
    crate::stage!("PCS open", || pcs::open(&mut ps, committed, stack, &claims, &ring));
    Ok((ps.into_proof(), stats))
}
