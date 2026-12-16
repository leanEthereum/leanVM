//! Bus balance and decomposition, then the table sumcheck.

use crate::field::E;
use crate::layout::{
    BUS_BITS, BYTECODE_FINAL_COUNTERS, BusBlock, Form, KECCAK_MIN_STEPS_LOG, Layout, MEMORY_0, MEMORY_1, MEMORY_2,
    MEMORY_COLUMNS, MEMORY_FINAL_COUNTERS, SEP_BYTECODE, SEP_MEM, SEP_STATE, Table, constant, gpow,
};
use crate::multilinear::{
    Placement, dot, eq_eval, eq_kernel, index_mle, multilinear_eval, padding_weight, poly_eval, stack_offsets,
};
use crate::transcript::{Transcript, sumcheck};
use crate::{StackClaim, VerifierError, require};

/// The trees the bus GKR batches, in its order: push, pull, then the count tree, weighing the count alone at `beta = 0`.
pub const N_TREES: usize = 3;

/// The zerocheck reads at least zeta's first two coordinates, the last layer's `y`.
const _: () = assert!(KECCAK_MIN_STEPS_LOG >= 2);

/// The batched GKR over the [`N_TREES`] trees. It reads the push and pull trees' one root, then the count root; then
/// each layer from the root down: the combiner, the sumcheck rounds (each its coefficients and its challenge), every
/// tree's children, and `y`. Returns the count root, the point zeta and the trees' leaf values there.
fn verify_gkr_grand_products(depth: usize, transcript: &mut Transcript) -> Result<(E, Vec<E>, Vec<E>), VerifierError> {
    let (shared, count) = (transcript.next_scalar()?, transcript.next_scalar()?);
    let mut values = vec![shared, shared, count];
    let mut point: Vec<E> = Vec::new();

    let mut layer = depth;
    while layer > 0 {
        // Two levels a step. An odd depth starts with one.
        let step = if layer % 2 == 1 { 1 } else { 2 };
        // The combiner batches the trees' claims.
        let combiner = transcript.sample();
        let claim = poly_eval(&values, combiner);
        // The product is degree 2^step, so one more coefficient than that per round.
        let equalities: Vec<Option<E>> = point.iter().copied().map(Some).collect();
        let (x, claim) = sumcheck(transcript, claim, (1 << step) + 1, &equalities)?;

        let children = (0..N_TREES)
            .map(|_| transcript.next_scalars(1 << step))
            .collect::<Result<Vec<_>, _>>()?;
        if transcript.checked() {
            let products: Vec<E> = children.iter().map(|child| child.iter().product()).collect();
            require(claim == poly_eval(&products, combiner), VerifierError::GkrLayer(layer))?;
        }

        // `y`: the last layer's are zeta's first coordinates, which the table sumcheck's zerocheck also reads.
        let y = transcript.samples(step);
        values = children
            .iter()
            .map(|child| multilinear_eval(child, &y))
            .collect::<Result<_, _>>()?;
        point = [y, x].concat();
        layer -= step;
    }

    Ok((count, point, values))
}

/// Where a side's blocks sit in the stacked leaf cube. Split by kind because framework coordinates are
/// public, so the verifier evaluates their fingerprints outright, while a table's stay symbolic until its sumcheck.
struct BusLayout {
    depth: usize,              // log2 of the padded cube, so how many layers the side's GKR walks
    framework: Vec<Placement>, // the blocks no table owns, stacked first: boundary state, memory, bytecode (none on the count side)
    tables: Vec<Placement>,    // one per block a table owns, in the side's own block order
}

pub(crate) fn framework_log_rows(log_memory: usize, log_bytecode: usize) -> [usize; 3] {
    [0, log_memory, log_bytecode] // state, memory, bytecode
}

pub(crate) fn bus_block_sizes(framework_log_rows: &[usize], blocks: &[BusBlock]) -> Vec<usize> {
    framework_log_rows
        .iter()
        .copied()
        .chain(blocks.iter().map(|block| block.log_rows))
        .collect()
}

fn bus_layout(framework_log_rows: &[usize], blocks: &[BusBlock]) -> BusLayout {
    let sizes = bus_block_sizes(framework_log_rows, blocks);
    let (offsets, depth) = stack_offsets(&sizes);
    let mut framework: Vec<Placement> = sizes
        .iter()
        .zip(offsets)
        .map(|(&variables, index)| Placement { variables, index })
        .collect();
    let tables = framework.split_off(framework_log_rows.len());
    BusLayout {
        depth,
        framework,
        tables,
    }
}

pub struct ColumnClaim {
    pub column: usize,
    pub point: Vec<E>,
    pub value: E,
}

impl ColumnClaim {
    /// `None` for a column nothing commits, whose claim never reaches the stack. A memory column's claim, on the column
    /// zero past its cells, weighs each of its pieces by the piece's selector, and a table column stacked as runs, zero
    /// past them, each run by its own.
    pub fn on_stack(&self, layout: &Layout) -> Option<StackClaim<'static>> {
        let pieces: Option<Vec<(u64, Placement)>> = if self.column < MEMORY_COLUMNS {
            Some(
                layout
                    .memory
                    .iter()
                    .map(|piece| (piece.first, piece.placement(self.column)))
                    .collect(),
            )
        } else {
            layout.runs[self.column].clone()
        };
        if let Some(pieces) = pieces {
            let pieces: Vec<(E, Vec<E>)> = (pieces.into_iter())
                .map(|(first, block)| {
                    let low = &self.point[..block.variables];
                    let selector = Placement {
                        variables: block.variables,
                        index: first,
                    }
                    .eq_above(&self.point);
                    (selector, block.stack_point(low, layout.stack_log))
                })
                .collect();
            let weight = move |x: &[E]| {
                pieces
                    .iter()
                    .map(|(selector, point)| *selector * eq_eval(point, x))
                    .sum()
            };
            return Some((Box::new(weight), self.value));
        }
        let point = layout.placements[self.column]?.stack_point(&self.point, layout.stack_log);
        Some((Box::new(move |x| eq_eval(&point, x)), self.value))
    }
}

/// One bus tree: its blocks, their layout, its framework blocks' leaf values at zeta, its tuple weights and its beta.
type Side<'a> = (&'a [BusBlock], &'a BusLayout, Vec<E>, &'a [E], E);

pub struct BusResult {
    pub claims: Vec<ColumnClaim>,
    pub bytecode_point: Vec<E>, // where the bytecode sumcheck leaves the stacked bytecode: zeta's low coordinates, then its point
    pub bytecode_value: E,      // the value the proof claims there, checked last
    pub point: Vec<E>,          // the GKR point zeta, which the table sumcheck reuses
    pub forms: Vec<Vec<Form>>,  // forms[table][tree]
    pub totals: Vec<E>,         // what the tables owe each tree, derived
}

/// The bus, in the proof's order: the fingerprint `(weights, beta)`, a weight per tuple slot; the batched GKR;
/// the framework blocks' committed columns at zeta; the bytecode's share and its sumcheck.
pub fn verify_bus_balance(layout: &Layout, transcript: &mut Transcript) -> Result<BusResult, VerifierError> {
    let framework_log_rows = framework_log_rows(layout.log_memory, layout.log_bytecode);
    let push_layout = bus_layout(&framework_log_rows, &layout.push);
    let pull_layout = bus_layout(&framework_log_rows, &layout.pull);
    let count_layout = bus_layout(&[], &layout.count);
    // Each push block is the size of a committed column, so the tree is no deeper than the stack.
    debug_assert!(push_layout.depth <= layout.stack_log);

    let weights = transcript.samples(1 << BUS_BITS);
    let beta = transcript.sample();
    let (count_root, point, tree_values) = verify_gkr_grand_products(push_layout.depth, transcript)?;
    if transcript.checked() {
        require(count_root != E::ZERO, VerifierError::BusCountZero)?;
    }

    // The framework blocks' committed columns, in the order the trees first
    // name them: the memory image on push, then each array's final count on pull.
    let memory_low = &point[..layout.log_memory];
    let bytecode_low = &point[..layout.log_bytecode];
    let memory = transcript.next_scalars(3)?;
    let memory_final = transcript.next_scalar()?;
    let bytecode_final = transcript.next_scalar()?;
    let claim = |column: usize, point: &[E], value: E| ColumnClaim {
        column,
        point: point.to_vec(),
        value,
    };
    let mut claims: Vec<ColumnClaim> = [MEMORY_0, MEMORY_1, MEMORY_2]
        .map(|column| claim(column, memory_low, memory[column]))
        .into();
    claims.push(claim(MEMORY_FINAL_COUNTERS, memory_low, memory_final));
    claims.push(claim(BYTECODE_FINAL_COUNTERS, bytecode_low, bytecode_final));
    // The memory blocks flush their first `memory_cells` rows, a piece of the memory columns at a time, and hold 1
    // past them: `memory_rows` is the weight of the rows that flush, `memory_index` the index column's share there.
    let selectors: Vec<E> = layout.memory.iter().map(|piece| piece.selector(memory_low)).collect();
    let memory_rows = selectors.iter().copied().sum::<E>();
    let memory_index = (layout.memory.iter().zip(&selectors))
        .map(|(piece, &selector)| selector * gpow(piece.first) * index_mle(&memory_low[..piece.variables]))
        .sum::<E>();
    let bytecode_index = index_mle(bytecode_low);

    // The program's share of a bytecode leaf, `sum_x weights[x] P(bytecode_low, x)` over the stacked bytecode's slots,
    // then a sumcheck over `x`, its low bit first, down to one evaluation of `P`, the claim an aggregate defers,
    // checked last.
    let bytecode_share = transcript.next_scalar()?;
    let (slot_point, claim) = sumcheck(transcript, bytecode_share, 3, &[None; BUS_BITS])?;
    let bytecode_value = transcript.next_scalar()?;
    let bytecode_point = [bytecode_low, &slot_point].concat();
    if transcript.checked() {
        require(
            claim == dot(&eq_kernel(&slot_point), &weights) * bytecode_value,
            VerifierError::BytecodeShare,
        )?;
    }

    // The three framework blocks' leaves at zeta, beta plus their tuples, each its coordinates weighted by the slots'
    // weights; slots past the ones named are zero. A side differs only here: push seeds each array at count one, pull
    // finalizes it with the committed final count and ends at the last pc. Both boundaries sit in frame 0. The memory
    // block's leaves past its cells are 1, and its committed columns' claims are on the columns zero there.
    let framework = |pc: E, memory_count: E, bytecode_count: E| {
        vec![
            beta + dot(&weights[..3], &[SEP_STATE, pc, gpow(0)]),
            memory_rows * beta
                + dot(
                    &weights[..6],
                    &[
                        SEP_MEM * memory_rows,
                        memory_index,
                        memory_count,
                        memory[0],
                        memory[1],
                        memory[2],
                    ],
                )
                + E::ONE
                + memory_rows,
            beta + dot(&weights[..3], &[SEP_BYTECODE, bytecode_index, bytecode_count]) + bytecode_share,
        ]
    };

    let final_pc = gpow((1 << layout.log_bytecode) - 1); // the execution ends at the bytecode's last instruction
    let sides: [Side; N_TREES] = [
        (
            &layout.push,
            &push_layout,
            framework(gpow(0), memory_rows, E::ONE),
            &weights,
            beta,
        ),
        (
            &layout.pull,
            &pull_layout,
            framework(final_pc, memory_final, bytecode_final),
            &weights,
            beta,
        ),
        (&layout.count, &count_layout, vec![], &[E::ONE], E::ZERO), // The count channel owns no framework block and weighs its count alone, at beta = 0.
    ];

    let mut totals = Vec::new(); // what remains to be proven by the next table sumcheck
    let mut forms = vec![vec![Form::default(); N_TREES]; layout.tables.len()];
    for (side, (blocks, side_layout, framework_leaves, side_weights, side_beta)) in sides.into_iter().enumerate() {
        let framework_selectors: Vec<E> = side_layout.framework.iter().map(|p| p.eq_above(&point)).collect();
        let table_selectors: Vec<E> = side_layout.tables.iter().map(|p| p.eq_above(&point)).collect();
        let known = dot(&framework_selectors, &framework_leaves);
        // A table's blocks stay symbolic: they accumulate into the form its sumcheck settles over its own columns.
        // That form is summed over the padding rows too, whose leaves hold 1 instead: the difference is public.
        let mut padding_rows = E::ZERO;
        for (&selector, block) in table_selectors.iter().zip(blocks) {
            let form = &mut forms[block.owner][side];
            let mut block_form = constant(side_beta);
            for (slot, coordinate) in block.coordinates.iter().enumerate() {
                block_form.add_scaled(coordinate, side_weights[slot]); // the fingerprint, one tuple slot at a time
            }
            form.add_scaled(&block_form, selector);
            let padding = &layout.tables[block.owner].padding;
            let weight = padding_weight(&point[..block.log_rows], block.rows);
            padding_rows += selector * weight * (block_form.evaluate(padding) + E::ONE);
        }
        // The leaves outside every block hold 1.
        let ones_padding = framework_selectors.into_iter().chain(table_selectors).sum::<E>() + E::ONE;
        totals.push(tree_values[side] + known + ones_padding + padding_rows); // what the forms owe: the GKR value, less framework and padding
    }

    Ok(BusResult {
        claims,
        bytecode_point,
        bytecode_value,
        point,
        forms,
        totals,
    })
}

/// Where the bus forms' xi-powers start in the table sumcheck's batch: after every table's constraints, one power each,
/// then one power per bus tree, shared by every table. Shared, the batch's target is `sum_s xi^(base + s) * total_s`,
/// which the verifier derives from the trees' leaf claims: a power per table would not factor through the trees'
/// totals, and nothing would pin the tables' share of the bus.
pub fn xi_form_base(tables: &[Table]) -> usize {
    tables.iter().map(Table::n_constraints).sum()
}

/// The batch's xi-powers: one per constraint, then one per bus tree. The batch is degree their count less one in xi.
pub fn n_xi_powers(tables: &[Table]) -> usize {
    xi_form_base(tables) + N_TREES
}

/// Where each table's range of xi-powers starts: the tables' constraints in table order, from power 0. For the provers
/// and the guest: `table_sumcheck` walks the same ranges with a cursor.
pub fn xi_offsets(tables: &[Table]) -> Vec<usize> {
    let mut start = 0;
    tables
        .iter()
        .map(|table| {
            start += table.n_constraints();
            start - table.n_constraints()
        })
        .collect()
}

/// A table's point, and its columns' evaluations there.
pub type TableEvaluations = (Vec<E>, Vec<E>);

pub fn table_sumcheck(
    tables: &[Table],
    table_log_heights: &[usize],
    bus_forms: &[Vec<Form>],
    constraint_powers: &[E],
    form_powers: &[E],
    equality_point: &[E],
    target: E,
    transcript: &mut Transcript,
) -> Result<Vec<TableEvaluations>, VerifierError> {
    let n_rounds = table_log_heights.iter().copied().max().unwrap_or(0);
    let (challenges, claim) = sumcheck(transcript, target, 4, &vec![None; n_rounds])?;
    let point: Vec<E> = challenges.into_iter().rev().collect();
    let mut weights = vec![E::ONE; tables.len()];
    for (variable, &challenge) in point.iter().enumerate() {
        let equality = E::ONE + equality_point[variable] + challenge;
        for (index, &height) in table_log_heights.iter().enumerate() {
            weights[index] *= if height > variable { equality } else { challenge };
        }
    }

    let mut rows = Vec::with_capacity(tables.len());
    for (table, &height) in tables.iter().zip(table_log_heights) {
        let point = point[..height].to_vec();
        let values = transcript.next_scalars(table.width())?;
        rows.push((point, values));
    }
    if transcript.checked() {
        let mut terminal = E::ZERO;
        let mut cursor = 0;
        for (((table, (_, evaluations)), forms), &weight) in tables.iter().zip(&rows).zip(bus_forms).zip(&weights) {
            let n_constraints = table.n_constraints();
            let summand = dot(
                &constraint_powers[cursor..cursor + n_constraints],
                &(table.constraints)(evaluations),
            );
            let form_values: Vec<E> = forms.iter().map(|form| form.evaluate(evaluations)).collect();
            terminal += weight * (summand + dot(form_powers, &form_values));
            cursor += n_constraints;
        }
        require(terminal == claim, VerifierError::TableSumcheckTerminal)?;
    }
    Ok(rows)
}
