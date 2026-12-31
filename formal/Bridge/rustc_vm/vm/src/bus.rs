//! Phase 3: the bus (`NativeVm/Model/Bus.lean`).

use crate::buf::Buf;
use crate::data::{COUNT_BLOCKS, PULL_BLOCKS, PUSH_BLOCKS, TABLES};
use crate::field::{EW, GEN, ONE, ZERO, dot, eq_kernel, gpow, index_mle, multilinear_eval, padding_weight};
use crate::gkr::{BUS_POINT_CAP, GkrStateW, N_TREES, verify_gkr_grand_products};
use crate::layout::{
    BUS_BITS, BYTECODE_FINAL_COUNTERS, Block, FormBuf, LayoutW, MAX_LOG_STACK, MEMORY_0, MEMORY_1, MEMORY_2,
    MEMORY_FINAL_COUNTERS, N_TABLES, Placement, eq_above, evaluate, form_terms, stack_offsets, tuple_forms,
};
use crate::stack::{ClaimsW, push_claim};
use crate::transcript::{TState, require};

/// The most table blocks on a side, the push side's.
const MAX_BLOCKS: usize = PUSH_BLOCKS.len();

// Each push block is the size of a committed column; their total fits in the stack.
const _: () = {
    assert!(PULL_BLOCKS.len() <= MAX_BLOCKS && COUNT_BLOCKS.len() <= MAX_BLOCKS);
    assert!(4 + MAX_BLOCKS <= crate::layout::MAX_SIZES);
    assert!(MAX_LOG_STACK <= BUS_POINT_CAP);
};

/// `BusLayoutW`: a side's depth, the framework blocks' placements, the table blocks'.
#[repr(C)]
struct BusLayoutW {
    depth: usize,
    framework: Buf<Placement, 4>,
    tables: Buf<Placement, MAX_BLOCKS>,
}

/// `busLayout frameworkLogRows blocks`.
#[inline(never)]
fn bus_layout(framework_log_rows: &[usize], blocks: &[Block], layout: &LayoutW) -> Option<BusLayoutW> {
    let mut sizes = [0usize; 4 + MAX_BLOCKS];
    let n = framework_log_rows.len() + blocks.len();
    let sizes = sizes.get_mut(..n)?;
    let (head, tail) = sizes.split_at_mut_checked(framework_log_rows.len())?;
    for (slot, &s) in head.iter_mut().zip(framework_log_rows) {
        *slot = s;
    }
    for (slot, block) in tail.iter_mut().zip(blocks) {
        *slot = layout.block_rows(block.owner).0;
    }
    let mut offsets = [0u64; 4 + MAX_BLOCKS];
    let depth = stack_offsets(sizes, &mut offsets)?;
    let mut out = BusLayoutW {
        depth,
        framework: Buf {
            len: 0,
            items: [Placement::default(); 4],
        },
        tables: Buf {
            len: 0,
            items: [Placement::default(); MAX_BLOCKS],
        },
    };
    for (i, (&size, &offset)) in sizes.iter().zip(&offsets).enumerate() {
        let p = Placement {
            variable_count: size,
            index: offset,
        };
        if i < framework_log_rows.len() {
            out.framework.push(p)?
        } else {
            out.tables.push(p)?
        }
    }
    Some(out)
}

/// `BusAt`: the bus's result the later phases read, each table's form per side, the GKR point, the
/// totals, and the bytecode's point with the value the proof claims there, checked last.
/// The column claims go to the claims.
#[repr(C)]
pub struct BusW {
    pub forms: [[FormBuf; 3]; N_TABLES],
    pub point: Buf<EW, BUS_POINT_CAP>,
    pub totals: [EW; N_TREES],
    pub bytecode_point: Buf<EW, { BUS_POINT_CAP + BUS_BITS }>,
    pub bytecode_value: EW,
    /// Reused to assemble one block's form before adding it to the table's form.
    scratch: FormBuf,
}

/// Domain separators for the framework tuples.
const SEP_STATE: EW = ONE;
const SEP_MEM: EW = GEN;
const SEP_BYTECODE: EW = EW::new(4, 0, 0);

/// `inputLimbs`: the value limbs of the public input's two reads at `z`, each the line through the two halves'
/// limbs, whose top one is zero.
#[inline(never)]
fn input_limbs(public_input: &[u64; 4], z: EW) -> [EW; 3] {
    let line = |low: u64, high: u64| multilinear_eval(&[EW::of_k(low), EW::of_k(high)], &[z]);
    let [w0, w1, w2, w3] = *public_input;
    [line(w0, w2), line(w1, w3), ZERO]
}

/// `fingerprints`: the boundary state's, the public input reads', the memory cell's and the bytecode tuple's.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn fingerprints(
    weights: &[EW],
    input: &[EW; 3],
    input_index: &EW,
    memory: &[EW; 3],
    memory_index: &EW,
    bytecode_index: &EW,
    bytecode_share: EW,
    pc: EW,
    input_count: EW,
    memory_count: EW,
    bytecode_count: EW,
) -> [EW; 4] {
    let w = |n: usize| weights.get(..n).unwrap_or(weights);
    [
        dot(w(3), &[SEP_STATE, pc, ONE]),
        dot(
            w(6),
            &[SEP_MEM, *input_index, input_count, input[0], input[1], input[2]],
        ),
        dot(
            w(6),
            &[SEP_MEM, *memory_index, memory_count, memory[0], memory[1], memory[2]],
        ),
        dot(w(3), &[SEP_BYTECODE, *bytecode_index, bytecode_count]) + bytecode_share,
    ]
}

/// `blockForm`: `side_beta` plus the block's fingerprint, a tuple slot at a time, into `form`.
#[inline(never)]
fn block_form(block: &Block, side_weights: &[EW], side_beta: EW, form: &mut FormBuf) -> Option<()> {
    form.set_const(side_beta);
    for (slot, coordinate) in tuple_forms(block.tuple).enumerate() {
        form.add_scaled(form_terms(coordinate), side_weights.get(slot).copied().unwrap_or(ZERO))?;
    }
    Some(())
}

/// `accumulateSide`: the side's table blocks added to `forms`; the side's total.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn accumulate_side(
    forms: &mut [[FormBuf; 3]; N_TABLES],
    form: &mut FormBuf,
    side: usize,
    blocks: &[Block],
    layout: &LayoutW,
    side_layout: &BusLayoutW,
    framework_fingerprints: &[EW],
    side_weights: &[EW],
    side_beta: EW,
    point: &[EW],
    tree_value: EW,
) -> Option<EW> {
    let framework = side_layout.framework.as_slice();
    let mut known = ZERO;
    let mut ones_padding = ONE;
    for (&p, &fp) in framework.iter().zip(framework_fingerprints) {
        known = known + eq_above(p, point) * (side_beta + fp);
    }
    for &p in framework {
        ones_padding = ones_padding + eq_above(p, point);
    }
    let mut padding_rows = ZERO;
    for (&p, block) in side_layout.tables.as_slice().iter().zip(blocks) {
        let selector = eq_above(p, point);
        ones_padding = ones_padding + selector;
        block_form(block, side_weights, side_beta, form)?;
        let padding = TABLES.get(block.owner)?.padding();
        forms
            .get_mut(block.owner)?
            .get_mut(side)?
            .add_scaled(form.terms(), selector)?;
        let (log_rows, rows) = layout.block_rows(block.owner);
        let low = point.get(..log_rows).unwrap_or(point);
        padding_rows = padding_rows + selector * padding_weight(low, rows) * (evaluate(form.terms(), padding) + ONE);
    }
    Some(tree_value + known + ones_padding + padding_rows)
}

/// **Phase 3** (`verifyBusBalance`): the bus's result into `bus`, its five column claims appended
/// to `claims`.
#[inline(never)]
pub fn verify_bus_balance(
    t: &mut TState,
    layout: &LayoutW,
    public_input: &[u64; 4],
    bus: &mut BusW,
    claims: &mut ClaimsW,
) -> Option<()> {
    let framework_log_rows = [0, 1, layout.log_memory, layout.log_bytecode];
    let push_layout = bus_layout(&framework_log_rows, &PUSH_BLOCKS, layout)?;
    let pull_layout = bus_layout(&framework_log_rows, &PULL_BLOCKS, layout)?;
    let count_layout = bus_layout(&[], &COUNT_BLOCKS, layout)?;
    let mut slot_point = [ZERO; BUS_BITS];
    t.sample_challenges(&mut slot_point);
    let mut weights = [ZERO; 1 << BUS_BITS];
    eq_kernel(&slot_point, &mut weights)?;
    let beta = t.sample_challenge();
    let mut gkr = GkrStateW {
        values: [ZERO; N_TREES],
        point: Buf {
            len: 0,
            items: [ZERO; BUS_POINT_CAP],
        },
    };
    let count_root = verify_gkr_grand_products(t, push_layout.depth, &mut gkr)?;
    require(count_root != ZERO)?;
    let point = gkr.point.as_slice();
    let memory_low = point.get(..layout.log_memory).unwrap_or(point);
    let bytecode_low = point.get(..layout.log_bytecode).unwrap_or(point);
    let mut memory = [ZERO; 3];
    t.read_scalars(&mut memory)?;
    let memory_final = t.read_scalar()?;
    let bytecode_final = t.read_scalar()?;
    claims.clear();
    push_claim(claims, MEMORY_0, memory_low, memory[0])?;
    push_claim(claims, MEMORY_1, memory_low, memory[1])?;
    push_claim(claims, MEMORY_2, memory_low, memory[2])?;
    push_claim(claims, MEMORY_FINAL_COUNTERS, memory_low, memory_final)?;
    push_claim(claims, BYTECODE_FINAL_COUNTERS, bytecode_low, bytecode_final)?;
    // The program's share of a bytecode leaf: its value at `bytecode_low`, then the slot point.
    let value = t.read_scalar()?;
    bus.bytecode_point.set(bytecode_low)?;
    bus.bytecode_point.extend(&slot_point)?;
    bus.bytecode_value = value;
    // The public input's two reads, of cells `g^0` and `g^1` at count one.
    let input = input_limbs(public_input, point.first().copied().unwrap_or(ZERO));
    let input_index = index_mle(point.get(..1).unwrap_or(point));
    let memory_index = index_mle(memory_low);
    let bytecode_index = index_mle(bytecode_low);
    let fp = |pc, input_count, memory_count, bytecode_count| {
        fingerprints(
            &weights,
            &input,
            &input_index,
            &memory,
            &memory_index,
            &bytecode_index,
            value,
            pc,
            input_count,
            memory_count,
            bytecode_count,
        )
    };
    let pc_final = gpow((1u64 << layout.log_bytecode) - 1);
    for row in bus.forms.iter_mut() {
        for form in row.iter_mut() {
            form.clear();
        }
    }
    let tree = gkr.values;
    let total0 = accumulate_side(
        &mut bus.forms,
        &mut bus.scratch,
        0,
        &PUSH_BLOCKS,
        layout,
        &push_layout,
        &fp(ONE, gpow(1), ONE, ONE),
        &weights,
        beta,
        point,
        tree[0],
    )?;
    let total1 = accumulate_side(
        &mut bus.forms,
        &mut bus.scratch,
        1,
        &PULL_BLOCKS,
        layout,
        &pull_layout,
        &fp(pc_final, ONE, memory_final, bytecode_final),
        &weights,
        beta,
        point,
        tree[1],
    )?;
    let total2 = accumulate_side(
        &mut bus.forms,
        &mut bus.scratch,
        2,
        &COUNT_BLOCKS,
        layout,
        &count_layout,
        &[],
        &[ONE],
        ZERO,
        point,
        tree[2],
    )?;
    bus.point.set(point)?;
    bus.totals = [total0, total1, total2];
    Some(())
}
