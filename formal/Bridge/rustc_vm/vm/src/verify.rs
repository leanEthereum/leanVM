//! The verifier (`NativeVm/Model/Verify.lean`): the seed, the walk, the end check.

use crate::buf::Buf;
use crate::bus::{BusW, verify_bus_balance};
use crate::field::{EW, Scaled};
use crate::keccak::{State, keccak_f};
use crate::keccak_gkr::{KeccakOutW, KeccakScratch, keccak_phase};
use crate::layout::{LayoutW, N_TABLES, read_announced_sizes};
use crate::program::{BLOCK_LOG, Program};
use crate::ring_switch::{RingW, ring_switch};
use crate::stack::{ClaimsW, EqClaimW, commit_stack, read_ood};
use crate::tables::{TableEvalW, public_input_phase, table_column_claims, table_phase};
use crate::transcript::{TState, require};
use crate::whir::{ScalesW, WhirW, verify_stacked_opening};

/// `seed`: Keccak-f of the IV, the public input, zeros.
#[inline(never)]
pub fn seed(iv: &[u64; 4], public_input: &[u64; 4]) -> State {
    let mut state = [0u64; 25];
    state[..4].copy_from_slice(iv);
    state[4..8].copy_from_slice(public_input);
    keccak_f(&mut state);
    state
}

/// The working area: the regions of `workRegionWords` (`Bridge/NativeVm/Entry/Data.lean`), in its order. The
/// transcript lives on the stack and the opened rows are read in place in the proof; `scaled` is the
/// table of the products by one scalar.
#[repr(C)]
pub struct Work {
    pub layout: LayoutW,
    pub ood: EqClaimW,
    pub bus: BusW,
    pub evals: [TableEvalW; N_TABLES],
    pub claims: ClaimsW,
    pub keccak: KeccakOutW,
    pub ring: RingW,
    pub scales: ScalesW,
    pub whir: WhirW,
    pub scratch: KeccakScratch,
    /// The eq table of the bytecode point's low coordinates.
    pub low: [EW; 1 << BLOCK_LOG],
    /// Refilled wherever one scalar multiplies many values.
    pub scaled: Scaled,
}

/// **The walk** (`verifyExecution`).
#[inline(never)]
fn verify_execution(t: &mut TState, program: Program, public_input: &[u64; 4], w: &mut Work) -> Option<()> {
    // 1] memory log-size, table row counts, and the WHIR rate
    let log_inverse_rate = read_announced_sizes(t, program.len(), &mut w.layout)?;
    let layout = &w.layout;
    // 2] the stack's commitment, and its out-of-domain sample
    commit_stack(t, layout.stack_log, layout.stack_lanes, log_inverse_rate)?;
    read_ood(t, layout.stack_log, &mut w.ood)?;
    // 3] the bus
    verify_bus_balance(t, layout, &mut w.bus, &mut w.claims)?;
    // 4] the table sumcheck, and the tables' column claims
    table_phase(t, layout, &w.bus, &mut w.evals)?;
    table_column_claims(&w.evals, &mut w.claims)?;
    // 5] the public input
    public_input_phase(t, layout, public_input, &mut w.claims)?;
    // 6] KECCAK validity, by GKR over the rounds
    keccak_phase(t, layout, &w.evals, &mut w.scratch, &mut w.scaled, &mut w.keccak)?;
    // 7] ring switching, then one opening of the stack for every claim with a placement
    ring_switch(t, &w.keccak.slices, &mut w.ring)?;
    verify_stacked_opening(
        t,
        layout,
        log_inverse_rate,
        &w.ring,
        &w.keccak,
        &w.claims,
        &w.ood,
        &mut w.scales,
        &mut w.whir,
    )?;
    // 8] the bus's bytecode claim, last: a pass over the bytecode
    require(program.evaluate(w.bus.bytecode_point.as_slice(), &mut w.low, &mut w.scaled)? == w.bus.bytecode_value)
}

/// **The verifier** (`verify`): the walk from the seed, accepting when it ends with the cursors
/// met, nothing of the proof left unread.
#[inline(never)]
pub fn verify(program: Program, public_input: &[u64; 4], proof: &[u8], w: &mut Work) -> bool {
    let mut t = TState::new(seed(&program.iv(), public_input), proof);
    match verify_execution(&mut t, program, public_input, w) {
        Some(()) => t.proof.is_empty(),
        None => false,
    }
}

/// `EW` and `Buf` appear in `Work`'s field types.
const _: Option<Buf<EW, 0>> = None;
