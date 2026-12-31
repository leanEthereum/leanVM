//! The table sumcheck (`NativeVm/Model/Tables.lean`).

use crate::buf::Buf;
use crate::bus::BusW;
use crate::data::{TABLE_CLAIM_COUNT, TABLES, WIDTH_CAP};
use crate::field::{EW, ONE, ZERO, dot, powers};
use crate::gkr::N_TREES;
use crate::layout::{FormBuf, LayoutW, MAX_TABLE_LOG, N_TABLES, evaluate, global_column_base, is_virtual_column};
use crate::stack::{CLAIM_CAP, ClaimsW, push_claim};
use crate::transcript::{TState, require};

/// `tablePointCap`: a table's point, at most `30` coordinates.
pub const TABLE_POINT_CAP: usize = MAX_TABLE_LOG;

// The bus's five claims precede the tables'.
const _: () = assert!(5 + TABLE_CLAIM_COUNT <= CLAIM_CAP);

/// `EvalsAt`'s entry: a table's point and its evaluations.
#[repr(C)]
pub struct TableEvalW {
    pub point: Buf<EW, TABLE_POINT_CAP>,
    pub values: Buf<EW, WIDTH_CAP>,
}

/// `tableWeights`: coordinate `v` contributes `1 + equality_point[v] + r_v` to a table taller
/// than `v`, `r_v` to the others.
#[inline(never)]
fn table_weights(heights: &[usize; N_TABLES], equality_point: &[EW], point: &[EW]) -> [EW; N_TABLES] {
    let mut weights = [ONE; N_TABLES];
    for (coord, &challenge) in point.iter().enumerate() {
        let equality = ONE + equality_point.get(coord).copied().unwrap_or(ZERO) + challenge;
        for (w, &h) in weights.iter_mut().zip(heights) {
            *w = *w * if coord < h { equality } else { challenge };
        }
    }
    weights
}

/// `tableTerms`: each table's evaluations read (`tableTermsStep`), its weighted forms added to the
/// final sum; each table's point and evaluations into `evals`.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn table_terms(
    t: &mut TState,
    form_powers: &[EW],
    point: &[EW],
    heights: &[usize; N_TABLES],
    forms: &[[FormBuf; 3]; N_TABLES],
    weights: &[EW; N_TABLES],
    evals: &mut [TableEvalW; N_TABLES],
) -> Option<EW> {
    let mut final_sum = ZERO;
    for (i, table) in TABLES.iter().enumerate() {
        let out = evals.get_mut(i)?;
        let evaluations = out.values.resize(table.width)?;
        t.read_scalars(evaluations)?;
        let row = forms.get(i)?;
        let mut form_values = [ZERO; 3];
        for (v, f) in form_values.iter_mut().zip(row) {
            *v = evaluate(f.terms(), evaluations);
        }
        final_sum = final_sum + *weights.get(i)? * dot(form_powers, &form_values);
        let h = *heights.get(i)?;
        out.point.set(point.get(..h).unwrap_or(point))?;
    }
    Some(final_sum)
}

/// `tableSumcheck`.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn table_sumcheck(
    t: &mut TState,
    heights: &[usize; N_TABLES],
    bus: &BusW,
    form_powers: &[EW],
    target: EW,
    evals: &mut [TableEvalW; N_TABLES],
) -> Option<()> {
    let n_rounds = heights.iter().fold(0, |m, &h| m.max(h));
    let mut challenges = [ZERO; TABLE_POINT_CAP];
    let challenges = challenges.get_mut(..n_rounds)?;
    let claim = t.sumcheck_plain(target, 4, challenges)?;
    challenges.reverse();
    let point = &*challenges;
    let weights = table_weights(heights, bus.point.as_slice(), point);
    let final_sum = table_terms(t, form_powers, point, heights, &bus.forms, &weights, evals)?;
    require(final_sum == claim)
}

/// **The table sumcheck** (`tablePhase`): each table's point and evaluations into `evals`.
#[inline(never)]
pub fn table_phase(t: &mut TState, layout: &LayoutW, bus: &BusW, evals: &mut [TableEvalW; N_TABLES]) -> Option<()> {
    let xi = t.sample_challenge();
    let mut form_powers = [ZERO; N_TREES];
    powers(xi, &mut form_powers);
    let target = dot(&form_powers, &bus.totals);
    table_sumcheck(t, &layout.table_log_heights, bus, &form_powers, target, evals)
}

/// `tableColumnClaims`: append each table claim except the virtual words, which `keccak_phase` binds.
#[inline(never)]
pub fn table_column_claims(evals: &[TableEvalW; N_TABLES], claims: &mut ClaimsW) -> Option<()> {
    for (t, e) in evals.iter().enumerate() {
        let base = global_column_base(t);
        for (column, &value) in e.values.as_slice().iter().enumerate() {
            let column = base + column;
            if !is_virtual_column(column) {
                push_claim(claims, column, e.point.as_slice(), value)?;
            }
        }
    }
    Some(())
}
