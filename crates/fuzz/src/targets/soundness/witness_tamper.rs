//! `soundness-witness-tamper`: the prover edits one or two words of its committed witness after building it and
//! proves the edited stack as if it were honest (`lean_vm_core::cpu::tamper`), in the base tier, which holds the hook.
//! The edit reaches the constraints a transcript forgery does not: the tables' row relations, the bus, the counts.
//!
//! A proof of an edited live row, memory word, count or Keccak state that verifies is a finding to triage (High),
//! unless the word is free in the relation, which is only noted: a padding row, a cell no access touches, a hint read
//! only under a condition. The prover may refuse or panic: a malicious prover owes nothing.

use super::draw;
use crate::{Ctx, Finding, Outcome, Source, catch};
use dispatch::{__with_tier, Tier};
use lean_vm_core::cpu::tamper;
use primitives::field::F64;
use std::cell::RefCell;
use std::rc::Rc;
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KECCAK_FILL_A_COL, KECCAK_FILL_B_COL, KECCAK_FILL_COL, KECCAK_PART_A_COL, KECCAK_PART_B_COL,
    MEMORY_2, MEMORY_FINAL_COUNTERS, N_TABLES, NUM_GLOBAL_COLUMNS, OP_JUMP, OP_KECCAK, TABLE_WIDTHS,
};

/// `JUMP`'s condition and its inverse hint `w`, local columns: `w` is free where the condition is zero.
const JUMP_COND: usize = 5;
const JUMP_W: usize = 12;

/// Whether the word at `row` of `column` may take any value in a valid witness: a `KECCAK` row's partial fills, which
/// only a placed write reads, and `JUMP`'s inverse hint where the condition is zero.
fn conditionally_free(column: usize, row: usize, stack: &[F64], windows: &[Option<(usize, usize)>]) -> bool {
    match table_of(column) {
        Some((OP_KECCAK, local)) => [
            KECCAK_PART_B_COL,
            KECCAK_PART_A_COL,
            KECCAK_FILL_COL,
            KECCAK_FILL_B_COL,
            KECCAK_FILL_A_COL,
        ]
        .contains(&local),
        Some((OP_JUMP, JUMP_W)) => {
            windows[GLOBAL_COLUMN_BASES[OP_JUMP] + JUMP_COND].is_some_and(|(cond, _)| stack[cond + row] == F64(0))
        }
        _ => false,
    }
}

/// Where an edit landed: its global column, the table and local column it belongs to, its row, and its words.
#[derive(Clone)]
struct Edit {
    column: usize,
    table: Option<(usize, usize)>,
    row: usize,
    /// The word may take any value: a padding row, a memory cell no access touches (its final count `g^0`, so its
    /// seed and its final pull cancel whatever it holds), or a conditionally free column.
    free: bool,
    before: u64,
    after: u64,
}

fn table_of(column: usize) -> Option<(usize, usize)> {
    (0..N_TABLES).find_map(|t| {
        let local = column.checked_sub(GLOBAL_COLUMN_BASES[t])?;
        (local < TABLE_WIDTHS[t]).then_some((t, local))
    })
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let Some(fixture) = honest.fixture else {
        return Ok(());
    };
    // The draws the edit makes once it sees the witness, taken now.
    let picks: Vec<u64> = (0..8).map(|_| src.u64()).collect();
    let (value, twice) = (src.below(5), src.chance(1, 4));
    let edits: Rc<RefCell<Vec<Edit>>> = Rc::default();
    let record = edits.clone();
    tamper::arm(Box::new(move |stack, windows, rows| {
        let placed: Vec<usize> = (0..windows.len()).filter(|&c| windows[c].is_some()).collect();
        let column = placed[picks[0] as usize % placed.len()];
        let (_, variables) = windows[column].unwrap();
        // Live rows half the time where the table has some.
        let table = table_of(column);
        let live_rows = table.map_or(1 << variables, |(t, _)| rows[t].min(1 << variables));
        let row = if live_rows > 0 && picks[1].is_multiple_of(2) {
            picks[2] as usize % live_rows
        } else {
            picks[2] as usize % (1 << variables)
        };
        let mut edit_at = |column: usize, row: usize, pick: u64| {
            let (offset, _) = windows[column].unwrap();
            let before = stack[offset + row].0;
            let after = match value {
                0 => before ^ (1 << (pick % 64)),
                1 => 0,
                2 => 1,
                3 => stack[offset + (pick as usize % (1 << windows[column].unwrap().1))].0,
                _ => pick,
            };
            stack[offset + row] = F64(after);
            let live = table_of(column).is_none_or(|(t, _)| row < rows[t]);
            let untouched = column <= MEMORY_2
                && windows[MEMORY_FINAL_COUNTERS].is_some_and(|(counts, _)| stack[counts + row] == F64(1));
            let free = !live || untouched || conditionally_free(column, row, stack, windows);
            record.borrow_mut().push(Edit {
                column,
                table: table_of(column),
                row,
                free,
                before,
                after,
            });
        };
        edit_at(column, row, picks[3]);
        if twice && let Some((t, _)) = table {
            // A second word of the same row, in another column of the table.
            let other = GLOBAL_COLUMN_BASES[t] + picks[4] as usize % TABLE_WIDTHS[t];
            if windows[other].is_some_and(|(_, v)| row < 1 << v) {
                edit_at(other, row, picks[5]);
            }
        }
    }));
    let proved = catch(|| {
        __with_tier(Tier::base, || {
            crate::honest::prove(
                &fixture.program,
                &fixture.witness,
                fixture.public_input,
                honest.log_inv_rate,
            )
        })
    });
    tamper::disarm();
    let edits = edits.borrow().clone();
    if edits.is_empty() || edits.iter().all(|e| e.before == e.after) {
        ctx.note("edit left the witness as it was");
        return Ok(());
    }
    let what = |e: &Edit| match e.table {
        Some((t, c)) => format!("table {t} column {c}"),
        None if e.column < NUM_GLOBAL_COLUMNS => format!("global column {}", e.column),
        None => format!("column {}", e.column),
    };
    let first = what(&edits[0]);
    let proof = match proved {
        Ok(Ok((proof, _))) => proof,
        Ok(Err(e)) => {
            ctx.note(format!(
                "tampering prover refused: {}",
                e.split(':').next().unwrap_or("")
            ));
            return Ok(());
        }
        Err((_, location)) => {
            ctx.note(format!("tampering prover panicked at {location}"));
            return Ok(());
        }
    };
    let shown: Vec<String> = (edits.iter())
        .map(|e| format!("{} row {}: {:#x} to {:#x}", what(e), e.row, e.before, e.after))
        .collect();
    let context = format!(
        "fixture {} at rate {}, edits {}",
        fixture.name,
        honest.log_inv_rate,
        shown.join(", ")
    );
    let bytecode = fixture.program.bytecode();
    let (verdict, replay) = crate::mutate_proof::walk_both(bytecode, &honest.public_input, &proof, &context)?;
    crate::mutate_proof::agree(&verdict, &replay, &context)?;
    match verdict {
        Err(error) => ctx.note(format!("edited {first} rejected {error:?}")),
        Ok(_) if edits.iter().all(|e| e.free) => ctx.note(format!("edited free word of {first} accepted")),
        Ok(_) => {
            return Err(Finding::high(
                format!("witness tamper: an edited {first} verifies"),
                context,
            ));
        }
    }
    Ok(())
}
