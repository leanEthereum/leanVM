//! `soundness-witness-tamper`: the prover edits one or two words of its committed witness after building it and
//! proves the edited stack as if it were honest (`lean_vm_core::cpu::tamper`), in the base tier, which holds the hook.
//! The edit reaches the constraints a transcript forgery does not: the tables' row relations, the bus, the counts.
//!
//! A proof of an edited live row, memory word, count or Keccak state that verifies is a finding to triage (High): it
//! is a hole unless the word is free in the relation (a hint read only under a condition, a cell no access touches).
//! An accepted edit of a padding row is only noted. The prover may refuse or panic: a malicious prover owes nothing.

use super::draw;
use crate::{Ctx, Finding, Outcome, Source, catch};
use dispatch::{__with_tier, Tier};
use lean_vm_core::cpu::tamper;
use primitives::field::F64;
use std::cell::RefCell;
use std::rc::Rc;
use verifier::layout::{GLOBAL_COLUMN_BASES, N_TABLES, NUM_GLOBAL_COLUMNS, TABLE_WIDTHS};

/// Where an edit landed: its global column, the table and local column it belongs to, its row, and whether the row is
/// one the run executed.
#[derive(Clone)]
struct Edit {
    column: usize,
    table: Option<(usize, usize)>,
    row: usize,
    live: bool,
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
            record.borrow_mut().push(Edit {
                column,
                table: table_of(column),
                row,
                live,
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
        Ok(_) if edits.iter().all(|e| !e.live) => ctx.note(format!("edited padding of {first} accepted")),
        Ok(_) => {
            return Err(Finding::high(
                format!("witness tamper: an edited {first} verifies"),
                context,
            ));
        }
    }
    Ok(())
}
