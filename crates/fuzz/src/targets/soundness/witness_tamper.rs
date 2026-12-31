//! `soundness-witness-tamper`: the prover edits one or two words of its committed witness after building it and
//! proves the edited stack as if it were honest (`lean_vm_core::cpu::tamper`), in the base tier, which holds the hook.
//! The edit reaches the constraints a transcript forgery does not: the tables' row relations, the bus, the counts.
//!
//! A word some valid witness may hold anything in is never edited ([`free`] gives the reason, which a case notes when
//! every word it draws is free). So a proof of an edited witness that verifies is a hole (High, to triage). The prover
//! may refuse or panic: a malicious prover owes nothing.

use super::draw;
use crate::source::Rng;
use crate::{Ctx, Finding, Outcome, Source, catch};
use dispatch::{__with_tier, Tier};
use lean_vm_core::cpu::tamper;
use primitives::field::F64;
use std::cell::RefCell;
use std::rc::Rc;
use verifier::keccak::{FLAG_SLOT, PART_A_SLOT, PART_B_SLOT};
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KECCAK_CNT, KECCAK_FILL_A_COL, KECCAK_FILL_B_COL, KECCAK_FLAG_PLACE, KECCAK_FLAG_STATE,
    KECCAK_READ_CELLS, KECCAK_STATE_CELLS, MEMORY_2, MEMORY_FINAL_COUNTERS, N_TABLES, NUM_GLOBAL_COLUMNS, OP_JUMP,
    OP_KECCAK, QKECCAK, TABLE_WIDTHS, placed_cells,
};

/// `JUMP`'s condition and its inverse hint `w`, local columns.
const JUMP_COND: usize = 5;
const JUMP_W: usize = 12;
/// The placed writes, flags `KECCAK_FLAG_PLACE + c` of `F` for `place = 2c`.
const PLACES: usize = 8;

/// The table and local column of a global column.
fn table_of(column: usize) -> Option<(usize, usize)> {
    (0..N_TABLES).find_map(|t| {
        let local = column.checked_sub(GLOBAL_COLUMN_BASES[t])?;
        (local < TABLE_WIDTHS[t]).then_some((t, local))
    })
}

/// Why word `row` of `column` may hold anything in a valid witness, if it may: the stack, the columns' windows into it
/// and each table's rows give the row's other words.
fn free(
    column: usize,
    row: usize,
    stack: &[F64],
    windows: &[Option<(usize, usize)>],
    rows: &[usize],
) -> Option<&'static str> {
    let word = |column: usize, row: usize| windows[column].map(|(offset, _)| stack[offset + row].0);
    if let Some((t, _)) = table_of(column)
        && row >= rows[t]
    {
        return Some("a padding row");
    }
    // A memory cell no access touches ends at count `g^0`: its seed and its final pull carry the same value and
    // cancel. Cells 0 and 1 hold the public input, which two boundary reads bind.
    if column <= MEMORY_2 && row >= 2 && word(MEMORY_FINAL_COUNTERS, row) == Some(1) {
        return Some("a memory cell no access touches");
    }
    // The KECCAK row's flag word, from its slot of q_keccak, and whether the row writes under `state` or a placed
    // write of three cells.
    let steps = windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + KECCAK_FILL_A_COL].map_or(0, |(_, v)| 1 << v);
    let flags = |row: usize| word(QKECCAK, FLAG_SLOT * steps + row).unwrap_or(u64::MAX);
    let placed = |f: u64| f >> KECCAK_FLAG_PLACE & ((1 << PLACES) - 1);
    let state = |f: u64| f >> KECCAK_FLAG_STATE & 1 == 1;
    let three = |f: u64| (0..PLACES).any(|c| placed(f) >> c & 1 == 1 && placed_cells(2 * c) == 3);
    match table_of(column) {
        // A placed write's fills, which no other mode reads.
        Some((OP_KECCAK, KECCAK_FILL_B_COL | KECCAK_FILL_A_COL)) if placed(flags(row)) == 0 => {
            Some("a fill of a KECCAK row with no placed write")
        }
        // The count of a cell the row does not write, whose push and pull then cancel.
        Some((OP_KECCAK, local))
            if (2..KECCAK_STATE_CELLS).contains(&(local.wrapping_sub(KECCAK_CNT + KECCAK_READ_CELLS))) =>
        {
            let cell = local - KECCAK_CNT - KECCAK_READ_CELLS;
            let f = flags(row);
            (!state(f) && (cell > 2 || !three(f))).then_some("the count of a cell a KECCAK row does not write")
        }
        Some((OP_JUMP, JUMP_W)) if word(GLOBAL_COLUMN_BASES[OP_JUMP] + JUMP_COND, row) == Some(0) => {
            Some("the inverse hint of a false JUMP condition")
        }
        None if column == QKECCAK && steps > 0 => {
            let (slot, row) = (row / steps, row % steps);
            if (slot == PART_B_SLOT || slot == PART_A_SLOT) && placed(flags(row)) == 0 {
                Some("a partial fill of a KECCAK row with no placed write")
            } else {
                None
            }
        }
        _ => None,
    }
}

/// An edit: its global column, the table and local column it belongs to, its row, and its words.
#[derive(Clone)]
struct Edit {
    column: usize,
    table: Option<(usize, usize)>,
    row: usize,
    before: u64,
    after: u64,
}

fn what(e: &Edit) -> String {
    match e.table {
        Some((t, c)) => format!("table {t} column {c}"),
        None if e.column < NUM_GLOBAL_COLUMNS => format!("global column {}", e.column),
        None => format!("column {}", e.column),
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let Some(honest) = draw(src, ctx)? else {
        return Ok(());
    };
    let Some(fixture) = honest.fixture else {
        return Ok(());
    };
    // The draws the edit makes once it sees the witness, taken now.
    let mut rng = Rng::new(src.u64());
    let (value, twice, live) = (src.below(5), src.chance(1, 4), src.chance(3, 4));
    let edits: Rc<RefCell<(Vec<Edit>, Option<&'static str>)>> = Rc::default();
    let record = edits.clone();
    tamper::arm(Box::new(move |stack, windows, rows| {
        let placed: Vec<usize> = (0..windows.len()).filter(|&c| windows[c].is_some()).collect();
        let draw = |rng: &mut Rng| {
            let column = placed[rng.below(placed.len() as u64) as usize];
            let size = 1 << windows[column].unwrap().1;
            // Mostly a row the run executed, where the table has some.
            let rows = table_of(column).map_or(size, |(t, _)| rows[t].min(size));
            let row = rng.below(if live && rows > 0 { rows } else { size } as u64) as usize;
            (column, row)
        };
        // A word that matters, a few tries, else the reason the last was free.
        let Some((column, row)) = (0..16).map(|_| draw(&mut rng)).find(|&(c, r)| {
            let reason = free(c, r, stack, windows, rows);
            record.borrow_mut().1 = reason;
            reason.is_none()
        }) else {
            return;
        };
        // A second word of the same row, in another column of the table, if it matters too.
        let second = table_of(column).map(|(t, _)| GLOBAL_COLUMN_BASES[t] + rng.below(TABLE_WIDTHS[t] as u64) as usize);
        let second = second.filter(|&other| {
            twice
                && other != column
                && windows[other].is_some_and(|(_, v)| row < 1 << v)
                && free(other, row, stack, windows, rows).is_none()
        });
        let mut edit_at = |column: usize, row: usize, rng: &mut Rng| {
            let (offset, variables) = windows[column].unwrap();
            let before = stack[offset + row].0;
            let after = match value {
                0 => before ^ (1 << rng.below(64)),
                1 => 0,
                2 => 1,
                3 => stack[offset + rng.below(1 << variables) as usize].0,
                _ => rng.next_u64(),
            };
            stack[offset + row] = F64(after);
            let table = table_of(column);
            record.borrow_mut().0.push(Edit {
                column,
                table,
                row,
                before,
                after,
            });
        };
        edit_at(column, row, &mut rng);
        if let Some(other) = second {
            edit_at(other, row, &mut rng);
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
    let (edits, reason) = edits.borrow().clone();
    if edits.iter().all(|e| e.before == e.after) {
        ctx.note(match (edits.is_empty(), reason) {
            (true, Some(reason)) => format!("every word drawn free: {reason}"),
            _ => "edit left the witness as it was".into(),
        });
        return Ok(());
    }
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
        Ok(_) => {
            return Err(Finding::high(
                format!("witness tamper: an edited {first} verifies"),
                context,
            ));
        }
    }
    Ok(())
}
