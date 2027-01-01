//! `soundness-witness-tamper`: the prover edits one or two words of its committed witness after building it and
//! proves the edited stack as if it were honest (`lean_vm_core::cpu::tamper`), in the base tier, which holds the hook.
//! The edit reaches the constraints a transcript forgery does not: the tables' row relations, the bus, the counts.
//!
//! A word some valid witness may hold anything in is never edited (`free` gives the reason, which a case notes when
//! every word it draws is free). So a proof of an edited witness that verifies is a hole (High, to triage). The prover
//! may refuse or panic: a malicious prover owes nothing.
//! An edit that changes no word stops the prover before it commits: there is nothing to judge.

use super::{draw, prove_in_base};
use crate::mutate_proof::{agree, walk_both};
use crate::source::Rng;
use crate::{Ctx, Finding, Outcome, Source};
use lean_vm_core::cpu::tamper;
use primitives::field::F64;
use std::cell::RefCell;
use std::rc::Rc;
use verifier::keccak::FLAG_SLOT;
use verifier::layout::{
    GLOBAL_COLUMN_BASES, KECCAK_CNT, KECCAK_OUTPUT_LAYOUTS, KECCAK_WORDS, KeccakFlags, MEMORY_2, MEMORY_FINAL_COUNTERS,
    N_TABLES, NUM_GLOBAL_COLUMNS, OP_JUMP, OP_KECCAK, OP_MUL, OP_SET, OP_XOR, QKECCAK, TABLE_WIDTHS,
};

/// `JUMP`'s condition and its inverse hint `w`, local columns.
const JUMP_COND: usize = 5;
const JUMP_W: usize = 12;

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
    match table_of(column) {
        // The count of word `k` past those the row's output layout writes: the flush of that word is `memory_if_any`
        // over the output layouts that write it, none of them the row's, so its push's counter is the count itself,
        // its pull's too, and the two cancel whatever the count. The row's layout is its flag word `F`, from its
        // slot of q_keccak (the table's height in steps, from a committed column's window). Every other KECCAK word is
        // bound: the counts of the words read and of word 0 by an access, the head by the bytecode read and the
        // addresses, the input lanes by the words read (every layout's bytes cover the whole state), and the
        // committed states by the Keccak reduction.
        Some((OP_KECCAK, local)) if (KECCAK_CNT + KECCAK_WORDS..KECCAK_CNT + 2 * KECCAK_WORDS).contains(&local) => {
            let steps = windows[GLOBAL_COLUMN_BASES[OP_KECCAK] + KECCAK_CNT].map(|(_, v)| 1usize << v)?;
            let flags = KeccakFlags::of_word(word(QKECCAK, FLAG_SLOT * steps + row)?)?;
            (local - KECCAK_CNT - KECCAK_WORDS >= KECCAK_OUTPUT_LAYOUTS[flags.output].len())
                .then_some("the count of a word a KECCAK row does not write")
        }
        Some((OP_JUMP, JUMP_W)) if word(GLOBAL_COLUMN_BASES[OP_JUMP] + JUMP_COND, row) == Some(0) => {
            Some("the inverse hint of a false JUMP condition")
        }
        _ => None,
    }
}

/// An edit: its global column, its row, and its words.
#[derive(Clone)]
struct Edit {
    column: usize,
    row: usize,
    before: u64,
    after: u64,
}

/// The tables' memory reads, as their offset and read-count local columns: the address is `fp * offset`.
const READS: &[(usize, &[(usize, usize)])] = &[
    (OP_XOR, &[(2, 11), (3, 12), (4, 13)]),
    (OP_MUL, &[(2, 11), (3, 12), (4, 13)]),
    (OP_SET, &[(2, 6)]),
    (OP_JUMP, &[(2, 8), (3, 9), (4, 10)]),
];
/// Every table's frame pointer, local column 1.
const FP: usize = 1;

/// A coordinated lie the bus cannot see: a cell's last read gets count zero, so its pull and its push (`g * 0`) cancel,
/// and the cell's final count becomes the one that read pulled, which the previous access pushed. Only the check that
/// no count is zero (`BusCountZero`) is left to reject it. Empty if no read is found.
fn last_read_zeroed(stack: &mut [F64], windows: &[Option<(usize, usize)>], rows: &[usize], rng: &mut Rng) -> Vec<Edit> {
    let Some((counts, cells)) = windows[MEMORY_FINAL_COUNTERS] else {
        return Vec::new();
    };
    let cell_of: std::collections::HashMap<u64, usize> = primitives::field::g_powers(1 << cells)
        .into_iter()
        .enumerate()
        .map(|(i, g)| (g.0, i))
        .collect();
    let g = primitives::field::g_pow(1);
    let (t, reads) = READS[rng.below(READS.len() as u64) as usize];
    let base = GLOBAL_COLUMN_BASES[t];
    let start = rng.below(rows[t].max(1) as u64) as usize;
    for row in (0..rows[t]).map(|r| (r + start) % rows[t]) {
        for &(offset, count) in reads {
            let word = |column: usize| windows[base + column].map(|(at, _)| stack[at + row]);
            let (Some(fp), Some(o), Some(c)) = (word(FP), word(offset), word(count)) else {
                continue;
            };
            let Some(&cell) = cell_of.get(&(fp * o).0) else {
                continue;
            };
            if c == F64(0) || stack[counts + cell] != c * g {
                continue;
            }
            let at = windows[base + count].unwrap().0 + row;
            stack[at] = F64(0);
            stack[counts + cell] = c;
            let edit = |column: usize, row: usize, before: F64, after: F64| Edit {
                column,
                row,
                before: before.0,
                after: after.0,
            };
            return vec![
                edit(base + count, row, c, F64(0)),
                edit(MEMORY_FINAL_COUNTERS, cell, c * g, c),
            ];
        }
    }
    Vec::new()
}

fn what(e: &Edit) -> String {
    match table_of(e.column) {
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
    let zero_count = src.chance(1, 4);
    let edits: Rc<RefCell<(Vec<Edit>, Option<&'static str>)>> = Rc::default();
    let record = edits.clone();
    let mut edit = move |stack: &mut [F64], windows: &[Option<(usize, usize)>], rows: &[usize]| {
        if zero_count {
            let edits = last_read_zeroed(stack, windows, rows, &mut rng);
            record.borrow_mut().1 = edits.is_empty().then_some("no last read of a cell found");
            record.borrow_mut().0.extend(edits);
            return;
        }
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
            record.borrow_mut().0.push(Edit {
                column,
                row,
                before,
                after,
            });
        };
        edit_at(column, row, &mut rng);
        if let Some(other) = second {
            edit_at(other, row, &mut rng);
        }
    };
    let changed = edits.clone();
    tamper::arm(Box::new(move |stack, windows, rows| {
        edit(stack, windows, rows);
        // The witness is the honest one: nothing to attack, so the prover stops here.
        if changed.borrow().0.iter().all(|e| e.before == e.after) {
            panic!("witness tamper: no word changed");
        }
    }));
    let proved = prove_in_base(fixture, honest.log_inv_rate);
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
        Ok(Ok(proof)) => proof,
        Ok(Err(e)) => {
            ctx.note(format!(
                "tampering prover refused: {}",
                e.split(':').next().unwrap_or("")
            ));
            return Ok(());
        }
        Err(panic) => {
            // The key up to the message: the panic's location.
            ctx.note(format!(
                "tampering prover {}",
                panic.key.split(": ").next().unwrap_or("")
            ));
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
    let (verdict, replay) = walk_both(fixture.program.bytecode(), &honest.public_input, &proof, &context)?;
    agree(&verdict, &replay, &context)?;
    match verdict {
        Err(error) => {
            ctx.note(format!("edited {first} rejected {error:?}"));
            Ok(())
        }
        Ok(_) => Err(Finding::high(
            format!("witness tamper: an edited {first} verifies"),
            context,
        )),
    }
}
