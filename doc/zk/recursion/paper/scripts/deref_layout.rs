//! Section 35: the wrapper's bus blocks and stacked columns, computed by the verifier itself.
//!
//! Copy to `crates/verifier/examples/deref_layout.rs` and run
//! `cargo run --release -p verifier --example deref_layout > layout.txt`; `deref_targets.py layout.txt` reads it.
//! Lines: `DEPTH d`, `BUS table flush | log_size offset` for the push tree in `table_bus_blocks` order (the
//! framework's state, memory and bytecode first, table `-1`), `STACK log lanes`, `COL table name | log_size offset`.

use verifier::layout::{GLOBAL_COLUMN_BASES, stacked_placements, table_log_heights, tables};
use verifier::stack_offsets;

fn main() {
    let rows = [131072u64, 1048576, 2048, 2097152, 8192, 4194304];
    let (log_memory, log_bytecode) = (27, 24);
    let heights = table_log_heights(&rows);
    let tables = tables();
    // bus.rs bus_layout: framework_log_rows = [0, log_memory, log_bytecode], then layout.rs table_bus_blocks.
    let mut blocks = vec![(-1i64, 0usize, 0usize), (-1, 1, log_memory), (-1, 2, log_bytecode)];
    for t in &tables {
        for k in 0..t.flushes.push().len() {
            blocks.push((t.opcode as i64, k, heights[t.opcode]));
        }
    }
    let sizes: Vec<usize> = blocks.iter().map(|b| b.2).collect();
    let (offsets, depth) = stack_offsets(&sizes);
    println!("DEPTH {depth}");
    for ((table, flush, size), offset) in blocks.iter().zip(&offsets) {
        println!("BUS {table} {flush} | {size} {offset}");
    }
    let (placements, stack_log, lanes) = stacked_placements(log_memory, log_bytecode, &heights);
    println!("STACK {stack_log} {lanes}");
    for t in &tables {
        for (i, name) in t.columns.iter().enumerate() {
            if let Some(p) = placements[GLOBAL_COLUMN_BASES[t.opcode] + i] {
                println!("COL {} {name} | {} {}", t.opcode, p.variables, p.index);
            }
        }
    }
}
