//! Renders a [`GenProgram`] to zkDSL source, its witness and its public input. Each block's templates follow the
//! compiler's test programs (`runtime_loop`, `hash_heap_chain`, `heapbuf_dyn`, `match`), every name suffixed with
//! the block's index.

use crate::recipe::{Block, GenProgram, Value, Witness};
use std::fmt::Write;
use verifier::{E, K};

/// The cycle budget: blocks after the first that brings the estimate above it are dropped.
pub const CYCLE_BUDGET: usize = 1 << 18;

/// `g^n` as a word.
fn g_pow(n: usize) -> E {
    E::from(K(isa::g_pow(n as u32)))
}

/// The block's cycle count, from the cycles an iteration of its rendered loop executes.
fn cycles(block: &Block) -> usize {
    match block {
        Block::XorLoop { n, .. } | Block::MulLoop { n, .. } | Block::HintLoop { n, .. } => 16 * n.n(),
        Block::CallLoop { n, depth } => (25 + 10 * usize::from(depth % 4)) * n.n(),
        Block::KeccakChain { n, .. } => 26 * n.n().min(256),
        Block::SetUnroll { n, .. } => n.n().min(256),
        Block::DynAlloc { .. } => 32,
        Block::Match { .. } => 16,
    }
}

/// The blocks within the budget: up to and including the first that crosses it.
pub fn budgeted(blocks: &[Block]) -> &[Block] {
    let mut total = 0;
    for (i, block) in blocks.iter().enumerate() {
        total += cycles(block);
        if total > CYCLE_BUDGET {
            return &blocks[..=i];
        }
    }
    blocks
}

pub fn render(program: &GenProgram) -> (String, Witness, [E; 2]) {
    let blocks = budgeted(&program.blocks);
    let mut src = String::from("from snark_lib import *\n\n");
    for (i, block) in blocks.iter().enumerate() {
        if let Block::Match { consts, .. } = block {
            let list: Vec<String> = consts.iter().map(u8::to_string).collect();
            writeln!(src, "M{i} = [{}]", list.join(", ")).unwrap();
        }
    }
    src.push_str("\n\ndef main():\n");
    let mut witness: Witness = Vec::new();
    let mut functions = String::new();
    // A runtime-sized `HeapBuf` must be allocated before the function's first call (a loop is one), so the
    // `DynAlloc` blocks come first.
    let mut prologue: Vec<String> = Vec::new();
    let mut body: Vec<String> = Vec::new();
    for (i, block) in blocks.iter().enumerate() {
        let lines = if matches!(block, Block::DynAlloc { .. }) {
            &mut prologue
        } else {
            &mut body
        };
        match block {
            Block::XorLoop { n, init, step } => {
                let n = n.n();
                lines.push(format!("b{i} = HeapBuf({})", n + 1));
                lines.push(format!("b{i}[1] = {}", init.render()));
                lines.push(format!("for k{i} in mul_range(1, GEN ** {n}):"));
                lines.push(format!("    b{i}[k{i} * GEN] = b{i}[k{i}] + {}", step.render()));
            }
            Block::MulLoop { n, init } => {
                let n = n.n();
                lines.push(format!("b{i} = HeapBuf({})", n + 1));
                lines.push(format!("b{i}[1] = {}", init.render()));
                lines.push(format!("for k{i} in mul_range(1, GEN ** {n}):"));
                lines.push(format!("    b{i}[k{i} * GEN] = b{i}[k{i}] * b{i}[k{i}]"));
            }
            Block::KeccakChain { n, a, b } => {
                let n = n.n().min(256);
                lines.push(format!("b{i} = HeapBuf({})", 2 * n + 2));
                lines.push(format!("b{i}[1] = {}", a.render()));
                lines.push(format!("b{i}[GEN] = {}", b.render()));
                lines.push(format!("for k{i} in mul_range(1, GEN ** {n}):"));
                lines.push(format!("    s{i} = k{i} * k{i}"));
                lines.push(format!(
                    "    keccak(b{i}[s{i}:s{i} + 2], b{i}[s{i}:s{i} + 2], b{i}[s{i} * GEN ** 2:s{i} * GEN ** 2 + 2])"
                ));
            }
            Block::SetUnroll { n, v } => {
                let n = n.n().min(256);
                lines.push(format!("t{i} = StackBuf({n})"));
                lines.push(format!("for j{i} in unroll(0, {n}):"));
                lines.push(format!("    t{i}[j{i}] = {}", v.render()));
            }
            Block::CallLoop { n, depth } => {
                let (n, depth) = (n.n(), depth % 4);
                lines.push(format!("c{i} = HeapBuf({})", n + 1));
                lines.push(format!("c{i}[1] = GEN"));
                lines.push(format!("for k{i} in mul_range(1, GEN ** {n}):"));
                lines.push(format!("    c{i}[k{i} * GEN] = f{i}_{depth}(c{i}[k{i}])"));
                write!(functions, "\n\ndef f{i}_0(x):\n    return x * GEN\n").unwrap();
                for d in 1..=depth {
                    write!(functions, "\n\ndef f{i}_{d}(x):\n    return f{i}_{}(x) * GEN\n", d - 1).unwrap();
                }
            }
            Block::HintLoop { n, values } => {
                let (n, m) = (n.n(), values.len());
                lines.push(format!("h{i} = StackBuf(1)"));
                lines.push(format!("hint_witness(h{i}[0:1], \"n{i}\")"));
                lines.push(format!("assert log(h{i}[0]) < 8192"));
                lines.push(format!("d{i} = HeapBuf({})", n + 1));
                lines.push(format!("d{i}[1] = 1"));
                lines.push(format!("for k{i} in mul_range(1, h{i}[0]):"));
                lines.push(format!("    d{i}[k{i} * GEN] = d{i}[k{i}] + 1"));
                lines.push(format!("w{i} = HeapBuf({m})"));
                lines.push(format!("hint_witness(w{i}[0:{m}], \"w{i}\")"));
                witness.push((format!("n{i}"), vec![vec![g_pow(n)]]));
                witness.push((format!("w{i}"), vec![values.iter().map(Value::to_e).collect()]));
            }
            Block::DynAlloc { log_m, values } => {
                let log_m = 1 + usize::from(log_m % 4);
                let c = 2 * log_m;
                lines.push(format!("m{i} = StackBuf(1)"));
                lines.push(format!("hint_witness(m{i}[0:1], \"m{i}\")"));
                lines.push(format!("assert log(m{i}[0]) < 6"));
                lines.push(format!("y{i} = HeapBuf(m{i}[0] * m{i}[0])"));
                lines.push(format!("hint_witness(y{i}[0:{c}], \"y{i}\")"));
                let values = (0..c).map(|j| values.get(j).map_or(E::ZERO, Value::to_e)).collect();
                witness.push((format!("m{i}"), vec![vec![g_pow(log_m)]]));
                witness.push((format!("y{i}"), vec![values]));
            }
            Block::Match { arms, sel, .. } => {
                let arms = 1 + usize::from(arms % 16);
                lines.push(format!("x{i} = GEN ** {}", usize::from(*sel) % arms));
                lines.push(format!("v{i} = match(log(x{i}), range(0, {arms}), lambda j: M{i}[j])"));
            }
        }
    }
    for line in prologue.iter().chain(&body) {
        writeln!(src, "    {line}").unwrap();
    }
    let [a, b] = &program.publish;
    writeln!(src, "    p = GEN ** 0").unwrap();
    writeln!(src, "    p[1] = {}", a.render()).unwrap();
    writeln!(src, "    p[GEN] = {}", b.render()).unwrap();
    writeln!(src, "    return").unwrap();
    src.push_str(&functions);
    (src, witness, [a.to_e(), b.to_e()])
}
