//! Operators on `isa` recipes.

use super::common::{boundary_count, count, exec, random_value, value, vec_op, witness_edits};
use super::{Ctx, Log, Mutate, Streams};
use crate::generate::bundled::PROGRAMS;
use crate::recipe::isa::MAX_BLOCKS;
use crate::recipe::{Block, Count, GenProgram, IsaRecipe, ProgramSrc, Value};
use rand::Rng;

pub fn random_block<R: Rng>(rng: &mut R, n: Count) -> Block {
    match rng.random_range(0..8) {
        0 => Block::XorLoop {
            n,
            init: random_value(rng),
            step: random_value(rng),
        },
        1 => Block::MulLoop {
            n,
            init: random_value(rng),
        },
        2 => Block::KeccakChain {
            n,
            a: random_value(rng),
            b: random_value(rng),
        },
        3 => Block::SetUnroll {
            n,
            v: random_value(rng),
        },
        4 => Block::CallLoop { n, depth: rng.random() },
        5 => Block::HintLoop {
            n,
            values: (0..rng.random_range(1..=16)).map(|_| random_value(rng)).collect(),
        },
        6 => Block::DynAlloc {
            log_m: rng.random(),
            values: (0..rng.random_range(0..=8)).map(|_| random_value(rng)).collect(),
        },
        _ => {
            let arms = rng.random::<u8>() % 16;
            Block::Match {
                arms,
                sel: rng.random(),
                consts: (0..=arms).map(|_| rng.random()).collect(),
            }
        }
    }
}

fn block_count(block: &Block) -> Option<Count> {
    match block {
        Block::XorLoop { n, .. }
        | Block::MulLoop { n, .. }
        | Block::KeccakChain { n, .. }
        | Block::SetUnroll { n, .. }
        | Block::CallLoop { n, .. }
        | Block::HintLoop { n, .. } => Some(n.clone()),
        Block::DynAlloc { .. } | Block::Match { .. } => None,
    }
}

fn mutate_block<R: Rng>(block: &mut Block, rng: &mut R, log: &mut Log) {
    match block {
        Block::XorLoop { n, init, step } => match rng.random_range(0..3) {
            0 => count(n, rng, log),
            1 => value(init, rng, log),
            _ => value(step, rng, log),
        },
        Block::MulLoop { n, init } | Block::SetUnroll { n, v: init } => {
            if rng.random() {
                count(n, rng, log)
            } else {
                value(init, rng, log)
            }
        }
        Block::KeccakChain { n, a, b } => match rng.random_range(0..3) {
            0 => count(n, rng, log),
            1 => value(a, rng, log),
            _ => value(b, rng, log),
        },
        Block::CallLoop { n, depth } => {
            if rng.random() {
                count(n, rng, log)
            } else {
                *depth = depth.wrapping_add(1);
                log.push("block.depth");
            }
        }
        Block::HintLoop { n, values } => {
            if rng.random() {
                count(n, rng, log)
            } else {
                vec_op(values, 16, rng, log, random_value)
            }
        }
        Block::DynAlloc { log_m, values } => {
            if rng.random() {
                *log_m = log_m.wrapping_add(1);
                log.push("block.log_m");
            } else {
                vec_op(values, 8, rng, log, random_value)
            }
        }
        Block::Match { arms, sel, consts } => {
            match rng.random_range(0..3) {
                0 => *arms = rng.random(),
                1 => *sel = rng.random(),
                _ => {
                    if !consts.is_empty() {
                        let i = rng.random_range(0..consts.len());
                        consts[i] = rng.random();
                    }
                }
            }
            log.push("block.match");
        }
    }
}

fn mutate_program<R: Rng>(program: &mut GenProgram, rng: &mut R, log: &mut Log) {
    let blocks = &mut program.blocks;
    let n = blocks.len();
    match rng.random_range(0..7) {
        0 if n < MAX_BLOCKS => {
            let block = {
                let n = boundary_count(rng);
                random_block(rng, n)
            };
            blocks.insert(rng.random_range(0..=n), block);
            log.push("isa.insert_block");
        }
        1 if n > 1 => {
            blocks.remove(rng.random_range(0..n));
            log.push("isa.delete_block");
        }
        2 if n > 0 && n < MAX_BLOCKS => {
            let i = rng.random_range(0..n);
            blocks.insert(i, blocks[i].clone());
            log.push("isa.dup_block");
        }
        3 if n > 1 => {
            blocks.swap(rng.random_range(0..n), rng.random_range(0..n));
            log.push("isa.swap_blocks");
        }
        4 if n > 0 => {
            let i = rng.random_range(0..n);
            let keep = block_count(&blocks[i]).unwrap_or_else(|| boundary_count(rng));
            blocks[i] = random_block(rng, keep);
            log.push("isa.change_kind");
        }
        5 => {
            let i = rng.random_range(0..2);
            value(&mut program.publish[i], rng, log);
        }
        _ if n > 0 => {
            let i = rng.random_range(0..n);
            mutate_block(&mut blocks[i], rng, log);
        }
        _ => {}
    }
}

/// The streams of the recipe's witness, names and entry lengths in name order, as the target builds it.
fn streams(program: &ProgramSrc) -> Streams {
    let mut witness = match program {
        ProgramSrc::Bundled { index } => crate::generate::bundled::program(*index).1,
        ProgramSrc::Generated(program) => crate::generate::program::render(program).1,
    };
    witness.sort_by(|a, b| a.0.cmp(&b.0));
    witness
        .into_iter()
        .map(|(name, entries)| (name, entries.iter().map(Vec::len).collect()))
        .collect()
}

impl Mutate for IsaRecipe {
    fn mutate<R: Rng>(&mut self, _: &Ctx, rng: &mut R, log: &mut Log) {
        let streams = streams(&self.program);
        // A program with hints gets a third of its mutations on its witness, each on a stream it has.
        let roll = if !streams.is_empty() && rng.random_ratio(1, 3) {
            1
        } else {
            rng.random_range(0..10)
        };
        match roll {
            0 => exec(&mut self.exec, rng, log),
            1 => witness_edits(&mut self.witness_edits, 8, Some(&streams), rng, log),
            2 => {
                self.program = match &self.program {
                    ProgramSrc::Bundled { .. } => ProgramSrc::Generated(GenProgram {
                        blocks: vec![{
                            let n = boundary_count(rng);
                            random_block(rng, n)
                        }],
                        publish: [Value::Zero, Value::Zero],
                    }),
                    ProgramSrc::Generated(_) => ProgramSrc::Bundled {
                        index: rng.random_range(0..PROGRAMS.len() as u8),
                    },
                };
                log.push("isa.toggle_source");
            }
            _ => match &mut self.program {
                ProgramSrc::Bundled { index } => {
                    *index = rng.random_range(0..PROGRAMS.len() as u8);
                    log.push("isa.bundled_index");
                }
                ProgramSrc::Generated(program) => mutate_program(program, rng, log),
            },
        }
    }

    fn crossover(&mut self, other: &Self, log: &mut Log) {
        if let (ProgramSrc::Generated(mine), ProgramSrc::Generated(theirs)) = (&mut self.program, &other.program) {
            let half = theirs.blocks.len() / 2;
            mine.blocks.extend(theirs.blocks[half..].iter().cloned());
            mine.blocks.truncate(MAX_BLOCKS);
            log.push("isa.crossover");
        }
    }
}
