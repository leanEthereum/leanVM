//! The `isa` target's recipe: a bundled or generated zkDSL program, its witness edited.

use super::Clamp;
use super::common::{Count, Exec, Value, WitnessEdit};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct IsaRecipe {
    pub exec: Exec,
    pub program: ProgramSrc,
    /// At most 8.
    pub witness_edits: Vec<WitnessEdit>,
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum ProgramSrc {
    /// One of the compiler's test programs, `index` modulo their count.
    Bundled {
        index: u8,
    },
    Generated(GenProgram),
}

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct GenProgram {
    /// 1 to 16 blocks.
    pub blocks: Vec<Block>,
    pub publish: [Value; 2],
}

/// One block of a generated program; `generate::program` renders each.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub enum Block {
    XorLoop {
        n: Count,
        init: Value,
        step: Value,
    },
    MulLoop {
        n: Count,
        init: Value,
    },
    /// `n` at most 256.
    KeccakChain {
        n: Count,
        a: Value,
        b: Value,
    },
    /// `n` at most 256.
    SetUnroll {
        n: Count,
        v: Value,
    },
    /// `depth % 4` nested calls.
    CallLoop {
        n: Count,
        depth: u8,
    },
    /// 1 to 16 values.
    HintLoop {
        n: Count,
        values: Vec<Value>,
    },
    /// `1 + log_m % 4`; the values padded or cut to `2 * log_m`.
    DynAlloc {
        log_m: u8,
        values: Vec<Value>,
    },
    /// `1 + arms % 16` arms; `consts` padded with 0 or cut to them.
    Match {
        arms: u8,
        sel: u8,
        consts: Vec<u8>,
    },
}

pub const MAX_BLOCKS: usize = 16;

impl Clamp for IsaRecipe {
    fn clamp(&mut self) {
        self.witness_edits.truncate(8);
        if let ProgramSrc::Generated(program) = &mut self.program {
            program.clamp();
        }
    }
}

impl GenProgram {
    fn clamp(&mut self) {
        self.blocks.truncate(MAX_BLOCKS);
        if self.blocks.is_empty() {
            self.blocks.push(Block::XorLoop {
                n: Count { log: 0, delta: 1 },
                init: Value::One,
                step: Value::One,
            });
        }
        for block in &mut self.blocks {
            match block {
                Block::HintLoop { values, .. } => {
                    values.truncate(16);
                    if values.is_empty() {
                        values.push(Value::Zero);
                    }
                }
                Block::DynAlloc { values, .. } => values.truncate(8),
                Block::Match { arms, consts, .. } => consts.resize(1 + usize::from(*arms % 16), 0),
                _ => {}
            }
        }
    }
}
