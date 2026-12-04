//! Where every committed column of a circuit sits in the one stacked commitment.
//!
//! The Keccak reduction's states `q_keccak` take `2^(slot_bits + log_steps)` words, a slot per committed lane per
//! segment, and the slots past the states are spare.
//! The Keccak table's own committed columns ride those spare slots, as leanVM's do, and every other committed column
//! is a block of its own, the blocks stacked largest first.

use super::{Circuit, Column};
use crate::keccak::KeccakShape;
use crate::layout::{KECCAK_DEPTH, MAX_STACKED_LOG, MIN_STACKED_LOG, QKECCAK_SLOTS, QKECCAK_SPARE};
use crate::multilinear::{Placement, stack_offsets};
use crate::{VerifierError, require};

/// The stack of a circuit: each column's placement, if it has one, and the stack's log size.
#[derive(Clone, Debug)]
pub struct CircuitLayout {
    /// `placements[t][c]`: column `c` of table `t`, `None` for a structure column or an output lane.
    pub placements: Vec<Vec<Option<Placement>>>,
    /// `q_keccak`'s placement, with its shape.
    pub keccak: (Placement, KeccakShape),
    /// The stack's log size, at least the commitment's least.
    pub stack_log: usize,
    /// The words the placed columns take, before the stack's pad to a power of two.
    pub placed_words: u64,
}

impl CircuitLayout {
    /// The layout of a circuit.
    ///
    /// # Errors
    ///
    /// If the stack is larger than the commitment takes.
    pub fn new(circuit: &Circuit) -> Result<Self, VerifierError> {
        let k = circuit.keccak.table;
        require(k < circuit.tables.len(), VerifierError::CircuitShape)?;
        let shape = KeccakShape {
            log_steps: circuit.tables[k].log_height,
            depth: KECCAK_DEPTH,
        };
        // The blocks: q_keccak first, then every committed column that does not ride a spare slot.
        let mut sizes = vec![shape.log_steps + shape.slot_bits()];
        let mut owners = Vec::new();
        let mut spare = Vec::new();
        for (t, table) in circuit.tables.iter().enumerate() {
            for (c, column) in table.columns.iter().enumerate() {
                if *column != Column::Committed {
                    continue;
                }
                if t == k && spare.len() < QKECCAK_SPARE {
                    spare.push(c);
                } else {
                    sizes.push(table.log_height);
                    owners.push((t, c));
                }
            }
        }
        let (offsets, total_log) = stack_offsets(&sizes);
        let stack_log = total_log.max(MIN_STACKED_LOG);
        require(stack_log <= MAX_STACKED_LOG, VerifierError::CommittedSize)?;
        let placed_words = sizes.iter().map(|&k| 1u64 << k).sum();

        let mut placements: Vec<Vec<Option<Placement>>> =
            circuit.tables.iter().map(|t| vec![None; t.width()]).collect();
        for (&(t, c), &index) in owners.iter().zip(&offsets[1..]) {
            let variables = circuit.tables[t].log_height;
            placements[t][c] = Some(Placement { variables, index });
        }
        let q = Placement {
            variables: shape.log_steps + shape.slot_bits(),
            index: offsets[0],
        };
        let slot = |s: usize| Placement {
            variables: shape.log_steps,
            index: q.index + ((s as u64) << shape.log_steps),
        };
        for (c, column) in circuit.tables[k].columns.iter().enumerate() {
            if let Column::KeccakIn(l) = column {
                placements[k][c] = Some(slot(*l));
            }
        }
        for (s, &c) in spare.iter().enumerate() {
            placements[k][c] = Some(slot(QKECCAK_SLOTS + s));
        }
        let keccak = (q, shape);
        Ok(Self {
            placements,
            keccak,
            stack_log,
            placed_words,
        })
    }
}
