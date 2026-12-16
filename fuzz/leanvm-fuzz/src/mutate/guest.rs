//! Operators on `guest` recipes.

use super::common::{exec, random_witness_edit, value, witness_edits};
use super::{Ctx, Log, Mutate};
use crate::recipe::{GuestRecipe, WitnessEdit};
use crate::targets::guest::BASES;
use rand::Rng;

impl Mutate for GuestRecipe {
    fn mutate<R: Rng>(&mut self, ctx: &Ctx, rng: &mut R, log: &mut Log) {
        let streams = ctx.bases.get(usize::from(self.base) % BASES).map(Vec::as_slice);
        match rng.random_range(0..10) {
            0 => {
                self.base = rng.random_range(0..BASES as u8);
                log.push("guest.base");
            }
            1 => exec(&mut self.exec, rng, log),
            2..5 if self.edits.len() < 8 => {
                let edit = random_witness_edit(rng, streams);
                let at = rng.random_range(0..=self.edits.len());
                self.edits.insert(at, edit);
                log.push("guest.insert_edit");
            }
            5..8 => {
                let values: Vec<usize> = (0..self.edits.len())
                    .filter(|&i| matches!(self.edits[i], WitnessEdit::SetWord { .. } | WitnessEdit::Extend { .. }))
                    .collect();
                if let Some(&i) = values.get(rng.random_range(0..values.len().max(1)))
                    && let WitnessEdit::SetWord { value: v, .. } | WitnessEdit::Extend { value: v, .. } =
                        &mut self.edits[i]
                {
                    value(v, rng, log);
                }
            }
            _ => witness_edits(&mut self.edits, 8, streams, rng, log),
        }
    }

    fn crossover(&mut self, other: &Self, log: &mut Log) {
        if self.base % BASES as u8 == other.base % BASES as u8 {
            self.edits.extend(other.edits.iter().cloned());
            self.edits.truncate(8);
            log.push("guest.crossover");
        }
    }
}
