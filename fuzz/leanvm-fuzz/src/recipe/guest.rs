//! The `guest` target's recipe: one of eight fixed aggregations, its guest witness edited.

use super::Clamp;
use super::common::{Exec, WitnessEdit};
use serde::{Deserialize, Serialize};

#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct GuestRecipe {
    pub exec: Exec,
    /// The base aggregation, modulo 8 (`targets::guest::BASES`).
    pub base: u8,
    /// 1 to 8.
    pub edits: Vec<WitnessEdit>,
}

impl Clamp for GuestRecipe {
    fn clamp(&mut self) {
        self.edits.truncate(8);
        if self.edits.is_empty() {
            self.edits.push(WitnessEdit::DropEntry { stream: 0, entry: 0 });
        }
    }
}
