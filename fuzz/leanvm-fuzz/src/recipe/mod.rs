//! The recipes: typed descriptions of fuzz inputs that are valid by construction. Every vector has a cap, which
//! [`Clamp::clamp`] applies after every decode, and every index is taken modulo the length it indexes.

pub mod aggregate;
pub mod child;
pub mod common;
pub mod guest;
pub mod isa;

pub use aggregate::{AggRecipe, BlobPattern, Blobs, DaSel, OutputSel};
pub use child::{AnnouncedField, ChildRecipe, ClaimEdit, ProofEdit, Region, ScalarVal};
pub use common::{Count, Exec, MsgSel, SphincsSel, Value, Witness, WitnessEdit, XmssSel};
pub use guest::GuestRecipe;
pub use isa::{Block, GenProgram, IsaRecipe, ProgramSrc};

/// Truncates a recipe's vectors to their caps and fills the ones that must not be empty.
pub trait Clamp {
    fn clamp(&mut self);
}
