//! The field the disassembler reads immediates in: the verifier's `K` and `E`, under the names the prover gives them.

pub use verifier::{E as F192, K as F64};

/// The generator `g = x` of `K`.
pub const G: F64 = F64(2);

/// The base-field element a word is, or `None` when its `y` or `y^2` coefficient is nonzero.
pub fn as_base(word: F192) -> Option<F64> {
    (word.c1 == 0 && word.c2 == 0).then_some(F64(word.c0))
}
