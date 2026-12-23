//! The shapes of leanPCS: for each number of variables, the query count and the fold grind of each level of the
//! opening.

use verifier::{INITIAL_FOLDING_FACTOR, Ladder, RESIDUAL_MAX_LOG, RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, WhirConfig};

/// leanPCS's ladder: leanVM's level 0 (`2^6` lanes) and residual, then the domain shrinks by `4` bits after level 0
/// (leanVM `3`) and every later level folds `5` variables (leanVM `4`), each later reduction `1` as leanVM's.
pub const LADDER: Ladder = Ladder::new(
    INITIAL_FOLDING_FACTOR,
    4,
    5,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR,
    RESIDUAL_MAX_LOG,
);

/// Round-by-round target (bits): the error of every verifier message is at most `2^-SECURITY_BITS`, a ground
/// message's after its grind.
pub const SECURITY_BITS: u32 = 160;

/// The least number of variables `n`.
pub const MIN_VARIABLES: usize = 16;

/// The largest number of variables `n`.
pub const MAX_VARIABLES: usize = 32;

/// Query counts by number of variables, one for each level, pinned by `whir_table`.
#[rustfmt::skip]
const WHIR_QUERIES: [&[usize]; MAX_VARIABLES - MIN_VARIABLES + 1] = [
    &[286,94], &[286,95,36], &[287,95,39], &[287,96,40], &[287,96,41], &[287,96,41], &[287,96,41,24], &[287,96,41,26], &[287,96,41,26], &[288,96,41,26], &[288,96,41,26], &[288,96,41,26,18], &[289,96,41,27,19], &[289,96,41,27,19], &[290,96,41,27,20], &[291,96,41,27,20], &[292,96,42,27,20,15],
];

/// The bits of the proof of work before each fold challenge of a level, by number of variables, one for each level,
/// pinned by `whir_table`, whose parameter search gives them.
#[rustfmt::skip]
const WHIR_FOLD_GRINDING: [&[u32]; MAX_VARIABLES - MIN_VARIABLES + 1] = [
    &[8,0], &[13,0,0], &[9,9,0], &[10,0,1], &[12,2,0], &[13,3,1], &[14,5,4,5], &[15,6,6,0], &[16,7,8,3], &[14,8,9,7], &[15,9,10,11], &[16,10,12,15,12], &[15,11,13,4,8], &[16,12,14,5,13], &[16,13,15,6,8], &[16,14,16,7,9], &[16,15,8,8,10,14],
];

/// The rate exponent: leanPCS commits at rate `1/2`.
#[doc(hidden)]
pub const LOG_INV_RATE: usize = 1;

/// The opening of `2^n` words: [`LADDER`] with the tabulated query counts and fold grinds. `None` for an unsupported
/// size, or a table without one query count and one fold grind a level.
pub fn config(n: usize) -> Option<WhirConfig> {
    let size = n.checked_sub(MIN_VARIABLES)?;
    let (queries, fold_grinding_bits) = (WHIR_QUERIES.get(size)?, WHIR_FOLD_GRINDING[size]);
    WhirConfig::with_ladder(LADDER, n, LOG_INV_RATE, queries, fold_grinding_bits.to_vec()).ok()
}
