//! The shapes of leanPCS: for each number of variables and rate, the query count and the fold grind of each level of
//! the opening.

use verifier::{
    INITIAL_FOLDING_FACTOR, Ladder, MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, RESIDUAL_MAX_LOG,
    RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR, WhirConfig,
};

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

/// Query counts by rate exponent and number of variables, one for each level, pinned by `whir_table`.
#[rustfmt::skip]
const WHIR_QUERIES: [[&[usize]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[286,94], &[286,95,36], &[287,95,39], &[287,96,40], &[287,96,41], &[287,96,41], &[287,96,41,24], &[287,96,41,26], &[287,96,41,26], &[288,96,41,26], &[288,96,41,26], &[288,96,41,26,18], &[289,96,41,27,19], &[289,96,41,27,19], &[290,96,41,27,20], &[291,96,41,27,20], &[292,96,42,27,20,15]],
    [&[143,71], &[144,72,32], &[144,72,34], &[144,72,35], &[144,72,36], &[144,72,36], &[144,72,36,22], &[144,72,36,24], &[144,72,36,24], &[144,72,36,24], &[144,72,36,24], &[144,72,36,24,17], &[144,72,36,24,18], &[145,72,36,24,18], &[145,72,36,24,18], &[145,72,36,24,18], &[146,72,36,24,19,14]],
    [&[96,57], &[96,57,29], &[96,58,31], &[96,58,32], &[96,58,32], &[96,58,32], &[96,58,32,21], &[96,58,32,22], &[96,58,32,22], &[96,58,32,22], &[96,58,32,22], &[96,58,32,23,16], &[96,58,32,23,17], &[97,58,32,23,17], &[97,58,32,23,17], &[97,58,32,23,18], &[97,58,33,23,18,16]],
    [&[72,48], &[72,48,26], &[72,48,28], &[72,48,29], &[72,48,29], &[72,48,29], &[72,48,29,20], &[72,48,29,20], &[72,48,29,21], &[72,48,29,21], &[72,48,29,21], &[72,48,29,21,16], &[72,48,29,21,16], &[73,48,29,21,16], &[73,48,29,21,17], &[73,49,29,21,17], &[73,49,29,21,17,19]],
];

/// The bits of the proof of work before each fold challenge of a level, by rate exponent and number of variables, one
/// for each level, pinned by `whir_table`, whose parameter search gives them.
#[rustfmt::skip]
const WHIR_FOLD_GRINDING: [[&[u32]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[8,0], &[13,0,0], &[9,9,0], &[10,0,1], &[12,2,0], &[13,3,1], &[14,5,4,5], &[15,6,6,0], &[16,7,8,3], &[14,8,9,7], &[15,9,10,11], &[16,10,12,15,12], &[15,11,13,4,8], &[16,12,14,5,13], &[16,13,15,6,8], &[16,14,16,7,9], &[16,15,8,8,10,14]],
    [&[14,0], &[4,0,0], &[5,0,4], &[7,2,5], &[8,3,0], &[9,4,2], &[10,5,4,15], &[11,6,5,1], &[12,7,7,3], &[13,8,8,6], &[14,9,9,8], &[15,10,10,10,12], &[16,11,11,12,8], &[14,12,12,13,11], &[15,13,13,14,14], &[16,14,14,15,16], &[15,15,15,16,12,16]],
    [&[3,1], &[5,9,0], &[6,0,0], &[7,0,0], &[8,1,1], &[9,2,4], &[10,3,5,3], &[11,4,7,4], &[12,5,8,7], &[13,6,9,11], &[14,7,11,15], &[15,8,12,6,16], &[16,9,13,7,10], &[13,10,14,8,12], &[14,11,15,9,15], &[15,12,16,10,13], &[16,13,10,11,14,16]],
    [&[4,0], &[5,1,6], &[6,2,0], &[7,4,0], &[8,5,1], &[9,6,3], &[10,7,5,4], &[11,9,6,10], &[12,10,7,5], &[13,11,8,6], &[14,12,9,8], &[15,13,10,9,12], &[16,14,11,10,12], &[13,15,12,11,15], &[14,16,13,12,14], &[15,11,14,13,15], &[16,12,15,14,16,16]],
];

/// The opening of `2^n` words at the rate exponent `log_inv_rate`: [`LADDER`] with the tabulated query counts and fold
/// grinds. `None` for an unsupported shape, or a table without one query count and one fold grind a level.
pub fn config(n: usize, log_inv_rate: usize) -> Option<WhirConfig> {
    let (rate, size) = (
        log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?,
        n.checked_sub(MIN_VARIABLES)?,
    );
    let (queries, fold_grinding_bits) = (WHIR_QUERIES.get(rate)?.get(size)?, WHIR_FOLD_GRINDING[rate][size]);
    WhirConfig::with_ladder(LADDER, n, log_inv_rate, queries, fold_grinding_bits.to_vec()).ok()
}
