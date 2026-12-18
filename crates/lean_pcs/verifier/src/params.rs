//! The shapes of leanPCS: for each number of variables and rate, the query count and the fold grind of each level of
//! the opening.

use verifier::{MAX_LOG_INV_RATE, MIN_LOG_INV_RATE, WhirConfig};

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
    [&[286,72,39], &[286,72,40], &[287,72,41], &[287,72,41], &[287,72,41,28], &[287,72,41,29], &[287,72,41,29], &[287,72,41,29], &[287,72,41,29,22], &[288,72,41,29,22], &[288,72,41,29,22], &[288,72,41,29,22], &[289,72,41,29,23,18], &[289,72,41,29,23,18], &[290,72,42,29,23,18], &[291,72,42,29,23,18], &[292,72,42,29,23,19,15]],
    [&[143,57,34], &[144,58,35], &[144,58,36], &[144,58,36], &[144,58,36,26], &[144,58,36,26], &[144,58,36,26], &[144,58,36,26], &[144,58,36,26,20], &[144,58,36,27,21], &[144,58,36,27,21], &[144,58,36,27,21], &[144,58,36,27,21,17], &[145,58,36,27,21,17], &[145,58,36,27,21,17], &[145,58,36,27,21,18], &[146,58,37,27,21,18,15]],
    [&[96,48,31], &[96,48,32], &[96,48,32], &[96,48,32], &[96,48,32,24], &[96,48,32,24], &[96,48,32,24], &[96,48,32,24], &[96,48,32,24,19], &[96,48,32,24,19], &[96,48,32,24,20], &[96,48,32,24,20], &[96,48,32,24,20,16], &[97,48,32,24,20,16], &[97,49,33,25,20,17], &[97,49,33,25,20,17], &[97,49,33,25,20,17,17]],
    [&[72,41,28], &[72,41,29], &[72,41,29], &[72,41,29], &[72,41,29,22], &[72,41,29,22], &[72,41,29,22], &[72,41,29,22], &[72,41,29,23,18], &[72,41,29,23,18], &[72,42,29,23,18], &[72,42,29,23,18], &[72,42,29,23,19,15], &[73,42,29,23,19,16], &[73,42,29,23,19,16], &[73,42,29,23,19,17], &[73,42,30,23,19,19,21]],
];

/// The bits of the proof of work before each fold challenge of a level, by rate exponent and number of variables, one
/// for each level, pinned by `whir_table`, whose parameter search gives them.
#[rustfmt::skip]
const WHIR_FOLD_GRINDING: [[&[u32]; MAX_VARIABLES - MIN_VARIABLES + 1]; MAX_LOG_INV_RATE - MIN_LOG_INV_RATE + 1] = [
    [&[8,0,0], &[13,0,1], &[9,2,0], &[10,3,1], &[12,4,4,0], &[13,5,6,0], &[14,6,8,1], &[15,7,9,3], &[16,8,10,5,4], &[14,9,12,6,7], &[15,10,13,7,11], &[16,11,14,8,15], &[15,12,15,9,6,8], &[16,13,16,10,7,11], &[16,14,8,11,8,14], &[16,15,9,12,9,16], &[16,16,10,13,10,12,16]],
    [&[14,9,4], &[4,0,5], &[5,0,0], &[7,1,2], &[8,2,4,0], &[9,3,5,3], &[10,4,7,7], &[11,5,8,11], &[12,6,9,15,10], &[13,7,10,4,5], &[14,8,11,5,6], &[15,9,12,6,8], &[16,10,13,7,9,10], &[14,11,14,8,10,12], &[15,12,15,9,11,15], &[16,13,16,10,12,13], &[15,14,11,11,13,14,16]],
    [&[3,1,0], &[5,2,0], &[6,4,1], &[7,5,4], &[8,6,5,1], &[9,7,7,3], &[10,9,8,6], &[11,10,9,8], &[12,11,11,10,8], &[13,12,12,12,13], &[14,13,13,13,8], &[15,14,14,14,9], &[16,15,15,15,10,12], &[13,16,16,16,11,15], &[14,11,10,10,12,14], &[15,12,11,11,13,15], &[16,13,12,12,14,16,16]],
    [&[4,4,0], &[5,6,0], &[6,8,1], &[7,9,3], &[8,10,5,4], &[9,12,6,7], &[10,13,7,11], &[11,14,8,15], &[12,15,9,6,8], &[13,16,10,7,11], &[14,8,11,8,14], &[15,9,12,9,16], &[16,10,13,10,12,16], &[13,11,14,11,13,15], &[14,12,15,12,14,16], &[15,13,16,13,15,16], &[16,14,12,14,16,16,16]],
];

/// The opening of `2^n` words at the rate exponent `log_inv_rate`: leanVM's ladder with the tabulated query counts and
/// fold grinds. `None` for an unsupported shape, or a table without one query count and one fold grind a level.
pub fn config(n: usize, log_inv_rate: usize) -> Option<WhirConfig> {
    let (rate, size) = (
        log_inv_rate.checked_sub(MIN_LOG_INV_RATE)?,
        n.checked_sub(MIN_VARIABLES)?,
    );
    let (queries, fold_grinding_bits) = (WHIR_QUERIES.get(rate)?.get(size)?, WHIR_FOLD_GRINDING[rate][size]);
    WhirConfig::new(n, log_inv_rate, queries, fold_grinding_bits.to_vec()).ok()
}
