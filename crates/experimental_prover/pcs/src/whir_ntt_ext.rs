// CREDIT: https://github.com/succinctlabs/flock (flock-core), MIT OR Apache-2.0.
// Copyright (c) 2026 Bain Capital Crypto, LP and Ron Rothblum
// Modifications copyright 2026 Succinct Labs, Benedikt Bunz, William Wang
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! E slices as K words, so that an E encode is the base transform over twice the lanes.
//!
//! Deeper WHIR levels encode an E-valued, folded witness on the same K-domain.
//!
//! # Why it is the base transform
//!
//! ```text
//!     an E element is two K coefficients:   a = (a_0, a_1)
//!
//!     twiddle t in K:     a * t  =  (a_0 * t, a_1 * t)
//!     addition:           a + b  =  (a_0 + b_0, a_1 + b_1)
//!
//!     so one E lane is two independent K lanes:
//!     row = [ a_0 a_1 | b_0 b_1 | ... ]   n E lanes  =  2n K lanes
//! ```
//!
//! Every butterfly acts on each coefficient alone, so the encode runs as the base transform over `2n` lanes.

use primitives::field::{F64, F128};

// An E element is exactly two K words, with no padding, so the two views line up.
const _: () = assert!(size_of::<F128>() == 2 * size_of::<F64>());
const _: () = assert!(align_of::<F128>() == align_of::<F64>());

/// A slice of E elements as its K words, shared.
pub(crate) fn words(v: &[F128]) -> &[F64] {
    primitives::cast_slice(v)
}

/// A slice of E elements as its K words.
pub(crate) fn words_mut(v: &mut [F128]) -> &mut [F64] {
    primitives::cast_slice_mut(v)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ntt::{AdditiveNttF64, Codeword};
    use primitives::log2_strict_usize;
    use rand::{Rng, SeedableRng, rngs::StdRng};

    /// Reference E-valued transform: one butterfly at a time, with the E-by-K product.
    fn forward_scalar(ntt: &AdditiveNttF64, data: &mut [F128], num_ntts: usize, start_layer: usize) {
        let log_d = log2_strict_usize(data.len() / num_ntts);
        for layer in start_layer..log_d {
            // At this layer, each block pairs its top half with its bottom half.
            let half = 1usize << (log_d - layer - 1);
            for block in 0..1usize << layer {
                // One twiddle per block.
                let twiddle = ntt.twiddle(layer, block);
                for row in block * 2 * half..block * 2 * half + half {
                    for lane in 0..num_ntts {
                        // Butterfly: u' = u + v * t, then v' = v + u'.
                        let (top, bot) = (row * num_ntts + lane, (row + half) * num_ntts + lane);
                        let new_u = data[top] + data[bot].mul_base(twiddle);
                        data[bot] += new_u;
                        data[top] = new_u;
                    }
                }
            }
        }
    }

    #[test]
    fn encode_matches_replicate_then_scalar_transform() {
        // Invariant: the encode equals replicating the message, then an E-valued transform.
        //
        // The reference multiplies true E elements by K twiddles.
        // So a match also proves the two-coefficient view is exact.
        //
        // Each shape forces one plan for a message held apart from the codeword, under the budgets used off Apple silicon:
        //
        //     (log_d, lanes, rate)   K words a row   plan
        //     (3, 1, 1)              2               deep sub-blocks built in scratch
        //     (8, 4, 2)              8               deep sub-blocks built in scratch
        //     (12, 16, 1)            32              one gathered pass reading the message
        //     (14, 16, 4)            32              one gathered pass reading the message
        //     (15, 16, 7)            32              deep sub-blocks built in scratch
        //     (16, 2, 1)             4               one gathered pass reading the message
        //     (12, 1536, 1)          3072            two gathered passes, with streaming stores
        //     (4, 2, 4)              4               rate = log_d: no layer left, copies only
        let mut rng = StdRng::seed_from_u64(0xE128);
        for (log_d, lanes, rate) in [
            (3usize, 1usize, 1usize),
            (8, 4, 2),
            (12, 16, 1),
            (14, 16, 4),
            (15, 16, 7),
            (16, 2, 1),
            (12, 1536, 1),
            (4, 2, 4),
        ] {
            let ntt = AdditiveNttF64::standard(log_d);
            let msg: Vec<F128> = (0..(lanes << log_d) >> rate).map(|_| rng.random()).collect();
            // Reference: 2^rate explicit copies, then the E-valued transform from the rate layer.
            let mut want: Vec<F128> = msg.iter().copied().cycle().take(msg.len() << rate).collect();
            forward_scalar(&ntt, &mut want, lanes, rate);
            // Under test: the encode of the message held apart.
            let codeword = ntt.encode_interleaved_with(words(&msg), 2 * lanes, rate, false, &|_, _| {});
            let Codeword::Whole(got, _) = codeword else {
                panic!("an encode not asked to defer keeps its codeword whole")
            };
            assert_eq!(got, words(&want), "log_d={log_d}, lanes={lanes}, rate={rate}");
        }
    }
}
