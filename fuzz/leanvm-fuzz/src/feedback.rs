//! Coverage beyond the sancov edges: one distinct never-inlined function per feedback index, so each index is an
//! edge of its own, for the outcome, the proof's shape and where an input was rejected.

use crate::targets::{Kind, Outcome};
use aggregation::AggregateError;
use seq_macro::seq;

pub const EDGE_COUNT: usize = 2432;

seq!(N in 0..2432 {
    #(
        #[inline(never)]
        fn e~N() {
            std::hint::black_box(N);
        }
    )*

    /// The edge functions, by index.
    pub static EDGES: [fn(); EDGE_COUNT] = [#(e~N,)*];
});

pub const OUTCOME: usize = 0;
pub const SHAPE_LOG: usize = 64;
pub const SHAPE_BOUNDARY: usize = 256;
pub const COMMITTED_LOG: usize = 280;
pub const RATE_PROVER: usize = 312;
pub const SHAPE_TUPLE: usize = 344;
pub const REJECT: usize = 1368;
pub const CHILD_REGION: usize = 2392;

fn hit(i: usize) {
    EDGES[i]();
}

fn log2ceil(n: usize) -> usize {
    n.next_power_of_two().trailing_zeros() as usize
}

pub fn fnv1a(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| {
        (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// `message` with every run of 5 or more hex digits replaced by `#`, so that values do not make new edges.
pub fn normalize(message: &str) -> String {
    let mut out = String::with_capacity(message.len());
    let mut run = String::new();
    for c in message.chars().chain(std::iter::once('\0')) {
        if c.is_ascii_hexdigit() {
            run.push(c);
            continue;
        }
        if run.len() >= 5 {
            out.push('#');
        } else {
            out.push_str(&run);
        }
        run.clear();
        if c != '\0' {
            out.push(c);
        }
    }
    out
}

fn error_code(error: &AggregateError) -> usize {
    match error {
        AggregateError::InvalidInput(_) => 0,
        AggregateError::InvalidSignature => 1,
        AggregateError::InvalidChild => 2,
        AggregateError::ProvingFailed => 3,
    }
}

/// `0` for an exact power of two, `1` one above, `2` one below, `3` otherwise.
fn boundary(h: usize) -> usize {
    if h.is_power_of_two() {
        0
    } else if h > 1 && (h - 1).is_power_of_two() {
        1
    } else if (h + 1).is_power_of_two() {
        2
    } else {
        3
    }
}

fn reject(message: &str) {
    hit(REJECT + (fnv1a(normalize(message).as_bytes()) % 1024) as usize);
}

pub fn observe(outcome: &Outcome) {
    match &outcome.kind {
        Kind::Proved { stats, rate, prover } => {
            hit(OUTCOME);
            let logs: Vec<usize> = stats.table_heights.iter().map(|&h| log2ceil(h)).collect();
            for (t, (&h, &log)) in stats.table_heights.iter().zip(&logs).enumerate() {
                hit(SHAPE_LOG + t * 32 + log.min(31));
                hit(SHAPE_BOUNDARY + t * 4 + boundary(h));
            }
            hit(COMMITTED_LOG + log2ceil(stats.total_committed) % 32);
            hit(RATE_PROVER + (rate - 1) * 8 + prover % 8);
            let mut tuple: Vec<u8> = logs.iter().map(|&l| l as u8).collect();
            tuple.push(*rate as u8);
            hit(SHAPE_TUPLE + (fnv1a(&tuple) % 1024) as usize);
        }
        Kind::ProveErr { message } => {
            hit(OUTCOME + 1);
            reject(message);
        }
        Kind::AggErr { error } => {
            hit(OUTCOME + 2 + error_code(error));
            if let AggregateError::InvalidInput(message) = error {
                reject(message);
            }
        }
        Kind::Child { result, regions, .. } => {
            hit(OUTCOME + 8 + result.as_ref().err().map_or(4, error_code));
            let code = match result {
                Ok(()) => 0,
                Err(AggregateError::InvalidChild) => 1,
                Err(AggregateError::ProvingFailed) => 2,
                Err(_) => 3,
            };
            for region in regions {
                hit(CHILD_REGION + region.index() * 4 + code);
            }
            if let Err(AggregateError::InvalidInput(message)) = result {
                reject(message);
            }
        }
    }
}
