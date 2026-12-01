//! The Keccak component and the calls to it: Keccak-f\[1600\] as a function channel.
//!
//! Each row of the component is one permutation, its input and output lanes virtual columns that the Keccak
//! reduction proves.
//! It pushes a call's lanes in five tuples keyed by the call's request identifier `req`: the input in two, the first
//! two output lanes, then the other output lanes in two more, each switched on by a gate.
//! A caller pulls the tuples of the output lanes it reads: the first two hold a 16-byte digest, the next fourteen a
//! 32-byte one, the last nine the rest of the state a sponge carries.
//!
//! A caller's request identifiers are distinct structure values, so the bus pairs every call with exactly one row:
//! each row's tuples share one `req`, every `req` is pulled once per tuple, and a row pushed for no call, or a call
//! pulling a tuple no row pushes, leaves the bus unbalanced.

use super::{Channels, Column, Direction, Expr, Table, TableBuilder};
use crate::hash::STATE_LANES;

/// The five channels of the Keccak component.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeccakChannels {
    /// The two input channels (`lanes 0..14` and `lanes 14..25`).
    pub inputs: [crate::field::K; 2],
    /// The three output channels (`lanes 0..2`, `lanes 2..16`, `lanes 16..25`).
    pub outputs: [crate::field::K; 3],
}

/// The component's committed columns, after its 25 input and 25 output lanes: the request identifier, then the gates
/// of the second and third output tuples.
pub const KECCAK_REQ: usize = 2 * STATE_LANES;
/// The gate of the second output tuple.
pub const KECCAK_WIDE: usize = KECCAK_REQ + 1;
/// The gate of the third output tuple.
pub const KECCAK_FULL: usize = KECCAK_REQ + 2;

/// Output lanes per tuple: `[0, 2)`, `[2, 16)`, `[16, 25)`.
const OUTPUT_PARTS: [std::ops::Range<usize>; 3] = [0..2, 2..16, 16..25];
/// Input lanes per tuple.
const INPUT_PARTS: [std::ops::Range<usize>; 2] = [0..14, 14..25];

impl KeccakChannels {
    /// Five new channels.
    pub fn new(channels: &mut Channels) -> Self {
        Self {
            inputs: std::array::from_fn(|_| channels.fresh()),
            outputs: std::array::from_fn(|_| channels.fresh()),
        }
    }
}

/// The output lanes a call reads, each a polynomial in the caller's columns.
#[derive(Clone, Debug)]
pub enum CallOutput {
    /// Lanes `0..2`, a 16-byte digest.
    Digest16([Expr; 2]),
    /// Lanes `0..16`, of which a 32-byte digest is the first four.
    Wide(Box<[Expr; 16]>),
    /// All 25 lanes: the state a sponge carries to its next block.
    Full(Box<[Expr; STATE_LANES]>),
}

impl CallOutput {
    fn lanes(&self) -> &[Expr] {
        match self {
            Self::Digest16(lanes) => lanes,
            Self::Wide(lanes) => &lanes[..],
            Self::Full(lanes) => &lanes[..],
        }
    }

    /// How many of the output tuples the call reads: one, two or three.
    pub fn parts(&self) -> usize {
        match self {
            Self::Digest16(_) => 1,
            Self::Wide(_) => 2,
            Self::Full(_) => 3,
        }
    }
}

/// The Keccak component over `rows` permutations: the input lanes, the output lanes, then `req`, `wide` and `full`,
/// the gates of the second and third output tuples.
pub fn keccak_component(channels: &KeccakChannels, rows: u64) -> Table {
    let log_height = crate::multilinear::log2_ceil(rows).max(crate::layout::KECCAK_MIN_STEPS_LOG);
    let mut t = TableBuilder::with_height("keccak", rows, log_height);
    let input: Vec<Expr> = (0..STATE_LANES).map(|l| t.keccak_lane(Column::KeccakIn(l))).collect();
    let output: Vec<Expr> = (0..STATE_LANES).map(|l| t.keccak_lane(Column::KeccakOut(l))).collect();
    // A padding row permutes the zero state, as the reduction's padding steps do.
    let mut zero = [0u64; STATE_LANES];
    crate::hash::keccak_f(&mut zero);
    for (lane, &value) in output.iter().zip(&zero) {
        t.pad(lane, crate::field::K(value));
    }
    let req = t.committed("req");
    let gates = [t.boolean("wide"), t.boolean("full")];
    assert_eq!(
        [req.clone(), gates[0].clone(), gates[1].clone()],
        [KECCAK_REQ, KECCAK_WIDE, KECCAK_FULL].map(Expr::col)
    );
    for (k, part) in INPUT_PARTS.into_iter().enumerate() {
        let coords = [Expr::constant(channels.inputs[k]), req.clone()]
            .into_iter()
            .chain(input[part].iter().cloned())
            .collect();
        t.push(format!("keccak in {k}"), coords);
    }
    for (k, part) in OUTPUT_PARTS.into_iter().enumerate() {
        let coords = [Expr::constant(channels.outputs[k]), req.clone()]
            .into_iter()
            .chain(output[part].iter().cloned())
            .collect();
        let gate = k.checked_sub(1).map(|g| &gates[g]);
        t.flush(Direction::Push, format!("keccak out {k}"), coords, gate);
    }
    t.build()
}

/// Pull one call's tuples into the table `t`: the input lanes, and the output lanes `output` reads, keyed by the
/// call's request identifier `req`, a structure value no other call shares.
/// With `gate`, a boolean column of `t`, the call is made only on the rows where it is 1, and every coordinate must be
/// linear.
pub fn keccak_call(
    t: &mut TableBuilder,
    channels: &KeccakChannels,
    label: &str,
    req: &Expr,
    input: &[Expr; STATE_LANES],
    output: &CallOutput,
    gate: Option<&Expr>,
) {
    keccak_inputs(t, channels, label, req, input, gate);
    keccak_outputs(t, channels, label, req, output, gate);
}

/// Pull a call's input tuples alone: a sponge's next block reads the output, in a row of its own.
pub fn keccak_inputs(
    t: &mut TableBuilder,
    channels: &KeccakChannels,
    label: &str,
    req: &Expr,
    input: &[Expr; STATE_LANES],
    gate: Option<&Expr>,
) {
    for (k, part) in INPUT_PARTS.into_iter().enumerate() {
        let coords = [Expr::constant(channels.inputs[k]), req.clone()]
            .into_iter()
            .chain(input[part].iter().cloned())
            .collect();
        t.flush(Direction::Pull, format!("{label}: in {k}"), coords, gate);
    }
}

/// Pull a call's output tuples alone, the ones `output` reads.
pub fn keccak_outputs(
    t: &mut TableBuilder,
    channels: &KeccakChannels,
    label: &str,
    req: &Expr,
    output: &CallOutput,
    gate: Option<&Expr>,
) {
    let lanes = output.lanes();
    for (k, part) in OUTPUT_PARTS.into_iter().take(output.parts()).enumerate() {
        let coords = [Expr::constant(channels.outputs[k]), req.clone()]
            .into_iter()
            .chain(lanes[part].iter().cloned())
            .collect();
        t.flush(Direction::Pull, format!("{label}: out {k}"), coords, gate);
    }
}

/// Pull one output tuple of a call alone: `part` 0 for lanes `0..2`, 1 for `2..16`, 2 for `16..25`, `lanes` exactly
/// that many. A sponge's next row reads the last part of the call before it, the part a digest's reader skips.
///
/// # Panics
///
/// If `lanes` is not the part's width.
pub fn keccak_output_part(
    t: &mut TableBuilder,
    channels: &KeccakChannels,
    label: &str,
    req: &Expr,
    part: usize,
    lanes: &[Expr],
    gate: Option<&Expr>,
) {
    assert_eq!(lanes.len(), OUTPUT_PARTS[part].len(), "a lane per lane of the part");
    let coords = [Expr::constant(channels.outputs[part]), req.clone()]
        .into_iter()
        .chain(lanes.iter().cloned())
        .collect();
    t.flush(Direction::Pull, format!("{label}: out {part}"), coords, gate);
}
