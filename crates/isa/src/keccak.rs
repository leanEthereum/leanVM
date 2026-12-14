//! `KECCAK` on memory words, shared by both executors: the cells a row reads, the state they give, and the cells it
//! writes.

use crate::{KeccakFlags, Op, RATE_CELLS, STATE_CELLS};
use verifier::keccak::{STATE_LANES, VALUE_AT, VALUE_BYTES};
use verifier::layout::{KECCAK_READ_CELLS, keccak_cell_lanes, placed_cells};

/// A cell's three limbs, low first. A state's cell holds two lanes, its top limb zero; a value cell a value's bytes.
pub type Limbs = [u64; 3];

/// Per cell a `KECCAK` reads, the nine message cells, the four capacity cells, then the two value cells, its operand
/// (an index into [`KeccakOp`]'s offsets) and the step past it.
#[rustfmt::skip]
const CELLS: [(usize, u32); KECCAK_READ_CELLS] = [
    (0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (6, 0), (6, 1), (6, 2), (6, 3),
    (8, 0), (9, 0),
];
/// The offset operand of the output run, an index into [`KeccakOp`]'s offsets.
pub const KECCAK_OPERAND_OUT: usize = 7;

/// Read `c`'s operand, an index into [`KeccakOp`]'s offsets, and the step past it.
pub const fn keccak_cell(c: usize) -> (usize, u32) {
    CELLS[c]
}

/// A `KECCAK` instruction: its ten offsets (the four `m`, `tail`, `b8`, `cap`, `out`, the two `x`) in the order of
/// their bytecode slots, and its flags.
#[derive(Clone, Copy, Debug)]
pub struct KeccakOp {
    pub offsets: [u32; 10],
    pub flags: KeccakFlags,
}

impl KeccakOp {
    /// # Panics
    ///
    /// If `op` is no `KECCAK`.
    pub fn of(op: &Op) -> Self {
        match *op {
            Op::Keccak {
                m,
                tail,
                b8,
                cap,
                out,
                x,
                flags,
            } => Self {
                offsets: [m[0], m[1], m[2], m[3], tail, b8, cap, out, x[0], x[1]],
                flags,
            },
            op => unreachable!("not a KECCAK: {op:?}"),
        }
    }

    /// Read `c` of a row at frame `fp` is cell `fp + offset + step`: its `(offset, step)`.
    pub fn cell_parts(&self, c: usize) -> (u32, u32) {
        let (operand, step) = keccak_cell(c);
        (self.offsets[operand], step)
    }

    pub fn out(&self) -> u32 {
        self.offsets[KECCAK_OPERAND_OUT]
    }
}

/// The lanes a state's thirteen cells `cell(0..13)` hold, its rate in a layout (`keccak_cell_lanes`).
pub fn state_of_cells(odd: bool, cell: impl Fn(usize) -> Limbs) -> [u64; STATE_LANES] {
    // The layout a constant, the loop compiles to straight-line moves.
    fn read<const ODD: bool>(cell: impl Fn(usize) -> Limbs) -> [u64; STATE_LANES] {
        let mut s = [0; STATE_LANES];
        for (c, &(lo, hi)) in const { keccak_cell_lanes(ODD) }.iter().enumerate() {
            let [w0, w1, _] = cell(c);
            if let Some(l) = lo {
                s[l] = w0;
            }
            if let Some(h) = hi {
                s[h] = w1;
            }
        }
        s
    }
    if odd { read::<true>(cell) } else { read::<false>(cell) }
}

/// The thirteen cells a state takes in memory, its rate in a layout, a limb with no lane zero: [`state_of_cells`]'s
/// inverse.
pub fn cells_of_state(odd: bool, lanes: &[u64; STATE_LANES]) -> [Limbs; STATE_CELLS] {
    let layout = if odd {
        const { keccak_cell_lanes(true) }
    } else {
        const { keccak_cell_lanes(false) }
    };
    let lane = |l: Option<usize>| l.map_or(0, |l| lanes[l]);
    layout.map(|(lo, hi)| [lane(lo), lane(hi), 0])
}

/// The little-endian bytes of `limbs`.
fn bytes_of<const N: usize>(limbs: impl IntoIterator<Item = u64>) -> [u8; N] {
    let mut bytes = [0; N];
    for (chunk, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
        *chunk = limb.to_le_bytes();
    }
    bytes
}

/// Limb `l` of `bytes`.
fn limb(bytes: &[u8], l: usize) -> u64 {
    u64::from_le_bytes(bytes[8 * l..][..8].try_into().unwrap())
}

/// The state a `KECCAK` of flags `flags` permutes, and `fill`, the read limb that holds no lane, from the words it
/// reads in [`KeccakOp::cell_parts`]' order: the message cells in the layout `in_odd` names, the capacity cells, and
/// under `val` input bytes `VALUE_AT[s]..` from value cell `x_s`'s bytes `0..VALUE_BYTES`. `Err(c)` names read `c`,
/// which holds bits its form pins otherwise: a state cell's top limb, under `val` a message cell's value byte or a
/// value cell's byte from `VALUE_BYTES` on, without `val` any value cell's.
pub fn keccak_input(
    flags: KeccakFlags,
    reads: &[Limbs; KECCAK_READ_CELLS],
) -> Result<([u64; STATE_LANES], u64), usize> {
    if let Some(c) = reads[..STATE_CELLS].iter().position(|cell| cell[2] != 0) {
        return Err(c);
    }
    let fill = if flags.in_odd {
        reads[0][0]
    } else {
        reads[RATE_CELLS - 1][1]
    };
    let lanes = state_of_cells(flags.in_odd, |c| reads[c]);
    let slots = &reads[STATE_CELLS..];
    if !flags.val {
        return match slots.iter().position(|&s| s != [0; 3]) {
            Some(k) => Err(STATE_CELLS + k),
            None => Ok((lanes, fill)),
        };
    }
    let mut input: [u8; 8 * STATE_LANES] = bytes_of(lanes);
    // `val` is on even rows, where message cell `c` holds input bytes `16c..16c + 16`.
    if let Some(b) = (VALUE_AT[0]..VALUE_AT[1] + VALUE_BYTES).find(|&b| input[b] != 0) {
        return Err(b / 16);
    }
    for (s, cell) in slots.iter().enumerate() {
        let bytes: [u8; 24] = bytes_of(cell.iter().copied());
        if bytes[VALUE_BYTES..].iter().any(|&b| b != 0) {
            return Err(STATE_CELLS + s);
        }
        input[VALUE_AT[s]..][..VALUE_BYTES].copy_from_slice(&bytes[..VALUE_BYTES]);
    }
    Ok((std::array::from_fn(|l| limb(&input, l)), fill))
}

/// The output's value as a value cell: its first [`VALUE_BYTES`] bytes in three limbs.
pub fn value_cell(output: &[u64; STATE_LANES]) -> Limbs {
    let mut bytes: [u8; 24] = bytes_of(output[..3].iter().copied());
    bytes[VALUE_BYTES..].fill(0);
    [limb(&bytes, 0), limb(&bytes, 1), limb(&bytes, 2)]
}

/// A placed write at byte `o` of the [`placed_cells`] cells holding `prior` (their low two limbs): the cells with the
/// output's first [`VALUE_BYTES`] bytes at byte `o`, their other bytes their own; then the fills `[fill_b, part_b,
/// part_a, fill_a]`: the limb wholly below the value, the bytes below it of the limb it starts in, the bytes past it of
/// the limb it ends in (at their own positions), the limb wholly past it, zero where there is none.
pub fn place_value(prior: &[[u64; 2]], output: &[u64; STATE_LANES], o: usize) -> (Vec<Limbs>, [u64; 4]) {
    let n = placed_cells(o);
    assert_eq!(prior.len(), n, "a placed write at byte {o} writes {n} cells");
    let mut bytes: Vec<u8> = prior.iter().flatten().flat_map(|limb| limb.to_le_bytes()).collect();
    let end = o + VALUE_BYTES;
    let mut fills = [0; 4];
    for k in 0..2 * n {
        let (from, to) = (8 * k, 8 * k + 8);
        let own = limb(&bytes, k);
        if to <= o {
            fills[0] = own;
        } else if from >= end {
            fills[3] = own;
        } else {
            let keep = |range: core::ops::Range<usize>| {
                let mut b = [0u8; 8];
                for j in range {
                    b[j] = bytes[from + j];
                }
                u64::from_le_bytes(b)
            };
            if from < o {
                fills[1] = keep(0..o - from);
            }
            if to > end {
                fills[2] = keep(end - from..8);
            }
        }
    }
    let value: [u8; 24] = bytes_of(output[..3].iter().copied());
    bytes[o..end].copy_from_slice(&value[..VALUE_BYTES]);
    let cells = (0..n)
        .map(|c| [limb(&bytes, 2 * c), limb(&bytes, 2 * c + 1), 0])
        .collect();
    (cells, fills)
}
