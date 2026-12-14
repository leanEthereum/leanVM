//! `KECCAK` on memory words, shared by both executors: the cells a row reads, the state they give, and the cells it
//! writes.

use crate::{KeccakFlags, Op, RATE_CELLS, STATE_CELLS};
use verifier::keccak::{STATE_LANES, VALUE_AT, VALUE_BYTES};
use verifier::layout::{KECCAK_READ_CELLS, KECCAK_READ_PARTS, keccak_cell_lanes};

/// A `KECCAK` cell as its two low limbs, low first: its top limb is zero.
pub type Limbs = [u64; 2];

pub use verifier::layout::KECCAK_OPERAND_OUT;

/// Read `c`'s operand, an index into [`KeccakOp`]'s offsets, and the step past it (`verifier::layout::KECCAK_READ_PARTS`).
pub const fn keccak_cell(c: usize) -> (usize, u32) {
    let (operand, step) = KECCAK_READ_PARTS[c];
    (operand, step as u32)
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
            let [w0, w1] = cell(c);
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
    layout.map(|(lo, hi)| [lane(lo), lane(hi)])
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
/// under `val` input bytes `VALUE_AT[s]..` from slot `x_s`'s bytes `0..VALUE_BYTES`. `Err(c)` names read `c`, which holds
/// bits its form pins otherwise: under `val` a message cell's value byte or a slot's byte from `VALUE_BYTES` on,
/// without `val` any slot's.
pub fn keccak_input(
    flags: KeccakFlags,
    reads: &[Limbs; KECCAK_READ_CELLS],
) -> Result<([u64; STATE_LANES], u64), usize> {
    let fill = if flags.in_odd {
        reads[0][0]
    } else {
        reads[RATE_CELLS - 1][1]
    };
    let lanes = state_of_cells(flags.in_odd, |c| reads[c]);
    let slots = &reads[STATE_CELLS..];
    if !flags.val {
        return match slots.iter().position(|&s| s != [0; 2]) {
            Some(k) => Err(STATE_CELLS + k),
            None => Ok((lanes, fill)),
        };
    }
    let mut input: [u8; 8 * STATE_LANES] = bytes_of(lanes);
    // `val` is on even rows, where message cell `c` holds input bytes `16c..16c + 16`.
    if let Some(b) = (VALUE_AT[0]..VALUE_AT[1] + VALUE_BYTES).find(|&b| input[b] != 0) {
        return Err(b / 16);
    }
    for (s, cells) in slots.chunks(2).enumerate() {
        let bytes: [u8; 32] = bytes_of(cells.iter().flatten().copied());
        if let Some(b) = (VALUE_BYTES..32).find(|&b| bytes[b] != 0) {
            return Err(STATE_CELLS + 2 * s + b / 16);
        }
        input[VALUE_AT[s]..][..VALUE_BYTES].copy_from_slice(&bytes[..VALUE_BYTES]);
    }
    Ok((std::array::from_fn(|l| limb(&input, l)), fill))
}

/// A placed write at byte `o` of two cells holding `prior`: the cells with the output's first `VALUE_BYTES` bytes at
/// byte `o`, their other bytes their own; then `fill0`, the limb it leaves whole, and `fill1`, the bytes it leaves of
/// the limbs it writes in part, the first's below `o` and the last's past the value.
pub fn place_value(prior: [Limbs; 2], output: &[u64; STATE_LANES], o: usize) -> ([Limbs; 2], [u64; 2]) {
    let mut bytes: [u8; 32] = bytes_of(prior.into_iter().flatten());
    let (first, at) = (o / 8 * 8, o % 8);
    let fill0 = limb(&bytes, if first == 0 { 3 } else { 0 });
    let mut fill1 = [0; 8];
    fill1[..at].copy_from_slice(&bytes[first..o]);
    fill1[at + VALUE_BYTES - 16..].copy_from_slice(&bytes[o + VALUE_BYTES..first + 24]);
    let value: [u8; 24] = bytes_of(output[..3].iter().copied());
    bytes[o..o + VALUE_BYTES].copy_from_slice(&value[..VALUE_BYTES]);
    let cells = [[limb(&bytes, 0), limb(&bytes, 1)], [limb(&bytes, 2), limb(&bytes, 3)]];
    (cells, [fill0, u64::from_le_bytes(fill1)])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// In either layout a state's cells give it back, and each cell's limb with no lane is zero.
    #[test]
    fn cells_of_state_inverts_state_of_cells() {
        let lanes: [u64; STATE_LANES] = std::array::from_fn(|l| (l as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        for odd in [false, true] {
            let cells = cells_of_state(odd, &lanes);
            assert_eq!(state_of_cells(odd, |c| cells[c]), lanes, "odd = {odd}");
            let layout = verifier::layout::keccak_cell_lanes(odd);
            let empty = layout
                .iter()
                .enumerate()
                .flat_map(|(c, &(lo, hi))| [(c, 0, lo), (c, 1, hi)])
                .filter(|&(.., lane)| lane.is_none());
            for (c, k, _) in empty {
                assert_eq!(cells[c][k], 0, "odd = {odd}, cell {c}");
            }
        }
    }
}
