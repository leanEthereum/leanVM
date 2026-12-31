//! `KECCAK` on memory words, shared by both executors: the words a row reads, the state they give, and the words it
//! writes.

use crate::{CAP_CELLS, KeccakFlags, Op, RATE_CELLS, STATE_CELLS};
use verifier::keccak::STATE_LANES;
use verifier::layout::{
    KECCAK_FLAG_STATE_EVEN, KECCAK_READ_LAYOUTS, KECCAK_WRITE_MODES, Limb, RateLayout, WriteMode, keccak_capacity_limb,
    keccak_read_layout, keccak_write_mode,
};

/// A memory word as its three limbs, low first.
pub type Limbs = [u64; 3];

/// The operands of the capacity run and of the output run, indices into [`KeccakOp`]'s offsets.
pub const KECCAK_OPERAND_CAP: usize = RATE_CELLS;
pub const KECCAK_OPERAND_OUT: usize = RATE_CELLS + 1;

/// A `KECCAK` instruction: its eleven offsets (the nine message words, `cap`, `out`) in the order of their bytecode
/// slots, and its flags.
#[derive(Clone, Copy, Debug)]
pub struct KeccakOp {
    pub offsets: [u32; RATE_CELLS + 2],
    pub flags: KeccakFlags,
}

impl KeccakOp {
    /// # Panics
    ///
    /// If `op` is no `KECCAK`.
    pub fn of(op: &Op) -> Self {
        match *op {
            Op::Keccak { m, cap, out, flags } => {
                let mut offsets = [0; RATE_CELLS + 2];
                offsets[..RATE_CELLS].copy_from_slice(&m);
                (offsets[KECCAK_OPERAND_CAP], offsets[KECCAK_OPERAND_OUT]) = (cap, out);
                Self { offsets, flags }
            }
            op => unreachable!("not a KECCAK: {op:?}"),
        }
    }

    /// Read `c` of a row at frame `fp`, a message word then the capacity cells, is cell `fp + offset + step`: its
    /// `(offset, step)`.
    pub fn cell_parts(&self, c: usize) -> (u32, u32) {
        match c.checked_sub(RATE_CELLS) {
            None => (self.offsets[c], 0),
            Some(k) => (self.offsets[KECCAK_OPERAND_CAP], k as u32),
        }
    }

    pub fn out(&self) -> u32 {
        self.offsets[KECCAK_OPERAND_OUT]
    }
}

/// The mask of a limb's low `n <= 8` bytes.
const fn low_bytes(n: usize) -> u64 {
    if n == 8 { u64::MAX } else { (1 << (8 * n)) - 1 }
}

/// The state's bytes `[from, to)`, at most eight, from a limb's byte 0.
#[inline(always)]
fn bytes_of(lanes: &[u64; STATE_LANES], from: usize, to: usize) -> u64 {
    let (lane, shift) = (from / 8, 8 * (from % 8));
    let mut limb = lanes[lane] >> shift;
    if shift != 0 && to > 8 * (lane + 1) {
        limb |= lanes[lane + 1] << (64 - shift);
    }
    limb & low_bytes(to - from)
}

/// Set the state's bytes `[from, to)`, zero before, to the low bytes of `limb`, which holds no other.
#[inline(always)]
fn set_bytes(lanes: &mut [u64; STATE_LANES], from: usize, to: usize, limb: u64) {
    let (lane, shift) = (from / 8, 8 * (from % 8));
    lanes[lane] |= limb << shift;
    if shift != 0 && to > 8 * (lane + 1) {
        lanes[lane + 1] |= limb >> (64 - shift);
    }
}

/// What each limb of the thirteen words a `KECCAK` reads holds, the nine message words in `layout` then the capacity
/// cells.
const fn read_limbs(layout: RateLayout) -> [[Limb; 3]; STATE_CELLS] {
    let mut limbs = [[Limb::Zero; 3]; STATE_CELLS];
    let mut c = 0;
    while c < STATE_CELLS {
        let mut i = 0;
        while i < 3 {
            limbs[c][i] = if c < RATE_CELLS {
                layout.limb(c, i)
            } else {
                keccak_capacity_limb(c - RATE_CELLS, i)
            };
            i += 1;
        }
        c += 1;
    }
    limbs
}

/// [`read_limbs`] of each read layout, in the order of their flags.
static READ_LIMBS: [[[Limb; 3]; STATE_CELLS]; KECCAK_READ_LAYOUTS] = {
    let mut limbs = [[[Limb::Zero; 3]; STATE_CELLS]; KECCAK_READ_LAYOUTS];
    let mut l = 0;
    while l < KECCAK_READ_LAYOUTS {
        limbs[l] = read_limbs(keccak_read_layout(l));
        l += 1;
    }
    limbs
};

/// What each limb of the thirteen words holds under the write mode `write`, of the output.
const fn write_limbs(write: WriteMode) -> [[Limb; 3]; STATE_CELLS] {
    let mut limbs = [[Limb::Zero; 3]; STATE_CELLS];
    let mut k = 0;
    while k < STATE_CELLS {
        let mut i = 0;
        while i < 3 {
            limbs[k][i] = write.limb(k, i);
            i += 1;
        }
        k += 1;
    }
    limbs
}

/// [`write_limbs`] of each write mode, in the order of their flags.
static WRITE_LIMBS: [[[Limb; 3]; STATE_CELLS]; KECCAK_WRITE_MODES] = {
    let mut limbs = [[[Limb::Zero; 3]; STATE_CELLS]; KECCAK_WRITE_MODES];
    let mut m = 0;
    while m < KECCAK_WRITE_MODES {
        limbs[m] = write_limbs(keccak_write_mode(m));
        m += 1;
    }
    limbs
};

/// The state a `KECCAK` permutes, and `fill`, the read limb that holds no byte of it, from the thirteen words it reads
/// in [`KeccakOp::cell_parts`]' order: the nine message words in the layout `read`, then the four capacity cells.
/// `Err(c)` names read `c`, whose word holds a byte beyond those its layout gives it.
pub fn keccak_input(read: RateLayout, reads: &[Limbs; STATE_CELLS]) -> Result<([u64; STATE_LANES], u64), usize> {
    // The even and odd layouts are lanes: no limb is cut, and every word's top limb is zero. Lane `l` is limb `j % 2`
    // of word `j / 2`, for `j` the lane's place among the low limbs, `l + skip(l)`.
    let lanes_of = |skip: fn(usize) -> usize| -> Result<[u64; STATE_LANES], usize> {
        if let Some(c) = reads.iter().position(|word| word[2] != 0) {
            return Err(c);
        }
        let limbs = reads.as_flattened();
        Ok(std::array::from_fn(|l| {
            let j = l + skip(l);
            limbs[3 * (j / 2) + j % 2]
        }))
    };
    match read {
        // Word 8's second limb is the fill, so the capacity's lanes are a limb further.
        RateLayout::Even => Ok((lanes_of(|l| usize::from(l >= 17))?, reads[RATE_CELLS - 1][1])),
        // Word 0's first limb is the fill.
        RateLayout::Odd => Ok((lanes_of(|_| 1)?, reads[0][0])),
        layout => {
            let table = match layout.read_index() {
                Some(index) => &READ_LIMBS[index],
                None => &read_limbs(layout),
            };
            let (mut lanes, mut fill) = ([0; STATE_LANES], 0);
            for (c, (word, limbs)) in reads.iter().zip(table).enumerate() {
                for (&limb, at) in word.iter().zip(limbs) {
                    match *at {
                        Limb::Bytes(from, to) if limb & !low_bytes(to - from) == 0 => {
                            set_bytes(&mut lanes, from, to, limb)
                        }
                        Limb::Fill => fill = limb,
                        Limb::Zero if limb == 0 => {}
                        _ => return Err(c),
                    }
                }
            }
            Ok((lanes, fill))
        }
    }
}

/// The words a `KECCAK` of mode `write` writes from `out` on, of the output `lanes`: the first `write.words()` of
/// them.
pub fn keccak_writes(write: WriteMode, lanes: &[u64; STATE_LANES]) -> [Limbs; STATE_CELLS] {
    match write {
        // Word `k` is lanes `2 k` and `2 k + 1`, the capacity's a lane further: word 8 is lane 16 alone.
        WriteMode::State(RateLayout::Even) => std::array::from_fn(|k| match k {
            0..8 => [lanes[2 * k], lanes[2 * k + 1], 0],
            8 => [lanes[16], 0, 0],
            _ => [lanes[2 * k - 1], lanes[2 * k], 0],
        }),
        // Word 0 is lane 0 in its second limb, word `k` lanes `2 k - 1` and `2 k`.
        WriteMode::State(RateLayout::Odd) => std::array::from_fn(|k| match k {
            0 => [0, lanes[0], 0],
            _ => [lanes[2 * k - 1], lanes[2 * k], 0],
        }),
        WriteMode::Two => {
            let mut out = [[0; 3]; STATE_CELLS];
            (out[0], out[1]) = ([lanes[0], lanes[1], 0], [lanes[2], lanes[3], 0]);
            out
        }
        write => {
            let table = match write.flag() {
                Some(flag) => &WRITE_LIMBS[flag - KECCAK_FLAG_STATE_EVEN],
                None => &write_limbs(write),
            };
            let mut out = [[0; 3]; STATE_CELLS];
            for (word, limbs) in out.iter_mut().zip(table).take(write.words()) {
                for (limb, at) in word.iter_mut().zip(limbs) {
                    if let Limb::Bytes(from, to) = *at {
                        *limb = bytes_of(lanes, from, to);
                    }
                }
            }
            out
        }
    }
}

/// The thirteen words a state takes in memory, its rate in `layout`, a fill limb zero.
pub fn cells_of_state(layout: RateLayout, lanes: &[u64; STATE_LANES]) -> [Limbs; STATE_CELLS] {
    keccak_writes(WriteMode::State(layout), lanes)
}

/// The lanes of the state its thirteen words `cell(0..13)` hold, its rate in `layout`: [`cells_of_state`]'s inverse.
///
/// # Panics
///
/// If a word holds a byte beyond those its layout gives it.
pub fn state_of_cells(layout: RateLayout, cell: impl Fn(usize) -> Limbs) -> [u64; STATE_LANES] {
    let reads: [Limbs; STATE_CELLS] = std::array::from_fn(cell);
    keccak_input(layout, &reads).expect("a state's words").0
}

const _: () = assert!(RATE_CELLS + CAP_CELLS == STATE_CELLS);

#[cfg(test)]
mod tests {
    use super::*;
    use verifier::layout::{KECCAK_PACKED, keccak_modes_are_valid};

    fn lanes(seed: u64) -> [u64; STATE_LANES] {
        let mut x = seed;
        std::array::from_fn(|_| {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x.wrapping_mul(0x2545_f491_4f6c_dd1d)
        })
    }

    fn layouts() -> Vec<RateLayout> {
        let packed = KECCAK_PACKED.map(RateLayout::Packed);
        [RateLayout::Even, RateLayout::Odd, RateLayout::Head]
            .into_iter()
            .chain(packed)
            .collect()
    }

    /// The bytes of `words`, 24 a word.
    fn bytes(words: &[Limbs]) -> Vec<u8> {
        words.iter().flatten().flat_map(|limb| limb.to_le_bytes()).collect()
    }

    /// A state's words in a layout read back in it give the state, every layout tiles the rate, and a byte set beyond a
    /// word's own is refused at that word.
    #[test]
    fn a_layout_reads_what_it_writes() {
        let state = lanes(0x1234_5678_9abc_def1);
        let rate: Vec<u8> = state[..17].iter().flat_map(|l| l.to_le_bytes()).collect();
        for layout in layouts().into_iter().filter(|&l| l != RateLayout::Head) {
            let words = cells_of_state(layout, &state);
            assert_eq!(keccak_input(layout, &words), Ok((state, 0)), "{layout:?}");
        }
        for layout in layouts() {
            // The words of the head layout are no written state's: build them from the layout's limbs.
            let mut words = [[0u64; 3]; STATE_CELLS];
            let mut held = Vec::new();
            for (c, word) in words.iter_mut().enumerate() {
                for (i, limb) in word.iter_mut().enumerate() {
                    let at = match c.checked_sub(RATE_CELLS) {
                        None => layout.limb(c, i),
                        Some(k) => keccak_capacity_limb(k, i),
                    };
                    if let Limb::Bytes(from, to) = at {
                        *limb = bytes_of(&state, from, to);
                        if c < RATE_CELLS {
                            held.extend(from..to);
                        }
                    }
                }
            }
            assert_eq!(
                held,
                (0..rate.len()).collect::<Vec<_>>(),
                "{layout:?} tiles the rate in order"
            );
            assert_eq!(keccak_input(layout, &words), Ok((state, 0)), "{layout:?}");
            // Every byte of every word, set where the layout holds none, is refused, but in a fill limb.
            for c in 0..STATE_CELLS {
                for b in 0..24 {
                    let limb = match c.checked_sub(RATE_CELLS) {
                        None => layout.limb(c, b / 8),
                        Some(k) => keccak_capacity_limb(k, b / 8),
                    };
                    let free = match limb {
                        Limb::Bytes(from, to) => b % 8 >= to - from,
                        Limb::Zero => true,
                        Limb::Fill => continue,
                    };
                    if free {
                        let mut bad = words;
                        bad[c][b / 8] |= 1 << (8 * (b % 8));
                        assert_eq!(keccak_input(layout, &bad), Err(c), "{layout:?} word {c} byte {b}");
                    }
                }
            }
        }
    }

    /// Each write mode's words hold the output's bytes its description gives, and zero beyond.
    #[test]
    fn the_writes_hold_the_outputs_bytes() {
        let out = lanes(0xfeed_f00d_dead_beef);
        let all: Vec<u8> = out.iter().flat_map(|l| l.to_le_bytes()).collect();
        let padded = |b: &[u8]| [b, &vec![0; 24 - b.len()]].concat();
        let two = keccak_writes(WriteMode::Two, &out);
        assert_eq!(bytes(&two[..2]), [padded(&all[..16]), padded(&all[16..32])].concat());
        assert_eq!(bytes(&keccak_writes(WriteMode::Value, &out)[..1]), padded(&all[..20]));
        for t in KECCAK_PACKED {
            let cut = keccak_writes(WriteMode::Cut(t), &out);
            assert_eq!(bytes(&cut[..2]), [padded(&all[..t]), padded(&all[t..20])].concat());
            assert!(keccak_modes_are_valid(RateLayout::Even, WriteMode::Cut(t)));
        }
        for s in KECCAK_PACKED {
            let state = cells_of_state(RateLayout::Packed(s), &out);
            let mut want = padded(&all[..s]);
            let mut at = s;
            for _ in 1..RATE_CELLS {
                let end = (at + 20).min(136);
                want.extend(padded(&all[at..end]));
                at = end;
            }
            for k in 0..CAP_CELLS {
                want.extend(padded(&all[136 + 16 * k..152 + 16 * k]));
            }
            assert_eq!(bytes(&state), want, "packed {s}");
        }
    }
}
