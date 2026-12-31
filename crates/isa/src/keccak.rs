//! `KECCAK` on memory words, shared by both executors: the words a row reads, the state they give, and the words it
//! writes.

use crate::{CAP_CELLS, KeccakFlags, Op, RATE_CELLS, STATE_CELLS};
use verifier::keccak::STATE_LANES;
use verifier::layout::{Limb, RateLayout, WriteMode, keccak_capacity_limb};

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

/// The state a `KECCAK` permutes, and `fill`, the read limb that holds no byte of it, from the thirteen words it reads
/// in [`KeccakOp::cell_parts`]' order: the nine message words in the layout `read`, then the four capacity cells.
/// `Err(c)` names read `c`, whose word holds a byte beyond those its layout gives it.
pub fn keccak_input(read: RateLayout, reads: &[Limbs; STATE_CELLS]) -> Result<([u64; STATE_LANES], u64), usize> {
    // The layout a constant, the loop compiles to straight-line moves.
    #[inline(always)]
    fn input(limb_of: impl Fn(usize, usize) -> Limb, reads: &[Limbs; STATE_CELLS]) -> Result<([u64; 25], u64), usize> {
        let (mut lanes, mut fill) = ([0; STATE_LANES], 0);
        for (c, word) in reads.iter().enumerate() {
            for (i, &limb) in word.iter().enumerate() {
                match limb_of(c, i) {
                    Limb::Bytes(from, to) if limb & !low_bytes(to - from) == 0 => set_bytes(&mut lanes, from, to, limb),
                    Limb::Fill => fill = limb,
                    Limb::Zero if limb == 0 => {}
                    _ => return Err(c),
                }
            }
        }
        Ok((lanes, fill))
    }
    let of = |layout: RateLayout| {
        move |c: usize, i: usize| match c.checked_sub(RATE_CELLS) {
            None => layout.limb(c, i),
            Some(k) => keccak_capacity_limb(k, i),
        }
    };
    match read {
        RateLayout::Even => input(of(RateLayout::Even), reads),
        RateLayout::Odd => input(of(RateLayout::Odd), reads),
        RateLayout::Head => input(of(RateLayout::Head), reads),
        layout => input(of(layout), reads),
    }
}

/// The words a `KECCAK` of mode `write` writes from `out` on, of the output `lanes`: the first `write.words()` of
/// them.
pub fn keccak_writes(write: WriteMode, lanes: &[u64; STATE_LANES]) -> [Limbs; STATE_CELLS] {
    #[inline(always)]
    fn words(write: WriteMode, lanes: &[u64; STATE_LANES]) -> [Limbs; STATE_CELLS] {
        let mut out = [[0; 3]; STATE_CELLS];
        for (k, word) in out.iter_mut().enumerate().take(write.words()) {
            for (i, limb) in word.iter_mut().enumerate() {
                if let Limb::Bytes(from, to) = write.limb(k, i) {
                    *limb = bytes_of(lanes, from, to);
                }
            }
        }
        out
    }
    match write {
        WriteMode::State(RateLayout::Even) => words(WriteMode::State(RateLayout::Even), lanes),
        WriteMode::State(RateLayout::Odd) => words(WriteMode::State(RateLayout::Odd), lanes),
        WriteMode::Two => words(WriteMode::Two, lanes),
        WriteMode::Value => words(WriteMode::Value, lanes),
        write => words(write, lanes),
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
