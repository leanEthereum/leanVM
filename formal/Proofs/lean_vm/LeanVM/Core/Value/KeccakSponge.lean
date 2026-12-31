/-
  LeanVM.Core.Value.KeccakSponge

  A chain of `KECCAK` atoms absorbing message cells, as the compiler lowers `keccak` and
  `keccak_cells`, computes Keccak-256 of the message bytes.
-/

module

public import LeanVM.Core.Value.KeccakLayout
public import Spec.Verifier.Transcript
public import LeanVM.Core.Word
public import LeanVM.Protocol.KeccakPad
import LeanVM.ToMathlib.List
import LeanVM.Parameters.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# The sponge over message cells

A hash of the guest absorbs a message
 held in cells `P` in `B` blocks of `136` bytes, one `KECCAK` each: block `k` reads the
nine cells from `P[17k/2]` in the layout of `k`'s parity and continues the state whose thirteen
cells the block before wrote to memory (the zero state for a fresh first block, or the cells a
`state=` argument names). Its output is `absorbBlock` of the block (`KeccakHolds.out_block`,
`KeccakChain.lean`). With a
length `len=` (`final`, the default) the message is the cells' first `len` bytes, padded by XORing
`0x01` into byte `len` and `0x80` into the last byte of block `len / 136` (the cells
zero-extended to the nine cells the last block reads: `padCells`); with `final=0` there is no
padding and the cells are zero-extended to whole blocks.

* `absorbChunks n S bytes`: `n` blocks of `136` bytes absorbed into `S`, no padding;
* `keccak256_eq_absorbChunks`: Keccak-256 is `absorbChunks` of the padded message (`padBytes`)
  from the zero state;
* `chain_absorb`, `chain_last`: a `KECCAK` chain over cells `P` computes
  `absorbChunks B S0 (cellsBytes P)`; `chain_rates`: one whose blocks are each in a layout of its own, the bytes
  their words hold;
* `padCells_bytes`: the compiler's padded cells hold the padded message;
* `final_chain`, `one_block`, `whole_chain`: a `final` chain (after a prefix of whole blocks, the
  `state=` continuation) computes the state, whose digest is `keccak256 (prefix ++ message)`;
  `digestHalves_digestOf`: its two cells are the state's cells `0` and `1` in the even layout.
-/

namespace LeanVM.Core.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## Absorbing whole blocks -/

/-- `n` blocks of `136` bytes absorbed into `S`, without padding. -/
def absorbChunks : ℕ → KeccakState → List UInt8 → KeccakState
  | 0, S, _ => S
  | n + 1, S, bs => absorbChunks n (absorbBlock S (bs.take rate)) (bs.drop rate)

/-- A state's digest: its first four lanes. -/
def digestOf (S : KeccakState) : Digest256 :=
  #v[Keccak.lane S 0, Keccak.lane S 1, Keccak.lane S 2, Keccak.lane S 3]

/-- **An output's value is its digest's first `20` bytes.** -/
theorem outputValue_eq_take (S : KeccakState) : outputValue S = (digestBytes (digestOf S)).take 20 := by
  simp [outputValue, stateBytes, keccakValueBytes, digestBytes, digestOf, List.range_succ, wordBytes]

/-- The padded message Keccak-256 absorbs: its whole blocks, then the padded last block,
`padBytesWith` at `padFirst`. -/
def padBytes (data : List UInt8) : List UInt8 :=
  data.take (rate * (data.length / rate)) ++ padBlock (data.drop (rate * (data.length / rate)))

/-- A block's permutation reads only its first `136` bytes. -/
theorem absorbBlock_take (S : KeccakState) (bs : List UInt8) :
    absorbBlock S (bs.take rate) = absorbBlock S bs := by
  rw [absorbBlock_eq, absorbBlock_eq, xorRate, xorRate]
  refine congrArg keccakF1600 (congrArg Vector.ofFn (funext fun i ↦ ?_))
  split
  · rename_i hi
    congr 1
    unfold littleEndianLane
    refine List.foldl_ext _ _ _ fun acc k hk ↦ ?_
    have hk := List.mem_range.mp hk
    have h8 : 8 * i.val + k < rate := by simp only [rate]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h8, ↓reduceIte]
  · rfl

/-- The last block of `n + 1`. -/
theorem absorbChunks_succ (n : ℕ) (S : KeccakState) (bs : List UInt8) :
    absorbChunks (n + 1) S bs =
      absorbBlock (absorbChunks n S bs) ((bs.drop (rate * n)).take rate) := by
  induction n generalizing S bs with
  | zero => simp [absorbChunks]
  | succ n ih =>
    rw [absorbChunks, ih, absorbChunks, List.drop_drop]
    congr 3
    ring

/-- Blocks absorbed in two runs. -/
theorem absorbChunks_append (n m : ℕ) (S : KeccakState) (bs cs : List UInt8)
    (h : bs.length = rate * n) :
    absorbChunks (n + m) S (bs ++ cs) = absorbChunks m (absorbChunks n S bs) cs := by
  induction n generalizing S bs with
  | zero =>
    rw [Nat.mul_zero, List.length_eq_zero_iff] at h
    subst h
    simp [absorbChunks]
  | succ n ih =>
    rw [show n + 1 + m = (n + m) + 1 by ring, absorbChunks, absorbChunks,
      List.take_append_of_le_length (by rw [h]; simp only [rate]; nlinarith),
      List.drop_append_of_le_length (by rw [h]; simp only [rate]; nlinarith), ih]
    rw [List.length_drop, h]
    simp only [rate]
    ring_nf
    omega

/-- **The Spec's absorption with padding is `absorbChunks` of the padded bytes.** -/
theorem absorb_eq_absorbChunks : ∀ (b : ℕ) (S : KeccakState) (data : List UInt8),
    rate * b ≤ data.length →
      absorb b S data =
        absorbChunks (b + 1) S (data.take (rate * b) ++ padBlock (data.drop (rate * b)))
  | 0, S, data, _ => by
    simp [absorb, absorbChunks, absorbBlock_take]
  | b + 1, S, data, h => by
    have h' : rate ≤ data.length := le_trans (by simp only [rate]; omega) h
    rw [absorb,
      absorb_eq_absorbChunks b _ _ (by rw [List.length_drop]; simp only [rate] at h ⊢; omega)]
    rw [show ∀ S bs, absorbChunks (b + 1 + 1) S bs =
      absorbChunks (b + 1) (absorbBlock S (bs.take rate)) (bs.drop rate) from fun _ _ ↦ rfl]
    rw [List.take_append_of_le_length
        (by simp only [List.length_take]; simp only [rate] at h ⊢; omega),
      List.drop_append_of_le_length
        (by simp only [List.length_take]; simp only [rate] at h ⊢; omega),
      List.take_take, List.drop_take, List.drop_drop]
    have e1 : min rate (rate * (b + 1)) = rate := by simp only [rate]; omega
    have e2 : rate * (b + 1) - rate = rate * b := by simp only [rate]; omega
    have e3 : rate + rate * b = rate * (b + 1) := by ring
    rw [e1, e2, e3]

/-- **Keccak-256 is `absorbChunks` of the padded message from the zero state.** -/
theorem keccak256_eq_absorbChunks (data : List UInt8) :
    keccak256 data =
      digestOf (absorbChunks (data.length / rate + 1) zeroState (padBytes data)) := by
  rw [keccak256_eq_absorb, absorb_eq_absorbChunks _ _ _ (Nat.mul_div_le _ _)]
  rfl

/-! ## The chain of `KECCAK`s -/

/-- The layout block `k` is read in: its parity (`in_odd: k % 2 == 1`). -/
def inLayout (k : ℕ) : Bool := k % 2 == 1

/-- The layout of the block after `b`: the other one. -/
theorem inLayout_succ (b : Nat) : inLayout (b + 1) = !inLayout b := by
  simp only [inLayout]
  rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> simp [h2, Nat.add_mod]

/-- Block `k` of cells `P` read from cell `17k / 2` in its layout is bytes `136k` on. -/
theorem blockBytes_drop (P : List E) (k : ℕ) :
    blockBytes (inLayout k) (P.drop (17 * k / 2)) = (cellsBytes P).drop (rate * k) := by
  rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
  · have : 17 * (2 * t) / 2 = 17 * t := by omega
    simp only [blockBytes, inLayout, this, cellsBytes_drop]
    simp only [rate]
    rw [show (2 * t) % 2 = 0 by omega]
    simp only [beq_iff_eq, zero_ne_one, ↓reduceIte]
    congr 1; ring
  · have : 17 * (2 * t + 1) / 2 = 17 * t + 8 := by omega
    simp only [blockBytes, inLayout, this, cellsBytes_drop, List.drop_drop]
    simp only [rate]
    rw [show (2 * t + 1) % 2 = 1 by omega]
    simp only [beq_self_eq_true, ↓reduceIte]
    congr 1; ring

/-- The state block `k` of a chain continues: `S0` for the first, else the block before's
output. -/
def chainPrev (S0 : KeccakState) (O : ℕ → KeccakState) (k : ℕ) : KeccakState :=
  if k = 0 then S0 else O (k - 1)

/-- **A chain of `KECCAK`s over message cells is `absorbChunks`.** Block `k < B` absorbs the
nine message cells of `P` from `17k / 2` in its layout into the state it continues (`S0`, or the
output `O (k - 1)` of the block before, from the cells it wrote): `O k` is `absorbBlock` of them
(`KeccakHolds.out_block`). The state block `j ≤ B` continues is
`absorbChunks j S0 (cellsBytes P)`. A message cell past `P` reads `0`. -/
theorem chain_absorb {P : List E} {S0 : KeccakState} {B : ℕ} {O : ℕ → KeccakState}
    (hO : ∀ k < B, O k = absorbBlock (chainPrev S0 O k) (blockBytes (inLayout k)
      (P.drop (17 * k / 2)))) :
    ∀ j ≤ B, chainPrev S0 O j = absorbChunks j S0 (cellsBytes P) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [chainPrev, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, hO j (by omega),
      ih (by omega), blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]

/-- The last block's output, `B ≥ 1` blocks. -/
theorem chain_last {P : List E} {S0 : KeccakState} {B : ℕ} {O : ℕ → KeccakState}
    (hO : ∀ k < B, O k = absorbBlock (chainPrev S0 O k) (blockBytes (inLayout k)
      (P.drop (17 * k / 2)))) (hB : 0 < B) :
    O (B - 1) = absorbChunks B S0 (cellsBytes P) := by
  have := chain_absorb hO B le_rfl
  rwa [chainPrev, ite_eq_right (by omega)] at this

/-- **A chain of `KECCAK`s, each block in a layout of its own**: when block `k < B` absorbs the rate its words `blk k`
hold in the layout `l k`, the last output is the state of the blocks' bytes, one after the other. -/
theorem chain_rates {l : ℕ → KeccakLayout} {blk : ℕ → Fin 9 → E} {S0 : KeccakState} {B : ℕ}
    {O : ℕ → KeccakState} (hO : ∀ k < B, O k = absorbBlock (chainPrev S0 O k) ((l k).rate (blk k))) (hB : 0 < B) :
    O (B - 1) = absorbChunks B S0 ((List.range B).flatMap fun k ↦ (l k).rate (blk k)) := by
  have hlen : ∀ j, ((List.range j).flatMap fun k ↦ (l k).rate (blk k)).length = rate * j := by
    intro j
    simp [List.length_flatMap, rate, Nat.mul_comm]
  have key : ∀ j ≤ B, chainPrev S0 O j = absorbChunks j S0 ((List.range j).flatMap fun k ↦ (l k).rate (blk k)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [chainPrev, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, hO j (by omega), ih (by omega),
        List.range_succ, List.flatMap_append, absorbChunks_append _ _ _ _ _ (hlen j), List.flatMap_singleton,
        absorbChunks, absorbChunks, absorbBlock_take]
  have := key B le_rfl
  rwa [chainPrev, ite_eq_right (by omega)] at this

/-! ## The padding cells -/

/-- The cell `xor_byte` XORs byte `v` into a message cell with: `v` at byte `pos % 16`, in limb
`0` or `1` (`F192::new(v << 8·(byte % 8), 0, 0)` or `F192::new(0, ·, 0)`). -/
def byteCell (pos v : ℕ) : E :=
  if pos % 16 < 8 then LeanVM.Core.word (v * 2 ^ (8 * (pos % 16))) 0
  else LeanVM.Core.word 0 (v * 2 ^ (8 * (pos % 16 - 8)))

/-- `xor_byte(cells, pos, v)`: the message cell holding byte `pos` plus `byteCell pos v`
(a `Zero` cell becomes the constant, a `Const` the constant's sum, a
`Cell` one `XOR` with a constant cell: in each case the sum). -/
def xorByte (cs : List E) (pos v : ℕ) : List E := cs.modify (pos / 16) (· + byteCell pos v)

/-- The cells the last of the `len / 136 + 1` blocks reads up to (`read`). -/
def padRead (len : ℕ) : ℕ := 17 * (len / rate) / 2 + 9

/-- **The cells a sponge absorbs for a message of `len` bytes followed by the byte `sfx`**: the
cells zero-extended to `padRead len`, `sfx` XORed into byte `len` and `0x80` into the last block's
last byte. -/
def padCellsWith (sfx : ℕ) (cells : List E) (len : ℕ) : List E :=
  xorByte (xorByte (cells ++ List.replicate (padRead len - cells.length) 0) len sfx)
    (rate * (len / rate + 1) - 1) 0x80

/-- **The padded cells of a message of `len` bytes**, Keccak-256's: `padCellsWith` at `0x01`. -/
def padCells (cells : List E) (len : ℕ) : List E := padCellsWith 0x01 cells len

/-! ## Bytes of cells, one at a time -/

/-- Byte `b < 16` of a cell. -/
def cellByte (c : E) (b : ℕ) : UInt8 := (K.toBytes (c.limb ⟨b / 8 % 2, by omega⟩)).getD (b % 8) 0

theorem getD_append_left' {l l' : List UInt8} {j : ℕ} (h : j < l.length) :
    (l ++ l').getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right' {l l' : List UInt8} {j : ℕ} (h : l.length ≤ j) :
    (l ++ l').getD j 0 = l'.getD (j - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_of_length_le {l : List UInt8} {j : ℕ} (h : l.length ≤ j) : l.getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem kBytes_zero : K.toBytes 0 = List.replicate 8 0 := rfl

/-- The bytes past the cells read zero (the hypothesis `hz` of `keccak_final` for a message of
whole cells). -/
theorem getD_cellsBytes_of_le {cs : List E} {len : ℕ} (hlen : 16 * cs.length ≤ len) :
    ∀ j, len ≤ j → (cellsBytes cs).getD j 0 = 0 := fun _ hj ↦
  getD_of_length_le (by rw [length_cellsBytes]; omega)

/-- **Byte `j` of the bytes of cells** is byte `j % 16` of cell `j / 16`. -/
theorem getD_cellsBytes (cs : List E) (j : ℕ) :
    (cellsBytes cs).getD j 0 = cellByte (cs.getD (j / 16) 0) (j % 16) := by
  induction cs generalizing j with
  | nil =>
    have h8 : j % 16 % 8 < 8 := Nat.mod_lt _ (by norm_num)
    rw [cellsBytes_nil, List.getD_nil, List.getD_nil, cellByte, limb_zero, kBytes_zero,
      List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left h8]
    rfl
  | cons c cs ih =>
    rw [cellsBytes_cons]
    by_cases hj : j < 16
    · rw [getD_append_left' (by simpa using hj), cellBytes, Nat.div_eq_of_lt hj,
        Nat.mod_eq_of_lt hj]
      simp only [List.getD_cons_zero, cellByte]
      by_cases h8 : j < 8
      · rw [getD_append_left' (by simpa [K.toBytes] using h8), Nat.mod_eq_of_lt h8]
        simp [Nat.div_eq_of_lt h8]
      · rw [getD_append_right' (by simp [K.toBytes]; omega)]
        have : j / 8 % 2 = 1 := by omega
        simp only [this, K.toBytes, length_wordBytes]
        congr 1; omega
    · rw [getD_append_right' (by simp; omega), ih, length_cellBytes,
        show (c :: cs).getD (j / 16) 0 = cs.getD ((j - 16) / 16) 0 by
          rw [show j / 16 = (j - 16) / 16 + 1 by omega]; rfl]
      congr 1; omega

theorem getD_wordBytes (w : UInt64) {k : ℕ} (hk : k < 8) :
    (wordBytes w).getD k 0 = (w >>> (8 * k).toUInt64).toUInt8 := by
  simp [wordBytes, List.getD_eq_getElem?_getD, List.getElem?_range hk]

/-- A byte of a sum of cells is the `XOR` of their bytes. -/
theorem cellByte_add (c d : E) (b : ℕ) : cellByte (c + d) b = cellByte c b ^^^ cellByte d b := by
  simp only [cellByte, limb_add, K.toBytes, lane_add, getD_wordBytes _ (Nat.mod_lt b (by norm_num))]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_xor, UInt8.toNat_xor,
    Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem byteCell_mod (pos v : ℕ) : byteCell (pos % 16) v = byteCell pos v := by
  simp [byteCell]

/-- **`xor_byte` XORs one byte**: byte `j` of the cells after `xorByte cs pos v` is byte `j` before,
XORed with byte `j % 16` of `byteCell pos v` in the cell `pos / 16`. -/
theorem getD_xorByte (cs : List E) {pos : ℕ} (v : ℕ) (hpos : pos / 16 < cs.length) (j : ℕ) :
    (cellsBytes (xorByte cs pos v)).getD j 0 = (cellsBytes cs).getD j 0 ^^^
      if j / 16 = pos / 16 then cellByte (byteCell pos v) (j % 16) else 0 := by
  rw [getD_cellsBytes, getD_cellsBytes, xorByte]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : j / 16 = pos / 16
  · rw [h, List.getElem?_eq_getElem hpos]
    simp [cellByte_add]
  · simp only [Ne.symm h, h, ↓reduceIte, UInt8.xor_zero]
    rcases cs[j / 16]? <;> rfl

/-- Byte `r` of the lane of `v · 2^(8q)`, for a byte `v`: `v` at `r = q`, else `0`. -/
theorem laneByte_shift {v q r : ℕ} (hv : v < 256) (hq : q < 8) (hr : r < 8) :
    ((UInt64.ofNat (v * 2 ^ (8 * q))) >>> (8 * r).toUInt64).toUInt8 = if r = q then v.toUInt8 else 0 := by
  have hlt : v * 2 ^ (8 * q) < 2 ^ 64 :=
    calc v * 2 ^ (8 * q) < 2 ^ 8 * 2 ^ (8 * q) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = 2 ^ (8 + 8 * q) := (pow_add 2 8 (8 * q)).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)
  apply UInt8.toNat_inj.mp
  have hs : (8 * r).toUInt64.toNat % 64 = 8 * r := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt,
    Nat.shiftRight_eq_div_pow]
  split_ifs with h
  · subst h
    rw [Nat.mul_div_cancel _ (by positivity), Nat.toUInt8_eq, UInt8.toNat_ofNat']
  · rw [UInt8.toNat_zero]
    rcases Nat.lt_or_gt_of_ne h with h | h
    · rw [show 8 * q = 8 * r + 8 * (q - r) by omega, pow_add, ← Nat.mul_assoc, Nat.mul_comm v,
        Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (pow_dvd_pow 2 (show 8 ≤ 8 * (q - r) by omega)) v)
    · rw [Nat.div_eq_of_lt, Nat.zero_mod]
      calc v * 2 ^ (8 * q) < 2 ^ 8 * 2 ^ (8 * q) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = 2 ^ (8 + 8 * q) := (pow_add 2 8 (8 * q)).symm
        _ ≤ 2 ^ (8 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **A byte in a cell is where `byteCell` puts it**: the paddings' `0x01`, `0x1F` and `0x80`, an
out-of-domain coordinate's index and a leanPCS statement's count. -/
theorem cellByte_byteCell {v : ℕ} (hv : v < 256) {p b : ℕ} (hp : p < 16) (hb : b < 16) :
    cellByte (byteCell p v) b = if b = p then v.toUInt8 else 0 := by
  have hlimb : ∀ x y : ℕ, (LeanVM.Core.word x y).limb ⟨b / 8 % 2, by omega⟩ =
      K.ofBits (if b < 8 then x else y) := by
    intro x y
    by_cases h : b < 8
    · rw [ite_eq_left h, show (⟨b / 8 % 2, _⟩ : Fin 3) = 0 from Fin.ext (by simp only [Fin.val_zero]; omega)]
      rfl
    · rw [ite_eq_right h, show (⟨b / 8 % 2, _⟩ : Fin 3) = 1 from Fin.ext (by simp only [Fin.val_one]; omega)]
      rfl
  unfold cellByte byteCell
  rw [Nat.mod_eq_of_lt hp]
  by_cases hp8 : p < 8 <;> simp only [hp8, ↓reduceIte, hlimb, K.toBytes, K.ofBits] <;>
    rw [getD_wordBytes _ (Nat.mod_lt _ (by norm_num))] <;> by_cases hb8 : b < 8 <;>
    simp only [hb8, ↓reduceIte]
  · rw [Nat.mod_eq_of_lt hb8, laneByte_shift hv hp8 hb8]
  · rw [ite_eq_right (by omega)]; simp
  · rw [ite_eq_right (by omega)]; simp
  · rw [show b % 8 = b - 8 by omega, laneByte_shift hv (by omega) (by omega)]
    simp only [show (b - 8 = p - 8) = (b = p) from propext (by omega)]

/-- `xorByte` of such a byte: byte `j` gains `v` exactly at `j = pos`. -/
theorem getD_xorByte_byte (cs : List E) {pos v : ℕ} (hv : v < 256)
    (hpos : pos / 16 < cs.length) (j : ℕ) :
    (cellsBytes (xorByte cs pos v)).getD j 0 =
      (cellsBytes cs).getD j 0 ^^^ if j = pos then v.toUInt8 else 0 := by
  rw [getD_xorByte cs v hpos, ← byteCell_mod,
    cellByte_byteCell hv (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]
  congr 1
  by_cases h : j = pos
  · simp [h]
  · have : ¬ (j / 16 = pos / 16 ∧ j % 16 = pos % 16) := fun ⟨h1, h2⟩ ↦ h (by omega)
    by_cases h1 : j / 16 = pos / 16
    · simp [h, h1, show ¬ j % 16 = pos % 16 from fun h2 ↦ this ⟨h1, h2⟩]
    · simp [h, h1]

theorem length_xorByte (cs : List E) (pos v : ℕ) : (xorByte cs pos v).length = cs.length := by
  simp [xorByte]

/-- Byte `i` of the padded last block. -/
theorem getD_padBlock (rest : List UInt8) (hr : rest.length < rate) {i : ℕ} (hi : i < rate) :
    (padBlock rest).getD i 0 =
      rest.getD i 0 ^^^ (if i = rest.length then 1 else 0) ^^^
        (if i = rate - 1 then 0x80 else 0) :=
  getD_padBlockWith padFirst rest hr hi

theorem length_padBlock (rest : List UInt8) (hr : rest.length ≤ rate) :
    (padBlock rest).length = rate :=
  length_padBlockWith padFirst rest hr

/-- Byte `j` of the padded message: the message's, `0x01` at its length, `0x80` at the end. -/
theorem getD_padBytes (data : List UInt8) {j : ℕ} (hj : j < rate * (data.length / rate + 1)) :
    (padBytes data).getD j 0 = data.getD j 0 ^^^ (if j = data.length then 1 else 0) ^^^
      (if j = rate * (data.length / rate + 1) - 1 then 0x80 else 0) :=
  getD_padBytesWith padFirst data hj

theorem length_padBytes (data : List UInt8) :
    (padBytes data).length = rate * (data.length / rate + 1) :=
  length_padBytesWith padFirst data

/-- Lists of equal length agreeing at every index are equal. -/
theorem ext_getD {l l' : List UInt8} (hl : l.length = l'.length)
    (h : ∀ j < l.length, l.getD j 0 = l'.getD j 0) : l = l' :=
  List.ext_getD 0 hl h

/-- **The padded cells hold the padded message**: for `len ≤ 16 n` bytes of `n` cells whose bytes
past `len` are zero, the first `136 (len / 136 + 1)` bytes of `padCellsWith sfx cells len` are
`padBytesWith sfx` of the message. -/
theorem padCellsWith_bytes {sfx : ℕ} (hs : sfx = 1 ∨ sfx = 0x1F) (cells : List E) (len : ℕ)
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) :
    (cellsBytes (padCellsWith sfx cells len)).take (rate * (len / rate + 1)) =
      padBytesWith sfx.toUInt8 ((cellsBytes cells).take len) := by
  set ext := cells ++ List.replicate (padRead len - cells.length) 0 with hext
  have hextl : ext.length = max cells.length (padRead len) := by
    simp [hext]; omega
  have hread : rate * (len / rate + 1) ≤ 16 * padRead len := by
    simp only [padRead, rate]; omega
  have hlast : (rate * (len / rate + 1) - 1) / 16 < padRead len := by
    simp only [padRead, rate]; omega
  have hdata : ((cellsBytes cells).take len).length = len := by simp; omega
  have hextb : ∀ j, (cellsBytes ext).getD j 0 = ((cellsBytes cells).take len).getD j 0 := by
    intro j
    have h1 : (cellsBytes ext).getD j 0 = (cellsBytes cells).getD j 0 := by
      rw [hext, cellsBytes_append, cellsBytes_replicate_zero]
      by_cases hj' : j < 16 * cells.length
      · exact getD_append_left' (by simpa using hj')
      · rw [getD_append_right' (by simp; omega), getD_of_length_le (l := cellsBytes cells)
          (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
    rw [h1, List.getD_eq_getElem?_getD (l := List.take _ _), List.getElem?_take]
    by_cases hj : j < len
    · rw [ite_eq_left hj, List.getD_eq_getElem?_getD]
    · rw [ite_eq_right hj, Option.getD_none, hz j (by omega)]
  apply ext_getD
  · rw [length_padBytesWith, hdata, List.length_take, length_cellsBytes, padCellsWith,
      length_xorByte, length_xorByte, hextl]
    simp only [rate] at *
    omega
  · intro j hj
    rw [List.length_take] at hj
    have hj : j < rate * (len / rate + 1) := lt_of_lt_of_le hj (min_le_left _ _)
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj,
      ← List.getD_eq_getElem?_getD, getD_padBytesWith _ _ (by rw [hdata]; exact hj), hdata,
      padCellsWith,
      getD_xorByte_byte _ (by norm_num) (by rw [length_xorByte, hextl]; omega),
      getD_xorByte_byte _ (by rcases hs with rfl | rfl <;> decide)
        (by rw [hextl]; simp only [padRead, rate] at *; omega), hextb]
    rfl

/-- **The compiler's padded cells hold the padded message**: for `len ≤ 16 · n` bytes of `n`
cells whose bytes past `len` are zero (the compiler requires a cell wholly past `len` to be a
literal `0`; the bytes past `len` in the last cell are the caller's), the first
`136 (len / 136 + 1)` bytes of `padCells cells len` are `padBytes` of the message. -/
theorem padCells_bytes (cells : List E) (len : ℕ) (hlen : len ≤ 16 * cells.length)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) :
    (cellsBytes (padCells cells len)).take (rate * (len / rate + 1)) =
      padBytes ((cellsBytes cells).take len) :=
  padCellsWith_bytes (.inl rfl) cells len hlen hz

/-! ## The hash computed by a chain -/

/-- `absorbChunks` reads only the first `136 n` bytes. -/
theorem absorbChunks_take (n : ℕ) (S : KeccakState) (bs : List UInt8) :
    absorbChunks n S (bs.take (rate * n)) = absorbChunks n S bs := by
  induction n generalizing S bs with
  | zero => rfl
  | succ n ih =>
    rw [absorbChunks, absorbChunks, List.take_take, min_eq_left (by simp only [rate]; omega),
      List.drop_take, show rate * (n + 1) - rate = rate * n by simp only [rate]; omega, ih]

/-- A prefix of whole blocks passes through the padding. -/
theorem padBytes_append (pre data : List UInt8) (n : ℕ) (h : pre.length = rate * n) :
    padBytes (pre ++ data) = pre ++ padBytes data :=
  padBytesWith_append padFirst pre data n h

/-- **Keccak-256 after a prefix of whole blocks**: the prefix's blocks, then the padded rest. -/
theorem keccak256_append (pre data : List UInt8) (n : ℕ) (h : pre.length = rate * n) :
    keccak256 (pre ++ data) =
      digestOf (absorbChunks (data.length / rate + 1) (absorbChunks n zeroState pre)
        (padBytes data)) := by
  have hl : (pre ++ data).length / rate = n + data.length / rate := by
    rw [List.length_append, h, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by simp [rate]),
      Nat.add_comm]
  rw [keccak256_eq_absorbChunks, hl, padBytes_append pre data n h, Nat.add_assoc,
    absorbChunks_append _ _ _ _ _ h]

/-- **A digest's two cells are a state's first two cells** in the even layout. -/
theorem digestHalves_digestOf (S : KeccakState) :
    digestHalves (digestOf S) = (cellsOfState S false 0, cellsOfState S false 1) := by
  simp [digestHalves, digestOf, cellsOfState, cellLanes]

/-- **A `final` chain computes Keccak-256** (`keccak(...)` and `keccak_cells(...)` with the
default `final`). The message is the first `len` bytes of `cells`, its bytes past
`len` zero; it is absorbed after `pre`, whole blocks the chain's first block continues (the zero
state for `pre = []`, or the cells a `state=` argument names); the chain is `chain_absorb`'s over
`padCells cells len`, `len / 136 + 1` blocks. Its last output is the state after `pre` and the
padded message, whose digest is Keccak-256 of `pre ++ message`. -/
theorem final_chain {cells : List E} {len : ℕ} {pre : List UInt8} {n : ℕ} {O : ℕ → KeccakState}
    (hpre : pre.length = rate * n) (hlen : len ≤ 16 * cells.length)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (hO : ∀ k < len / rate + 1, O k = absorbBlock (chainPrev (absorbChunks n zeroState pre) O k)
      (blockBytes (inLayout k) ((padCells cells len).drop (17 * k / 2)))) :
    O (len / rate) = absorbChunks (n + (len / rate + 1)) zeroState
        (pre ++ padBytes ((cellsBytes cells).take len)) ∧
      digestOf (O (len / rate)) = keccak256 (pre ++ (cellsBytes cells).take len) := by
  have hdata : ((cellsBytes cells).take len).length = len := by simp; omega
  have hlast := chain_last hO (Nat.succ_pos _)
  rw [Nat.add_sub_cancel, ← absorbChunks_take, padCells_bytes cells len hlen hz,
    ← absorbChunks_append _ _ _ _ _ hpre] at hlast
  refine ⟨hlast, ?_⟩
  rw [hlast, keccak256_append _ _ _ hpre, hdata, absorbChunks_append _ _ _ _ _ hpre]

/-- **One block from the zero state** (`keccak(a, b, out, tail=, len=)`, at most `128` bytes, one
fresh `KECCAK` in the even layout): its output is the state of the padded message, whose digest is
Keccak-256 of the message. -/
theorem one_block {cells : List E} {len : ℕ} {O : KeccakState}
    (hlen : len ≤ 16 * cells.length) (hlt : len < rate)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (hO : O = absorbBlock zeroState (blockBytes false (padCells cells len))) :
    O = absorbChunks 1 zeroState (padBytes ((cellsBytes cells).take len)) ∧
      digestOf O = keccak256 ((cellsBytes cells).take len) := by
  have hB : len / rate = 0 := Nat.div_eq_of_lt hlt
  have h := final_chain (pre := []) (n := 0) (O := fun _ ↦ O) rfl hlen hz (by
    intro k hk
    obtain rfl : k = 0 := by omega
    simpa [chainPrev, absorbChunks, inLayout] using hO)
  simpa [hB] using h

/-- **A `final=0` chain over whole blocks** (`keccak_cells(cells, out, state=, final=0)` with
`16 n = 136 B`): the state after `pre ++ cells`, ready for a later `state=` continuation. -/
theorem whole_chain {cells : List E} {pre : List UInt8} {n B : ℕ} {O : ℕ → KeccakState}
    (hpre : pre.length = rate * n) (hB : 16 * cells.length = rate * B) (hB0 : 0 < B)
    (hO : ∀ k < B, O k = absorbBlock (chainPrev (absorbChunks n zeroState pre) O k)
      (blockBytes (inLayout k) (cells.drop (17 * k / 2)))) :
    O (B - 1) = absorbChunks (n + B) zeroState (pre ++ cellsBytes cells) ∧
      (pre ++ cellsBytes cells).length = rate * (n + B) := by
  refine ⟨?_, by rw [List.length_append, hpre, length_cellsBytes, hB, Nat.mul_add]⟩
  rw [chain_last hO hB0, absorbChunks_append _ _ _ _ _ hpre]

end
end LeanVM.Core.Value.Keccak
