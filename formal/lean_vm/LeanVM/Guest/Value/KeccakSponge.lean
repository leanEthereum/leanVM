/-
  LeanVM.Guest.Value.KeccakSponge

  A chain of `KECCAK` atoms absorbing message cells, as the compiler lowers `keccak` and
  `keccak_cells`, computes EthLib's Keccak-256 of the message bytes.
-/

module

public import LeanVM.Guest.Value.KeccakLayout
public import Statement.Verifier.Transcript
public import LeanVM.Guest.Word
import LeanVM.ToMathlib.List
import EthLib.Cryptography.Proofs.Hash.Keccak.Overwrite

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 toLEBytes keccak256ToLanesWith RATE_256
  pad paddingByte laneAt_lanesBytes absorbBlocks_add absorbBlocks_congr_read spongeAbsorb_eq
  laneAt_congr byteAtOrZero_pad_of_lt byteAtOrZero_pad_of_le lanes_rate getElem_toLEBytes)
open EthLib.Cryptography.Hash.Keccak.Internal (laneAt absorbBlock absorbBlocks squeezeLanes256)

/-!
# The sponge over message cells

The compiler's `emit_keccak_message` (`crates/lean_compiler/src/lower/builtins.rs` at leanVM
`40f877dc`, with `padded` false) absorbs a message held in cells `P` in `B` blocks of `136` bytes,
one `KECCAK` each: block `k` reads the nine cells from `P[17k/2]` in the layout of `k`'s parity,
XORed into the previous output (the zero state, or the `state=` run, for the first), and writes its
output in the next block's layout, the last in the even layout. With a length `len=` (`final`, the
default) the message is the cells' first `len` bytes, padded by XORing `0x01` into byte `len` and
`0x80` into the last byte of block `len / 136` (`xor_byte`, the cells zero-extended to the nine
cells the last block reads: `padCells`); with `final=0` there is no padding and the cells are
zero-extended to whole blocks.

The blocks absorbed are EthLib's: `absorbBlocks` over Keccak-f[1600] at `RATE_256`, reading the
message a lane at a time (`laneAt`), and Keccak-256 is EthLib's `keccak256ToLanesWith`.

* `keccak_chain`: the `KECCAK` chain over cells `P` absorbs the blocks of `cellsBytes P`;
* `padCells_lanes`: the compiler's padded cells hold the lanes of EthLib's padded message;
* `keccak_final`, `keccak_final_digest`: a `final` chain (after a prefix of whole blocks, the
  `state=` continuation) computes the state, and the digest cells `0`, `1` are the digest halves
  of Keccak-256 of `prefix ++ message`.
-/

namespace LeanVM.Guest.Value.Keccak

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The chain of `KECCAK`s -/

/-- The layout block `k` is read in: its parity (`in_odd: k % 2 == 1`). -/
def inLayout (k : ℕ) : Bool := k % 2 == 1

/-- The layout block `k` of `blocks` writes in: the next block's, the last's even
(`out_odd: !last && k % 2 == 0`). -/
def outLayout (blocks k : ℕ) : Bool := k + 1 != blocks && k % 2 == 0

theorem outLayout_eq {blocks k : ℕ} (hk : k < blocks) :
    outLayout blocks k = if k + 1 < blocks then inLayout (k + 1) else false := by
  unfold outLayout inLayout
  by_cases h : k + 1 < blocks
  · rw [ite_eq_left h]
    have : (k + 1 != blocks) = true := by simp; omega
    rw [this, Bool.true_and]
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
    · simp [hk2]; omega
    · simp [hk2]; omega
  · rw [ite_eq_right h, show k + 1 = blocks by omega]
    simp

/-- Rate lane `l` of block `k` of cells `P`, read from the cells' bytes, is where the nine cells
from `P[17k / 2]` hold it in the layout of `k`. -/
theorem laneAt_cellsBytes_block (P : List E) (k : ℕ) {l : ℕ} (hl : l < 17) :
    laneAt ⟨(cellsBytes P).toArray⟩ (RATE_256 * k + 8 * l) =
      (((P.drop (17 * k / 2)).getD (laneCellIdx (inLayout k) l) 0).limb
        (laneLimb (inLayout k) l)).lane := by
  have hl' : ¬ 17 ≤ l := by omega
  have hidx : 17 * k / 2 + laneCellIdx (inLayout k) l = (17 * k + l) / 2 := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp only [laneCellIdx, inLayout, h, hl', or_false] <;> simp <;> omega
  have hlimb : laneLimb (inLayout k) l = ⟨(17 * k + l) % 2, by omega⟩ := by
    apply Fin.ext
    show laneLimbIdx (inLayout k) l = (17 * k + l) % 2
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp only [laneLimbIdx, inLayout, h, hl', or_false] <;> simp <;> omega
  rw [show RATE_256 * k + 8 * l = 8 * (17 * k + l) by simp only [RATE_256]; ring,
    leLane_cellsBytes, List.getD_drop, hidx, hlimb]

/-- **A chain of `KECCAK`s over message cells absorbs their blocks.** Block `k < B` reads `I k`:
its nine rate cells the previous output `O k` plus the message cells from `17k / 2`, its four
capacity cells `O k`'s; it writes `O (k + 1)`. From `O 0`, the cells of `S0` in the even layout
(the zero state, or a previous output for `state=`), the last output is the cells, in the even
layout, of EthLib's absorption of the first `B` blocks of `cellsBytes P` into `S0`. A message cell
past `P` reads `0`. -/
theorem keccak_chain {P : List E} {S0 : State} {B : ℕ} {I O : ℕ → Fin 13 → E}
    (h0 : O 0 = cellsOfState S0 false)
    (hrate : ∀ k < B, ∀ c : Fin 13, c.val < 9 → I k c = O k c + P.getD (17 * k / 2 + c) 0)
    (hcap : ∀ k < B, ∀ c : Fin 13, 9 ≤ c.val → I k c = O k c)
    (hK : ∀ k < B, KeccakCellsRelation (I k) (inLayout k) (O (k + 1)) (outLayout B k) .all) :
    O B = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨(cellsBytes P).toArray⟩) B 0 S0)) false := by
  have inv : ∀ j ≤ B, O j = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S))
      RATE_256 (laneAt ⟨(cellsBytes P).toArray⟩) j 0 S0)) (if j < B then inLayout j else false) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [h0]
      split <;> rfl
    | succ j ih =>
      intro hj
      have hjB : j < B := by omega
      have hO := ih (by omega)
      rw [ite_eq_left hjB] at hO
      have hb := keccak_block (blk := P.drop (17 * j / 2)) (start := RATE_256 * j)
        (fun c ↦ by
          by_cases hc : c.val < 9
          · rw [ite_eq_left hc, hrate j hjB c hc, hO, List.getD_drop]
          · rw [ite_eq_right hc, hcap j hjB c (by omega), hO, add_zero])
        (fun l hl ↦ laneAt_cellsBytes_block P j hl) (hK j hjB)
      rw [hb, outLayout_eq hjB, absorbBlocks_add, Nat.zero_add]
      rfl
  have := inv B le_rfl
  rwa [ite_eq_right (lt_irrefl B)] at this

/-! ## The padding cells -/

/-- The cell `xor_byte` XORs byte `v` into a message cell with: `v` at byte `pos % 16`, in limb
`0` or `1` (`F128::new(v << 8·(byte % 8), 0)` or `F128::new(0, ·)`, `builtins.rs`). -/
def byteCell (pos v : ℕ) : E :=
  if pos % 16 < 8 then LeanVM.Guest.word (v * 2 ^ (8 * (pos % 16))) 0
  else LeanVM.Guest.word 0 (v * 2 ^ (8 * (pos % 16 - 8)))

/-- `xor_byte(cells, pos, v)`: the message cell holding byte `pos` plus `byteCell pos v`
(`builtins.rs`; a `Zero` cell becomes the constant, a `Const` the constant's sum, a
`Cell` one `XOR` with a constant cell: in each case the sum). -/
def xorByte (cs : List E) (pos v : ℕ) : List E := cs.modify (pos / 16) (· + byteCell pos v)

/-- The cells the last of the `len / 136 + 1` blocks reads up to (`read`, `builtins.rs`). -/
def padRead (len : ℕ) : ℕ := 17 * (len / RATE_256) / 2 + 9

/-- **`emit_keccak_message`'s cells for a message of `len` bytes**: the cells zero-extended to
`padRead len`, `0x01` XORed into byte `len` and `0x80` into the last block's last byte
(`builtins.rs`). -/
def padCells (cells : List E) (len : ℕ) : List E :=
  xorByte (xorByte (cells ++ List.replicate (padRead len - cells.length) 0) len 0x01)
    (RATE_256 * (len / RATE_256 + 1) - 1) 0x80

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
        simp only [this, K.toBytes, Vector.length_toList]
        congr 1; omega
    · rw [getD_append_right' (by simp; omega), ih, length_cellBytes,
        show (c :: cs).getD (j / 16) 0 = cs.getD ((j - 16) / 16) 0 by
          rw [show j / 16 = (j - 16) / 16 + 1 by omega]; rfl]
      congr 1; omega

/-- A byte of a sum of cells is the `XOR` of their bytes. -/
theorem cellByte_add (c d : E) (b : ℕ) : cellByte (c + d) b = cellByte c b ^^^ cellByte d b := by
  have hw : ∀ w : UInt64, ((toLEBytes w).toList).getD (b % 8) 0 =
      (w >>> (8 * (b % 8)).toUInt64).toUInt8 := fun w ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some,
      Vector.getElem_toList, getElem_toLEBytes _ _ (by omega)]
  simp only [cellByte, limb_add, K.toBytes, lane_add, hw]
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

/-- The pad bytes' cells hold their byte where `xor_byte` puts it (checked on the sixteen
positions). -/
theorem cellByte_byteCell_pad (v : ℕ) (hv : v = 1 ∨ v = 0x80) (p b : ℕ) (hp : p < 16)
    (hb : b < 16) :
    cellByte (byteCell p v) b = if b = p then v.toUInt8 else 0 := by
  have h1 : ∀ p, p < 16 → ∀ b, b < 16 → cellByte (byteCell p 1) b = if b = p then 1 else 0 := by
    decide
  have h2 : ∀ p, p < 16 → ∀ b, b < 16 →
      cellByte (byteCell p 0x80) b = if b = p then 0x80 else 0 := by
    decide
  rcases hv with rfl | rfl
  · exact h1 p hp b hb
  · exact h2 p hp b hb

/-- `xor_byte` of a pad byte: byte `j` gains `v` exactly at `j = pos`. -/
theorem getD_xorByte_pad (cs : List E) {pos v : ℕ} (hv : v = 1 ∨ v = 0x80)
    (hpos : pos / 16 < cs.length) (j : ℕ) :
    (cellsBytes (xorByte cs pos v)).getD j 0 =
      (cellsBytes cs).getD j 0 ^^^ if j = pos then v.toUInt8 else 0 := by
  rw [getD_xorByte cs v hpos, ← byteCell_mod,
    cellByte_byteCell_pad v hv _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))]
  congr 1
  by_cases h : j = pos
  · simp [h]
  · have : ¬ (j / 16 = pos / 16 ∧ j % 16 = pos % 16) := fun ⟨h1, h2⟩ ↦ h (by omega)
    by_cases h1 : j / 16 = pos / 16
    · simp [h, h1, show ¬ j % 16 = pos % 16 from fun h2 ↦ this ⟨h1, h2⟩]
    · simp [h, h1]

theorem length_xorByte (cs : List E) (pos v : ℕ) : (xorByte cs pos v).length = cs.length := by
  simp [xorByte]


/-- **The compiler's padded cells hold EthLib's padded message**: for `len ≤ 16 · n` bytes of `n`
cells whose bytes past `len` are zero (the compiler requires a cell wholly past `len` to be a
literal `0`; the bytes past `len` in the last cell are the caller's), the lanes of
`padCells cells len` in the `len / 136 + 1` blocks are those of `pad RATE_256` of the message. -/
theorem padCells_lanes (cells : List E) (len : ℕ) (hlen : len ≤ 16 * cells.length)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) {q : ℕ}
    (hq : q < 17 * (len / RATE_256 + 1)) :
    laneAt ⟨(cellsBytes (padCells cells len)).toArray⟩ (8 * q) =
      laneAt (pad RATE_256 ⟨((cellsBytes cells).take len).toArray⟩) (8 * q) := by
  have byteAt_list : ∀ (l : List UInt8) (i : ℕ), EthLib.Base.byteAtOrZero ⟨l.toArray⟩ i =
      l.getD i 0 := fun l i ↦ by
    rw [EthLib.Base.byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getD_eq_getElem?_getD]
  set ext := cells ++ List.replicate (padRead len - cells.length) 0 with hext
  have hextl : ext.length = max cells.length (padRead len) := by
    simp [hext]; omega
  have hlast : (RATE_256 * (len / RATE_256 + 1) - 1) / 16 < padRead len := by
    simp only [padRead, RATE_256]; omega
  have hextb : ∀ j, (cellsBytes ext).getD j 0 = if j < len then (cellsBytes cells).getD j 0
      else 0 := by
    intro j
    have h1 : (cellsBytes ext).getD j 0 = (cellsBytes cells).getD j 0 := by
      rw [hext, cellsBytes_append, cellsBytes_replicate_zero]
      by_cases hj' : j < 16 * cells.length
      · exact getD_append_left' (by simpa using hj')
      · rw [getD_append_right' (by simp; omega), getD_of_length_le (l := cellsBytes cells)
          (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
    rw [h1]
    split
    · rfl
    · exact hz j (by omega)
  have hsize : (ByteArray.mk ((cellsBytes cells).take len).toArray).size = len := by
    simp [ByteArray.size]; omega
  refine laneAt_congr fun k hk ↦ ?_
  have h136 : RATE_256 = 136 := rfl
  have hq8 : 8 * q + k < RATE_256 * (len / RATE_256 + 1) := by simp only [h136] at *; omega
  rw [byteAt_list, padCells, getD_xorByte_pad _ (Or.inr rfl)
      (by rw [length_xorByte, hextl]; omega),
    getD_xorByte_pad _ (Or.inl rfl) (by rw [hextl]; simp only [padRead, h136]; omega),
    hextb]
  by_cases hj : 8 * q + k < len
  · rw [byteAtOrZero_pad_of_lt _ (by rw [hsize]; exact hj), byteAt_list, ite_eq_left hj,
      ite_eq_right (show ¬ 8 * q + k = len by simp only [h136] at *; omega),
      ite_eq_right (show ¬ 8 * q + k = RATE_256 * (len / RATE_256 + 1) - 1 by simp only [h136] at *; omega)]
    simp [List.getD_eq_getElem?_getD, hj]
  · rw [byteAtOrZero_pad_of_le _ (by rw [hsize]; omega), hsize, ite_eq_right hj, paddingByte,
      ite_eq_left (show 8 * q + k - len < RATE_256 - len % RATE_256 by simp only [h136] at *; omega)]
    have c1 : (8 * q + k - len = 0) = (8 * q + k = len) := propext (by simp only [h136] at *; omega)
    have c2 : (8 * q + k - len + 1 = RATE_256 - len % RATE_256) =
        (8 * q + k = RATE_256 * (len / RATE_256 + 1) - 1) := propext (by simp only [h136] at *; omega)
    simp only [c1, c2]
    by_cases h1 : 8 * q + k = len <;> by_cases h2 : 8 * q + k = RATE_256 * (len / RATE_256 + 1) - 1
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left h2]; decide
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_right h2]; decide
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; decide
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]; decide

/-! ## The hash computed by a chain -/

/-- A digest's two cells are the first two cells of the state it is squeezed from, in the even
layout. -/
theorem digestHalves_squeezeLanes256 (S : State) :
    digestHalves (squeezeLanes256 S) = (cellsOfState S false 0, cellsOfState S false 1) := rfl

/-- **A `final` chain computes the padded message's blocks** (`keccak(...)` and
`keccak_cells(...)` with the default `final`, `builtins.rs`). The message is the first `len`
bytes of `cells`, its bytes past `len` zero; it is absorbed after `pre`, whole blocks already
absorbed into `O 0` (the zero state, `pre = []`, or a `state=` run); the chain is
`keccak_chain`'s over `padCells cells len`, `len / 136 + 1` blocks. Then the last output is the
cells of EthLib's absorption of every block of `pad RATE_256 (pre ++ message)`. -/
theorem keccak_final {cells : List E} {len : ℕ} {pre : List UInt8} {n : ℕ}
    {I O : ℕ → Fin 13 → E}
    (hpre : pre.length = RATE_256 * n) (hlen : len ≤ 16 * cells.length)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (h0 : O 0 = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨pre.toArray⟩) n 0 State.zero)) false)
    (hrate : ∀ k < len / RATE_256 + 1, ∀ c : Fin 13, c.val < 9 →
      I k c = O k c + (padCells cells len).getD (17 * k / 2 + c) 0)
    (hcap : ∀ k < len / RATE_256 + 1, ∀ c : Fin 13, 9 ≤ c.val → I k c = O k c)
    (hK : ∀ k < len / RATE_256 + 1,
      KeccakCellsRelation (I k) (inLayout k) (O (k + 1)) (outLayout (len / RATE_256 + 1) k) .all) :
    O (len / RATE_256 + 1) = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S))
      RATE_256 (laneAt (pad RATE_256 ⟨(pre ++ (cellsBytes cells).take len).toArray⟩))
      (n + (len / RATE_256 + 1)) 0 State.zero)) false := by
  have byteAt_list : ∀ (l : List UInt8) (i : ℕ), EthLib.Base.byteAtOrZero ⟨l.toArray⟩ i =
      l.getD i 0 := fun l i ↦ by
    rw [EthLib.Base.byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getD_eq_getElem?_getD]
  have hdata : ((cellsBytes cells).take len).length = len := by simp; omega
  have hsize : (ByteArray.mk (pre ++ (cellsBytes cells).take len).toArray).size =
      RATE_256 * n + len := by
    simp [ByteArray.size, hpre, hdata]
  rw [keccak_chain h0 hrate hcap hK, absorbBlocks_add _ _ _ n (len / RATE_256 + 1), Nat.zero_add]
  -- The prefix's blocks read the prefix's bytes.
  have hpre' : absorbBlocks (m := Id) (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt (pad RATE_256 ⟨(pre ++ (cellsBytes cells).take len).toArray⟩)) n 0 State.zero =
      absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256 (laneAt ⟨pre.toArray⟩) n 0 State.zero := by
    refine absorbBlocks_congr_read _ lanes_rate _ _ fun p hp h8 ↦ laneAt_congr fun k hk ↦ ?_
    obtain ⟨r, rfl⟩ := h8
    simp only [RATE_256] at hp hpre hsize
    rw [Nat.zero_add, byteAtOrZero_pad_of_lt _ (by rw [hsize]; omega), byteAt_list, byteAt_list,
      getD_append_left' (by rw [hpre]; omega)]
  -- The message's blocks read the padded cells' lanes.
  have hmsg : ∀ T, absorbBlocks (m := Id) (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt (pad RATE_256 ⟨(pre ++ (cellsBytes cells).take len).toArray⟩)) (len / RATE_256 + 1)
      (RATE_256 * n) T =
      absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
        (laneAt ⟨(cellsBytes (padCells cells len)).toArray⟩) (len / RATE_256 + 1) 0 T := by
    intro T
    refine absorbBlocks_congr_read _ lanes_rate _ _ fun p hp h8 ↦ ?_
    obtain ⟨r, rfl⟩ := h8
    rw [Nat.zero_add, padCells_lanes cells len hlen hz (by simp only [RATE_256] at hp ⊢; omega)]
    refine laneAt_congr fun k hk ↦ ?_
    have hsize' : (ByteArray.mk ((cellsBytes cells).take len).toArray).size = len := by
      simp [ByteArray.size, hdata]
    by_cases hj : 8 * r + k < len
    · rw [byteAtOrZero_pad_of_lt _ (by rw [hsize]; omega),
        byteAtOrZero_pad_of_lt _ (by rw [hsize']; exact hj), byteAt_list, byteAt_list,
        getD_append_right' (by rw [hpre]; omega), hpre, Nat.add_assoc, Nat.add_sub_cancel_left]
    · rw [byteAtOrZero_pad_of_le _ (by rw [hsize]; omega),
        byteAtOrZero_pad_of_le _ (by rw [hsize']; omega), hsize, hsize',
        show RATE_256 * n + 8 * r + k - (RATE_256 * n + len) = 8 * r + k - len by omega,
        paddingByte, paddingByte,
        show (RATE_256 * n + len) % RATE_256 = len % RATE_256 by simp [Nat.add_mod]]
  rw [hpre']
  exact congrArg (cellsOfState · false) (hmsg _).symm

/-- **The digest cells of a `final` chain** (`keccak_final`): cells `0` and `1` of the last
output are the digest halves of Keccak-256 of `pre ++ message`. -/
theorem keccak_final_digest {cells : List E} {len : ℕ} {pre : List UInt8} {n : ℕ}
    {I O : ℕ → Fin 13 → E}
    (hpre : pre.length = RATE_256 * n) (hlen : len ≤ 16 * cells.length)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (h0 : O 0 = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨pre.toArray⟩) n 0 State.zero)) false)
    (hrate : ∀ k < len / RATE_256 + 1, ∀ c : Fin 13, c.val < 9 →
      I k c = O k c + (padCells cells len).getD (17 * k / 2 + c) 0)
    (hcap : ∀ k < len / RATE_256 + 1, ∀ c : Fin 13, 9 ≤ c.val → I k c = O k c)
    (hK : ∀ k < len / RATE_256 + 1,
      KeccakCellsRelation (I k) (inLayout k) (O (k + 1)) (outLayout (len / RATE_256 + 1) k) .all) :
    (O (len / RATE_256 + 1) 0, O (len / RATE_256 + 1) 1) =
      digestHalves (Id.run (keccak256ToLanesWith (fun S ↦ pure (keccakF S))
        ⟨(pre ++ (cellsBytes cells).take len).toArray⟩)) := by
  have hdata : ((cellsBytes cells).take len).length = len := by simp; omega
  have hsize : (ByteArray.mk (pre ++ (cellsBytes cells).take len).toArray).size =
      RATE_256 * n + len := by
    simp [ByteArray.size, hpre, hdata]
  have hblocks : (RATE_256 * n + len) / RATE_256 + 1 = n + (len / RATE_256 + 1) := by
    simp only [RATE_256]; omega
  rw [keccak_final hpre hlen hz h0 hrate hcap hK, EthLib.Cryptography.Hash.Keccak.keccak256ToLanesWith,
    EthLib.Cryptography.Hash.Keccak.Internal.keccak256Read]
  change _ = digestHalves (squeezeLanes256 (Id.run (EthLib.Cryptography.Hash.Keccak.Internal.spongeAbsorb
    (fun S ↦ pure (keccakF S)) RATE_256 _ _)))
  rw [spongeAbsorb_eq, hsize, EthLib.Cryptography.Hash.Keccak.blockCount, hblocks,
    digestHalves_squeezeLanes256]

/-- **One block from the zero state** (`keccak(a, b, out, tail=, len=)`, at most `128` bytes, one
`KECCAK` in the even layouts, its capacity cells the zero run `keccak_pad_run() + 1`): the output
is the cells of the padded message's one block absorbed, the digest cells the digest halves of
Keccak-256 of the message. -/
theorem keccak_one {cells : List E} {len : ℕ} {I O : Fin 13 → E}
    (hlen : len ≤ 16 * cells.length) (hlt : len < RATE_256)
    (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (hrate : ∀ c : Fin 13, c.val < 9 → I c = (padCells cells len).getD c 0)
    (hcap : ∀ c : Fin 13, 9 ≤ c.val → I c = 0)
    (hK : KeccakCellsRelation I false O false .all) :
    O = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt (pad RATE_256 ⟨((cellsBytes cells).take len).toArray⟩)) 1 0 State.zero)) false ∧
      (O 0, O 1) = digestHalves (Id.run (keccak256ToLanesWith (fun S ↦ pure (keccakF S))
        ⟨((cellsBytes cells).take len).toArray⟩)) := by
  have hB : len / RATE_256 + 1 = 1 := by rw [Nat.div_eq_of_lt hlt]
  let O' : ℕ → Fin 13 → E := fun k ↦ if k = 0 then cellsOfState State.zero false else O
  let I' : ℕ → Fin 13 → E := fun _ ↦ I
  have h0 : O' 0 = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨([] : List UInt8).toArray⟩) 0 0 State.zero)) false := rfl
  have hrate' : ∀ k < len / RATE_256 + 1, ∀ c : Fin 13, c.val < 9 →
      I' k c = O' k c + (padCells cells len).getD (17 * k / 2 + c) 0 := by
    intro k hk c hc
    obtain rfl : k = 0 := by omega
    simp [I', O', cellsOfState_zero, hrate c hc]
  have hcap' : ∀ k < len / RATE_256 + 1, ∀ c : Fin 13, 9 ≤ c.val → I' k c = O' k c := by
    intro k hk c hc
    obtain rfl : k = 0 := by omega
    simp [I', O', cellsOfState_zero, hcap c hc]
  have hK' : ∀ k < len / RATE_256 + 1,
      KeccakCellsRelation (I' k) (inLayout k) (O' (k + 1)) (outLayout (len / RATE_256 + 1) k)
        .all := by
    intro k hk
    obtain rfl : k = 0 := by omega
    rw [hB]
    exact hK
  have hf := keccak_final (pre := []) (n := 0) rfl hlen hz h0 hrate' hcap' hK'
  have hd := keccak_final_digest (pre := []) (n := 0) rfl hlen hz h0 hrate' hcap' hK'
  simp only [hB, O', one_ne_zero, ↓reduceIte, List.nil_append, Nat.zero_add] at hf hd
  exact ⟨hf, hd⟩

/-- **A `final=0` chain over whole blocks** (`keccak_cells(cells, out, state=, final=0)` with
`16 n = 136 B`): the state after `pre ++ cells`, ready for a later `state=` continuation. -/
theorem keccak_whole {cells : List E} {pre : List UInt8} {n B : ℕ} {I O : ℕ → Fin 13 → E}
    (hpre : pre.length = RATE_256 * n) (hB : 16 * cells.length = RATE_256 * B)
    (h0 : O 0 = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨pre.toArray⟩) n 0 State.zero)) false)
    (hrate : ∀ k < B, ∀ c : Fin 13, c.val < 9 → I k c = O k c + cells.getD (17 * k / 2 + c) 0)
    (hcap : ∀ k < B, ∀ c : Fin 13, 9 ≤ c.val → I k c = O k c)
    (hK : ∀ k < B, KeccakCellsRelation (I k) (inLayout k) (O (k + 1)) (outLayout B k) .all) :
    O B = cellsOfState (Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨(pre ++ cellsBytes cells).toArray⟩) (n + B) 0 State.zero)) false ∧
      (pre ++ cellsBytes cells).length = RATE_256 * (n + B) := by
  have byteAt_list : ∀ (l : List UInt8) (i : ℕ), EthLib.Base.byteAtOrZero ⟨l.toArray⟩ i =
      l.getD i 0 := fun l i ↦ by
    rw [EthLib.Base.byteAtOrZero_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getD_eq_getElem?_getD]
  refine ⟨?_, by rw [List.length_append, hpre, length_cellsBytes, hB, Nat.mul_add]⟩
  rw [keccak_chain h0 hrate hcap hK, absorbBlocks_add _ _ _ n B, Nat.zero_add]
  have hpre' : absorbBlocks (m := Id) (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨(pre ++ cellsBytes cells).toArray⟩) n 0 State.zero =
      absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256 (laneAt ⟨pre.toArray⟩) n 0 State.zero := by
    refine absorbBlocks_congr_read _ lanes_rate _ _ fun p hp h8 ↦ laneAt_congr fun k hk ↦ ?_
    obtain ⟨r, rfl⟩ := h8
    simp only [RATE_256] at hp hpre
    rw [byteAt_list, byteAt_list, getD_append_left' (by rw [hpre]; omega)]
  have hmsg : ∀ T, absorbBlocks (m := Id) (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨(pre ++ cellsBytes cells).toArray⟩) B (RATE_256 * n) T =
      absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256 (laneAt ⟨(cellsBytes cells).toArray⟩) B 0
        T := by
    intro T
    refine absorbBlocks_congr_read _ lanes_rate _ _ fun p hp h8 ↦ laneAt_congr fun k hk ↦ ?_
    rw [Nat.zero_add, byteAt_list, byteAt_list, getD_append_right' (by rw [hpre]; omega), hpre,
      Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [hpre']
  exact congrArg (cellsOfState · false) (hmsg _).symm

/-- **The Fiat-Shamir seed** (`keccak_cells([seed_0, seed_1, pi_0, pi_1], sp, final=0)` in
`verify_sub`): one block of the digests' cells, zero-extended, absorbed into the zero state, is
`keccakF (Compile.seedInput iv pi)`. -/
theorem absorbBlocks_seed (iv pi : Lanes4) :
    Id.run (absorbBlocks (fun S ↦ pure (keccakF S)) RATE_256
      (laneAt ⟨(cellsBytes [(digestHalves iv).1, (digestHalves iv).2, (digestHalves pi).1,
        (digestHalves pi).2]).toArray⟩) 1 0 State.zero) = keccakF (Compile.seedInput iv pi) := by
  refine congrArg keccakF ?_
  ext ⟨i, hi⟩
  rw [show (absorbBlock RATE_256 State.zero (laneAt ⟨(cellsBytes [(digestHalves iv).1,
      (digestHalves iv).2, (digestHalves pi).1, (digestHalves pi).2]).toArray⟩) 0).get ⟨i, hi⟩ =
      State.zero.get ⟨i, hi⟩ ^^^ EthLib.Cryptography.Hash.Keccak.Internal.blockLane RATE_256
        (laneAt ⟨(cellsBytes [(digestHalves iv).1, (digestHalves iv).2, (digestHalves pi).1,
          (digestHalves pi).2]).toArray⟩) 0 i by
      interval_cases i <;> rfl]
  simp only [EthLib.Cryptography.Hash.Keccak.Internal.blockLane, Compile.seedInput,
    State.get_overwrite, State.get_zero, UInt64.zero_xor, Nat.zero_add]
  split
  · rename_i h17
    rw [leLane_cellsBytes]
    interval_cases i <;> simp [digestHalves, limb_zero]
  · rename_i h17
    rw [dite_eq_right (by simp only [RATE_256] at h17; omega)]

end
end LeanVM.Guest.Value.Keccak
