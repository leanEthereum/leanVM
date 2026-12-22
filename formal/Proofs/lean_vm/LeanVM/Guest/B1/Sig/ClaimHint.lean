/-
  LeanVM.Guest.B1.Sig.ClaimHint

  A raw signature's claim cells and its digest input's cells from one hint: `claim_cells`'s words,
  as the numbers they spell, and the bytes they hold.
-/

module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.B1.Sig.ThRow
public import Spec.Guest.Prover
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

/-!
# The claim's cells from the hint

`claim_cells` (`guests/lean_ethereum.py`) builds a claim's five cells and the digest input's cells
from one hint `h` of thirteen words: `P`'s five 32-bit words `h[0..5]`, the root's last four bytes
`h[5]`, its limbs `h[6]`, `h[7]`, and the message's five limbs `h[8..13]`. Every hinted word is in
`K` (`assert_in_k`), and the 32-bit ones are below `2^32` (`range_row`, `rangeRow_sat`).

Each cell is a pair of numbers (`cellOf lo hi`), its limbs' (`cellBytes_cellOf`). The words the
guest sums, with products by `x^32` of numbers below `2^32` and by `y`, are those cells
(`pack32`, `pack_y`), so the claim's cells hold `root ‖ P ‖ M` (`claimCells_bytes`) and the digest's
cells `R ‖ P ‖ root` and the message at their bytes (`digestCells_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Cells of numbers -/

/-- The cell whose limbs `0` and `1` hold the numbers `a` and `b`. -/
def cellOf (a b : ℕ) : E := E.ofLimbs (K.ofBits a) (K.ofBits b) 0

/-- The bytes of a word of a number below `2^64`. -/
theorem toBytes_ofBits {n : ℕ} (h : n < 2 ^ 64) : K.toBytes (K.ofBits n) = leBytes n 8 := by
  rw [kBytes_eq, kToNat_ofBits, Nat.mod_eq_of_lt h]

/-- **A cell's bytes** are its two numbers' little-endian bytes. -/
theorem cellBytes_cellOf {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    cellBytes (cellOf a b) = leBytes a 8 ++ leBytes b 8 := by
  simp only [cellBytes, cellOf, ofLimbs_limb0, ofLimbs_limb1, toBytes_ofBits ha, toBytes_ofBits hb]

/-- The `K` word `x^s`, `s < 64`, is the number `2^s`. -/
theorem word_two_pow_mul {s a : ℕ} (h : 2 ^ s * a < 2 ^ 64) :
    word (2 ^ s) 0 * word a 0 = word (2 ^ s * a) 0 := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, ofBits_two_pow_mul h]
  rfl

theorem word_add_word (a b c d : ℕ) : word a b + word c d = word (a ^^^ c) (b ^^^ d) := by
  rw [word, word, word, add_limbs, K.ofBits_xor, K.ofBits_xor, K.ofBits_zero, add_zero]

/-- **Packing two 32-bit numbers into a word**: `a + x^32 b`. -/
theorem pack32 {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    word a 0 + word (2 ^ 32) 0 * word b 0 = word (a + 2 ^ 32 * b) 0 := by
  rw [word_two_pow_mul (by omega), add_comm, word_add_word, two_pow_mul_xor ha, Nat.zero_xor,
    Nat.add_comm]

/-- **A word and `y` times one**: the cell of the two numbers. -/
theorem pack_y (a b : ℕ) :
    word a 0 + y * word b 0 = cellOf a b := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word b 0 = ofK (K.ofBits b) from rfl,
    ofK_add_y_mul_ofK]
  rfl

/-- The tower generator `y`, as a word. -/
theorem y_word : y = word 0 1 := rfl

/-! ## The claim's cells -/

/-- Two 32-bit numbers in a limb: their four bytes each. -/
theorem leBytes_pack32 {a b : ℕ} (ha : a < 2 ^ 32) :
    leBytes (a + 2 ^ 32 * b) 8 = leBytes a 4 ++ leBytes b 4 := by
  have h := leBytes_add_mul a b 4 4 (by simpa [show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num] using ha)
  rwa [show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num] at h

/-- The hint's numbers: `P`'s five words `p`, the root's last four bytes `rt` and its limbs `l0`,
`l1`, the message's limbs `m`. -/
structure Hint where
  p : ℕ → ℕ
  rt : ℕ
  l0 : ℕ
  l1 : ℕ
  m : ℕ → ℕ

/-- The numbers are in range: the 32-bit ones below `2^32`, the limbs below `2^64`. -/
structure Hint.Ok (h : Hint) : Prop where
  p : ∀ i < 5, h.p i < 2 ^ 32
  rt : h.rt < 2 ^ 32
  l0 : h.l0 < 2 ^ 64
  l1 : h.l1 < 2 ^ 64
  m : ∀ i < 5, h.m i < 2 ^ 64

/-- `P`'s twenty bytes. -/
def Hint.pBytes (h : Hint) : List UInt8 :=
  leBytes (h.p 0) 4 ++ leBytes (h.p 1) 4 ++ leBytes (h.p 2) 4 ++ leBytes (h.p 3) 4 ++ leBytes (h.p 4) 4

/-- `P`'s last four bytes. -/
theorem pBytes_drop (h : Hint) : h.pBytes.drop 16 = leBytes (h.p 4) 4 := by
  rw [Hint.pBytes, List.drop_left' (by simp)]

/-- The root's twenty bytes. -/
def Hint.rootBytes (h : Hint) : List UInt8 := leBytes h.l0 8 ++ leBytes h.l1 8 ++ leBytes h.rt 4

/-- The message's forty bytes. -/
def Hint.msgBytes (h : Hint) : List UInt8 :=
  leBytes (h.m 0) 8 ++ leBytes (h.m 1) 8 ++ leBytes (h.m 2) 8 ++ leBytes (h.m 3) 8 ++ leBytes (h.m 4) 8

theorem length_rootBytes (h : Hint) : h.rootBytes.length = 20 := by simp [Hint.rootBytes]
theorem length_pBytes (h : Hint) : h.pBytes.length = 20 := by simp [Hint.pBytes]
theorem length_msgBytes (h : Hint) : h.msgBytes.length = 40 := by simp [Hint.msgBytes]

section CellBytes

open LeanVM.Protocol.KeccakHash

/-- A cell with a zero top limb is the cell of its sixteen bytes and any bytes after. -/
theorem cellOfBytes_cellBytes (c : E) (hc : c.limb 2 = 0) (rest : List UInt8) :
    Prover.cellOfBytes (cellBytes c ++ rest) = c := by
  have e0 : littleEndianLane (cellBytes c ++ rest) 0 = (c.limb 0).lane := by
    simpa [cellBytes, K.toBytes, List.append_assoc] using leLane_wordBytes_append (c.limb 0).lane
      (wordBytes (c.limb 1).lane ++ rest)
  have e1 : littleEndianLane (cellBytes c ++ rest) 1 = (c.limb 1).lane := by
    rw [leLane_succ]
    simpa [cellBytes, K.toBytes, List.append_assoc, List.drop_left' (length_wordBytes _)] using
      leLane_wordBytes_append (c.limb 1).lane rest
  rw [Prover.cellOfBytes, e0, e1]
  exact (eq_ofLimbs_of_limb2 hc).symm

/-- The cells of the bytes of cells with zero top limbs are the cells. -/
theorem cellsOfBytes_cellsBytes (cs : List E) (h : ∀ c ∈ cs, c.limb 2 = 0) :
    Prover.cellsOfBytes (cellsBytes cs) = cs := by
  apply List.ext_getElem
  · simp [Prover.cellsOfBytes]
  · intro i h1 h2
    have hi : i < cs.length := h2
    simp only [Prover.cellsOfBytes, List.getElem_map, List.getElem_range]
    rw [← cellsBytes_drop cs i, List.drop_eq_getElem_cons hi, cellsBytes_cons,
      cellOfBytes_cellBytes _ (h _ (List.getElem_mem hi))]

end CellBytes

/-- The claim's five cells (`signer[0..5]`) as numbers. -/
def Hint.claimCells (h : Hint) : List E :=
  [cellOf h.l0 h.l1, cellOf (h.rt + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
    cellOf (h.p 3 + 2 ^ 32 * h.p 4) (h.m 0), cellOf (h.m 1) (h.m 2), cellOf (h.m 3) (h.m 4)]

/-- **The claim's cells hold the claim's bytes**: the root, `P`, the message. -/
theorem Hint.claimCells_bytes {h : Hint} (ho : h.Ok) :
    cellsBytes h.claimCells = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  have rt := ho.rt
  have b : ∀ i < 5, h.m i < 2 ^ 64 := ho.m
  have e1 : (h.rt + 2 ^ 32 * h.p 0) < 2 ^ 64 := by have := p 0 (by native_decide); omega
  have e2 : h.p 1 + 2 ^ 32 * h.p 2 < 2 ^ 64 := by have := p 1 (by native_decide); have := p 2 (by native_decide); omega
  have e3 : h.p 3 + 2 ^ 32 * h.p 4 < 2 ^ 64 := by have := p 3 (by native_decide); have := p 4 (by native_decide); omega
  simp only [Hint.claimCells, cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf ho.l0 ho.l1,
    cellBytes_cellOf e1 e2, cellBytes_cellOf e3 (b 0 (by native_decide)), cellBytes_cellOf (b 1 (by native_decide)) (b 2 (by native_decide)),
    cellBytes_cellOf (b 3 (by native_decide)) (b 4 (by native_decide)), Hint.rootBytes, Hint.pBytes, Hint.msgBytes]
  rw [leBytes_pack32 rt, leBytes_pack32 (p 1 (by native_decide)), leBytes_pack32 (p 3 (by native_decide))]
  simp only [List.append_assoc, List.append_nil]

/-! ## The words the guest sums -/

/-- `claim_cells`'s words over the hint's words `hv` (`h[i]` is `hv i`) and `R`'s last four bytes
`r`: `q`, the digest cells `dg[1]`, `dg[2]`, `dg[3]` (with FRAME's first four bytes `f0`), `dg[5]`,
`dg[6]`, `dg[7]` (with the tail `tail`), and the claim's cells. -/
def gq (hv : ℕ → E) : E := hv 3 + word (2 ^ 32) 0 * hv 4

def gdg1 (hv : ℕ → E) (r : E) : E := r + word (2 ^ 32) 0 * hv 0 + y * (hv 1 + word (2 ^ 32) 0 * hv 2)

def gdg2 (hv : ℕ → E) : E := gq hv + y * hv 6

def gdg3 (hv : ℕ → E) (f0 : E) : E := hv 7 + y * (hv 5 + f0)

def gdg5 (hv : ℕ → E) : E := hv 8 + y * hv 9

def gdg6 (hv : ℕ → E) : E := hv 10 + y * hv 11

def gdg7 (hv : ℕ → E) (tail : E) : E := hv 12 + y * tail

def gsig (hv : ℕ → E) (r : E) : List E :=
  [hv 6 + y * hv 7, gdg1 hv r + r + hv 5, gq hv + y * hv 8, hv 9 + y * hv 10, hv 11 + y * hv 12]

/-- The hint's words are the hint's numbers. -/
structure Hint.Words (h : Hint) (hv : ℕ → E) (r : E) (rn : ℕ) : Prop where
  p : ∀ i < 5, hv i = word (h.p i) 0
  rt : hv 5 = word h.rt 0
  l0 : hv 6 = word h.l0 0
  l1 : hv 7 = word h.l1 0
  m : ∀ i < 5, hv (8 + i) = word (h.m i) 0
  r : r = word rn 0

variable {h : Hint} {hv : ℕ → E} {r : E} {rn : ℕ}

theorem Hint.Words.pack_p (hw : h.Words hv r rn) (ho : h.Ok) {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    hv i + word (2 ^ 32) 0 * hv j = word (h.p i + 2 ^ 32 * h.p j) 0 := by
  rw [hw.p i hi, hw.p j hj, pack32 (ho.p i hi) (ho.p j hj)]

theorem e_two : (2 : E) = 0 := CharTwo.two_eq_zero

/-- **The claim's cells** the check writes are the hint's. -/
theorem Hint.Words.gsig_eq (hw : h.Words hv r rn) (ho : h.Ok) : gsig hv r = h.claimCells := by
  have hq : gq hv = word (h.p 3 + 2 ^ 32 * h.p 4) 0 := hw.pack_p ho (i := 3) (j := 4) (by native_decide) (by native_decide)
  have h1 : gdg1 hv r + r + hv 5 = (hv 5 + word (2 ^ 32) 0 * hv 0) + y * (hv 1 + word (2 ^ 32) 0 * hv 2) := by
    unfold gdg1
    linear_combination r * e_two
  have h2 : hv 1 + word (2 ^ 32) 0 * hv 2 = word (h.p 1 + 2 ^ 32 * h.p 2) 0 := hw.pack_p ho (i := 1) (j := 2) (by native_decide) (by native_decide)
  have h3 : hv 5 + word (2 ^ 32) 0 * hv 0 = word (h.rt + 2 ^ 32 * h.p 0) 0 := by
    rw [hw.rt, hw.p 0 (by native_decide), pack32 ho.rt (ho.p 0 (by native_decide))]
  simp only [gsig, Hint.claimCells, h1, h2, h3, hq, hw.l0, hw.l1,
    show hv 8 = word (h.m 0) 0 from hw.m 0 (by native_decide), show hv 9 = word (h.m 1) 0 from hw.m 1 (by native_decide),
    show hv 10 = word (h.m 2) 0 from hw.m 2 (by native_decide), show hv 11 = word (h.m 3) 0 from hw.m 3 (by native_decide),
    show hv 12 = word (h.m 4) 0 from hw.m 4 (by native_decide), pack_y]

/-- **The digest input's cells** `dg[1]`, `dg[2]`, `dg[3]`, `dg[5]`, `dg[6]`, `dg[7]` are the
numbers' cells, with `R`'s last four bytes `rn`, FRAME's first four `f` and the tail `T`. -/
theorem Hint.Words.gdg_eq (hw : h.Words hv r rn) (ho : h.Ok) (hrn : rn < 2 ^ 32) {f T : ℕ} :
    gdg1 hv r = cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2) ∧
    gdg2 hv = cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0 ∧
    gdg3 hv (word (2 ^ 32 * f) 0) = cellOf h.l1 (h.rt + 2 ^ 32 * f) ∧
    gdg5 hv = cellOf (h.m 0) (h.m 1) ∧ gdg6 hv = cellOf (h.m 2) (h.m 3) ∧
    gdg7 hv (word T 0) = cellOf (h.m 4) T := by
  have hq : gq hv = word (h.p 3 + 2 ^ 32 * h.p 4) 0 := hw.pack_p ho (i := 3) (j := 4) (by native_decide) (by native_decide)
  have h2 : hv 1 + word (2 ^ 32) 0 * hv 2 = word (h.p 1 + 2 ^ 32 * h.p 2) 0 :=
    hw.pack_p ho (i := 1) (j := 2) (by native_decide) (by native_decide)
  have h3 : r + word (2 ^ 32) 0 * hv 0 = word (rn + 2 ^ 32 * h.p 0) 0 := by
    rw [hw.r, hw.p 0 (by native_decide), pack32 hrn (ho.p 0 (by native_decide))]
  have h4 : hv 5 + word (2 ^ 32 * f) 0 = word (h.rt + 2 ^ 32 * f) 0 := by
    rw [hw.rt, word_add_word, Nat.xor_comm h.rt, two_pow_mul_xor ho.rt, Nat.xor_self, Nat.add_comm]
  have m : ∀ i, i < 5 → hv (8 + i) = word (h.m i) 0 := hw.m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gdg1, h3, h2, pack_y]
  · rw [gdg2, hq, hw.l0, pack_y]
  · rw [gdg3, h4, hw.l1, pack_y]
  · rw [gdg5, show hv 8 = word (h.m 0) 0 from m 0 (by native_decide), show hv 9 = word (h.m 1) 0 from m 1 (by native_decide),
      pack_y]
  · rw [gdg6, show hv 10 = word (h.m 2) 0 from m 2 (by native_decide), show hv 11 = word (h.m 3) 0 from m 3 (by native_decide),
      pack_y]
  · rw [gdg7, show hv 12 = word (h.m 4) 0 from m 4 (by native_decide), pack_y]

/-- **The digest input's bytes**: its cells `dg[0..8]` are `R`'s, `P`, the root, FRAME, the message
and the tail's. -/
theorem digestCells_bytes (ho : h.Ok) (d0 d4 : E) {rn f T : ℕ} (hrn : rn < 2 ^ 32) (hf : f < 2 ^ 32) (hT : T < 2 ^ 64) :
    cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * f), d4,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) T] =
    cellBytes d0 ++ (leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ leBytes f 4 ++ cellBytes d4 ++
      h.msgBytes ++ leBytes T 8) := by
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  have b : ∀ i < 5, h.m i < 2 ^ 64 := ho.m
  have e1 : (rn + 2 ^ 32 * h.p 0) < 2 ^ 64 := by have := p 0 (by native_decide); omega
  have e2 : h.p 1 + 2 ^ 32 * h.p 2 < 2 ^ 64 := by have := p 1 (by native_decide); have := p 2 (by native_decide); omega
  have e3 : h.p 3 + 2 ^ 32 * h.p 4 < 2 ^ 64 := by have := p 3 (by native_decide); have := p 4 (by native_decide); omega
  have e4 : h.rt + 2 ^ 32 * f < 2 ^ 64 := by have := ho.rt; omega
  simp only [cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf e1 e2, cellBytes_cellOf e3 ho.l0,
    cellBytes_cellOf ho.l1 e4, cellBytes_cellOf (b 0 (by native_decide)) (b 1 (by native_decide)),
    cellBytes_cellOf (b 2 (by native_decide)) (b 3 (by native_decide)), cellBytes_cellOf (b 4 (by native_decide)) hT,
    Hint.rootBytes, Hint.pBytes, Hint.msgBytes]
  rw [leBytes_pack32 hrn, leBytes_pack32 (p 1 (by native_decide)), leBytes_pack32 (p 3 (by native_decide)),
    leBytes_pack32 ho.rt]
  simp only [List.append_assoc, List.append_nil]

/-! ## The range row -/

open LeanVM.Guest.Core LeanVM.Guest.Ref

variable {X : Type}

/-- **What a `range_row` establishes**: the second cells of its two value slots hold numbers below
`2^32` in `K`, its message cell `2`'s high limb is below `2^16`, and every cell it reads has a zero
top limb. -/
theorem rangeRow_facts {a0 a1 b0 b1 c2 : E} {outs : List E}
    (h : KeccakHolds (thFlags 0) (valWords 0 0 c2 0 0 0 0 a0 a1 b0 b1) outs) :
    SlotTail a1 ∧ SlotTail b1 ∧ (c2.limb 1).lane >>> 16 = 0 ∧ a1.limb 2 = 0 ∧ b1.limb 2 = 0 ∧
      c2.limb 2 = 0 := by
  obtain ⟨ht, ⟨h2, -, hs, hu⟩, -⟩ := (valRow_iff (thFlags_val 0)).mp h
  exact ⟨hs, hu, h2, ht 14, ht 16, ht 2⟩

/-- **A `range_row`'s command**, `rangeRow_facts`. -/
theorem rangeRow_sat {rd : Reader} {ρ : X → E} {a0 a1 b0 b1 c2 : Tm X} {outs : List (Tm X)}
    (h : (rangeRow a0 a1 b0 b1 c2 outs).Sat rd ρ) :
    SlotTail (a1.eval ρ) ∧ SlotTail (b1.eval ρ) ∧ ((c2.eval ρ).limb 1).lane >>> 16 = 0 ∧
      (a1.eval ρ).limb 2 = 0 ∧ (b1.eval ρ).limb 2 = 0 ∧ (c2.eval ρ).limb 2 = 0 :=
  rangeRow_facts h.2.2

/-- **A word of `K` below `2^32`**: a slot's second cell that is canonical and has a zero top limb
is the word of a number below `2^32`. -/
theorem slotTail_word {x : E} (ht : SlotTail x) (h2 : x.limb 2 = 0) :
    ∃ n < 2 ^ 32, x = word n 0 := by
  obtain ⟨h0, h1⟩ := ht
  refine ⟨kToNat (x.limb 0), ?_, ?_⟩
  · have e := congrArg UInt64.toNat h0
    rw [UInt64.toNat_shiftRight] at e
    simp only [kToNat]
    have : (32 : UInt64).toNat % 64 = 32 := rfl
    rw [this, Nat.shiftRight_eq_div_pow] at e
    rcases Nat.div_eq_zero_iff.mp e with h | h
    · simp at h
    · exact h
  · rw [eq_ofLimbs_of_limb2 h2, h1]
    show _ = E.ofLimbs (K.ofBits (kToNat (x.limb 0))) (K.ofBits 0) (K.ofBits 0)
    rw [ofBits_kToNat, K.ofBits_zero]

end
end LeanVM.Guest.B1.Sig
