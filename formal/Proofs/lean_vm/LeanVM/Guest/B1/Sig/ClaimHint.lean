/-
  LeanVM.Guest.B1.Sig.ClaimHint

  A raw signature's claim cells and its digest input's cells from one hint: `claim_cells`'s words,
  as the numbers they spell, and the bytes they hold.
-/

module

public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.HintWords
import LeanVM.Core.Value.Tower
import LeanVM.Facts.Lanes
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
# The claim's cells from the hint

`claim_cells` (`LeanVM/Guest/Program/`) builds a claim's five cells and the digest input's cells
from one hint `h` of thirteen words: `P`'s five 32-bit words `h[0..5]`, the root's last four bytes
`h[5]`, its limbs `h[6]`, `h[7]`, and the message's five limbs `h[8..13]`. Every hinted word is in
`K` (`assert_in_k`), and the 32-bit ones are below `2^32` (`range_row`, `rangeRow_sat`).

The honest hint of a claim's bytes is `Hint.ofBytes` (`Hint.ofBytes_words`).

Each cell is a pair of numbers (`cellOf lo hi`), its limbs' (`cellBytes_cellOf`). The words the
guest sums, with products by `x^32` of numbers below `2^32` and by `y`, are those cells
(`pack32`, `pack_y`), so the claim's cells hold `root ‖ P ‖ M` (`claimCells_bytes`) and the digest's
cells `R ‖ P ‖ root` and the message at their bytes (`digestCells_bytes`). The root is also one word,
its value's (`Hint.Words.groot_eq`), and the hashes' word `0` is `P`'s first sixteen bytes
(`Hint.Words.gc0_holds`, `gc0_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Core.Value LeanVM.Core.Value.Keccak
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

/-! ## A hint's words, from bytes -/

section HintWords

open LeanVM.Protocol.KeccakHash

/-- Byte `k` of a number of bytes. -/
theorem leNat_div_mod (c : List UInt8) (k : ℕ) : leNat c / 256 ^ k % 256 = (c.getD k 0).toNat := by
  induction c generalizing k with
  | nil => simp [leNat]
  | cons x c ih =>
    have hx := x.toNat_lt
    cases k with
    | zero =>
      simp only [leNat_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
      omega
    | succ k =>
      rw [List.getD_cons_succ, ← ih k, pow_succ', ← Nat.div_div_eq_div_mul,
        show leNat (x :: c) / 256 = leNat c by rw [leNat_cons]; omega]

/-- **A lane read from bytes is the number of its first eight.** -/
theorem lane_leNat (b : List UInt8) : littleEndianLane b 0 = UInt64.ofNat (leNat (b.take 8)) := by
  have hl : leNat (b.take 8) < 2 ^ 64 := by
    have := leNat_lt (b.take 8)
    have h8 : (b.take 8).length ≤ 8 := by simp
    calc _ < 256 ^ (b.take 8).length := this
      _ ≤ 256 ^ 8 := Nat.pow_le_pow_right (by norm_num) h8
      _ = 2 ^ 64 := by norm_num
  refine eq_of_bytes fun k hk => ?_
  rw [byteOf_littleEndianLane _ hk]
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hl,
    show 2 ^ (8 * k) = 256 ^ k by rw [pow_mul]; norm_num, leNat_div_mod,
    show (b.take 8).getD k 0 = b.getD k 0 by
      simp [List.getD_eq_getElem?_getD, hk]]

/-- A hint's `K` word of up to eight bytes is the word of their number. -/
theorem lowBytesWord_eq_leNat (b : List UInt8) : Prover.lowBytesWord b = word (leNat (b.take 8)) 0 := by
  rw [Prover.lowBytesWord, lane_leNat]
  rfl

/-- A hint's cell of bytes is the cell of the numbers of its two halves. -/
theorem cellOfBytes_eq (b : List UInt8) :
    Prover.cellOfBytes b = cellOf (leNat (b.take 8)) (leNat ((b.drop 8).take 8)) := by
  rw [Prover.cellOfBytes, littleEndianLane_eq_drop b 1, Nat.mul_one, lane_leNat, lane_leNat]
  rfl

/-- The number of at most `n` bytes. -/
theorem leNat_take_lt (b : List UInt8) (n : ℕ) : leNat (b.take n) < 2 ^ (8 * n) := by
  have := leNat_lt (b.take n)
  have h : (b.take n).length ≤ n := by simp
  calc _ < 256 ^ (b.take n).length := this
    _ ≤ 256 ^ n := Nat.pow_le_pow_right (by norm_num) h
    _ = 2 ^ (8 * n) := by rw [pow_mul]; norm_num

/-- Bytes `a` to `a + k - 1` of a string are their number's. -/
theorem leBytes_chunk {l : List UInt8} {a k : ℕ} (h : a + k ≤ l.length) :
    leBytes (leNat ((l.drop a).take k)) k = (l.drop a).take k := by
  have := leBytes_leNat ((l.drop a).take k)
  rwa [List.length_take, List.length_drop, min_eq_left (by omega)] at this

/-- **A cell of sixteen bytes or more holds them.** -/
theorem cellBytes_cellOfBytes {b : List UInt8} (hb : 16 ≤ b.length) :
    cellBytes (Prover.cellOfBytes b) = b.take 16 := by
  rw [cellOfBytes_eq, cellBytes_cellOf (leNat_take_lt b 8) (leNat_take_lt (b.drop 8) 8),
    show leBytes (leNat (b.take 8)) 8 = b.take 8 from leBytes_chunk (a := 0) (by omega), leBytes_chunk (by omega),
    ← List.take_add]

/-- **A short word is a number**: the word of at most eight bytes is the word of the number whose
little-endian bytes they are. -/
theorem lowBytesWord_eq {c : List UInt8} (hc : c.length ≤ 8) : Prover.lowBytesWord c = word (leNat c) 0 := by
  rw [lowBytesWord_eq_leNat, List.take_of_length_le hc]

/-- A word of at most four bytes is the word of a number below `2^32`. -/
theorem lowBytesWord_lt {c : List UInt8} (hc : c.length ≤ 4) : ∃ n < 2 ^ 32, Prover.lowBytesWord c = word n 0 :=
  ⟨leNat c, by simpa [List.take_of_length_le hc] using leNat_take_lt c 4, lowBytesWord_eq (by omega)⟩

theorem isInK_lowBytesWord (c : List UInt8) : IsInK (Prover.lowBytesWord c) := ofK_isInK _

end HintWords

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
    simpa [cellBytes, K.toBytes, List.append_assoc] using littleEndianLane_wordBytes_append (c.limb 0).lane
      (wordBytes (c.limb 1).lane ++ rest)
  have e1 : littleEndianLane (cellBytes c ++ rest) 1 = (c.limb 1).lane := by
    rw [leLane_succ]
    simpa [cellBytes, K.toBytes, List.append_assoc, List.drop_left' (length_wordBytes _)] using
      littleEndianLane_wordBytes_append (c.limb 1).lane rest
  rw [Prover.cellOfBytes, e0, e1]
  exact (eq_ofLimbs_of_limb2 hc).symm

/-- The cells of the bytes of cells with zero top limbs are the cells. -/
theorem cellsOfBytes_cellsBytes (cs : List E) (h : ∀ c ∈ cs, c.limb 2 = 0) :
    Prover.cellsOfBytes (cellsBytes cs) = cs := by
  apply List.ext_getElem
  · simp [Prover.cellsOfBytes_eq]
  · intro i h1 h2
    have hi : i < cs.length := h2
    simp only [Prover.cellsOfBytes_eq, List.getElem_map, List.getElem_range]
    rw [← cellsBytes_drop cs i, List.drop_eq_getElem_cons hi, cellsBytes_cons,
      cellOfBytes_cellBytes _ (h _ (List.getElem_mem hi))]

end CellBytes

/-- The claim's five cells (`signer[0..5]`) as numbers. -/
def Hint.claimCells (h : Hint) : List E :=
  [cellOf h.l0 h.l1, cellOf (h.rt + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
    cellOf (h.p 3 + 2 ^ 32 * h.p 4) (h.m 0), cellOf (h.m 1) (h.m 2), cellOf (h.m 3) (h.m 4)]

/-- The claim's cells hold sixteen bytes each. -/
theorem Hint.claimCells_limb2 (h : Hint) : ∀ c ∈ h.claimCells, c.limb 2 = 0 := by
  intro c hc
  simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The claim's cells hold the claim's bytes**: the root, `P`, the message. -/
theorem Hint.claimCells_bytes {h : Hint} (ho : h.Ok) :
    cellsBytes h.claimCells = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
  have p : ∀ i < 5, h.p i < 2 ^ 32 := ho.p
  have rt := ho.rt
  have b : ∀ i < 5, h.m i < 2 ^ 64 := ho.m
  have e1 : (h.rt + 2 ^ 32 * h.p 0) < 2 ^ 64 := by have := p 0 (by decide); omega
  have e2 : h.p 1 + 2 ^ 32 * h.p 2 < 2 ^ 64 := by have := p 1 (by decide); have := p 2 (by decide); omega
  have e3 : h.p 3 + 2 ^ 32 * h.p 4 < 2 ^ 64 := by have := p 3 (by decide); have := p 4 (by decide); omega
  simp only [Hint.claimCells, cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf ho.l0 ho.l1,
    cellBytes_cellOf e1 e2, cellBytes_cellOf e3 (b 0 (by decide)), cellBytes_cellOf (b 1 (by decide)) (b 2 (by decide)),
    cellBytes_cellOf (b 3 (by decide)) (b 4 (by decide)), Hint.rootBytes, Hint.pBytes, Hint.msgBytes]
  rw [leBytes_pack32 rt, leBytes_pack32 (p 1 (by decide)), leBytes_pack32 (p 3 (by decide))]
  simp only [List.append_assoc, List.append_nil]

/-! ## The hint of a claim's bytes -/

/-- A list's first `k n` bytes are its `n` chunks of `k` bytes. -/
theorem take_eq_flatMap_chunks (bs : List UInt8) (k n : ℕ) :
    bs.take (k * n) = (List.range n).flatMap fun i ↦ (bs.drop (k * i)).take k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      Nat.mul_succ k n, List.take_add]

/-- An entry of a list of `K` words, zero past its end, is in `K`. -/
theorem isInK_getD {l : List E} (h : ∀ x ∈ l, IsInK x) (i : ℕ) : IsInK (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hi : l[i]? with _ | x
  · exact (isInK_iff _).mpr ⟨0, ofK_zero.symm⟩
  · exact h x (List.mem_of_getElem? hi)

/-- The numbers of a claim's hint (`Prover.claimHint`): of the root, `P` and the message. -/
def Hint.ofBytes (root P msg : List UInt8) : Hint where
  p i := leNat ((P.drop (4 * i)).take 4)
  rt := leNat (root.drop 16)
  l0 := leNat (root.take 8)
  l1 := leNat ((root.drop 8).take 8)
  m i := leNat ((msg.drop (8 * i)).take 8)

section OfBytes

variable {root P msg : List UInt8}

theorem Hint.ofBytes_ok (hr : root.length = 20) : (Hint.ofBytes root P msg).Ok where
  p i _ := leNat_take_lt _ 4
  rt := by
    have := leNat_take_lt (root.drop 16) 4
    rwa [List.take_of_length_le (by simp [hr])] at this
  l0 := leNat_take_lt _ 8
  l1 := leNat_take_lt _ 8
  m i _ := leNat_take_lt _ 8

theorem Hint.ofBytes_pBytes (hP : P.length = 20) : (Hint.ofBytes root P msg).pBytes = P := by
  have h : ∀ i < 5, leBytes ((Hint.ofBytes root P msg).p i) 4 = (P.drop (4 * i)).take 4 := fun i hi ↦
    leBytes_chunk (by omega)
  have hc := take_eq_flatMap_chunks P 4 5
  rw [List.take_of_length_le (by omega)] at hc
  rw [Hint.pBytes, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  refine Eq.trans ?_ hc.symm
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.append_assoc]

theorem Hint.ofBytes_rootBytes (hr : root.length = 20) : (Hint.ofBytes root P msg).rootBytes = root := by
  have h0 : leBytes (leNat (root.take 8)) 8 = root.take 8 := leBytes_chunk (a := 0) (by omega)
  have h2 := leBytes_leNat (root.drop 16)
  rw [List.length_drop, hr] at h2
  rw [Hint.rootBytes, Hint.ofBytes, h0, leBytes_chunk (by omega), h2, ← List.take_add, List.take_append_drop]

theorem Hint.ofBytes_msgBytes (hm : msg.length = 40) : (Hint.ofBytes root P msg).msgBytes = msg := by
  have h : ∀ i < 5, leBytes ((Hint.ofBytes root P msg).m i) 8 = (msg.drop (8 * i)).take 8 := fun i hi ↦
    leBytes_chunk (by omega)
  have hc := take_eq_flatMap_chunks msg 8 5
  rw [List.take_of_length_le (by omega)] at hc
  rw [Hint.msgBytes, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)]
  refine Eq.trans ?_ hc.symm
  simp only [List.range_succ, List.range_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.cons_append, List.append_assoc]

/-- **The claim's cells** are the hint's. -/
theorem Hint.ofBytes_cells (hr : root.length = 20) (hP : P.length = 20) (hm : msg.length = 40) :
    Prover.cellsOfBytes (root ++ P ++ msg) = (Hint.ofBytes root P msg).claimCells := by
  have h := Hint.claimCells_bytes (Hint.ofBytes_ok (P := P) (msg := msg) hr)
  rw [Hint.ofBytes_rootBytes hr, Hint.ofBytes_pBytes hP, Hint.ofBytes_msgBytes hm] at h
  rw [← h, cellsOfBytes_cellsBytes _ (Hint.claimCells_limb2 _)]

/-- **The claim's hint**, word by word. -/
theorem claimHint_eq (hr : root.length ≤ 20) :
    Prover.claimHint root P msg = ([P.take 4, (P.drop 4).take 4, (P.drop 8).take 4, (P.drop 12).take 4,
      (P.drop 16).take 4, root.drop 16, root.take 8, (root.drop 8).take 8, msg.take 8, (msg.drop 8).take 8,
      (msg.drop 16).take 8, (msg.drop 24).take 8, (msg.drop 32).take 8]).map Prover.lowBytesWord := by
  simp [Prover.claimHint_low hr, HashSig.chunks, List.range_succ]

/-- **The hint's words are in `K`.** -/
theorem isInK_claimHint (hr : root.length ≤ 20) (i : ℕ) : IsInK ((Prover.claimHint root P msg).getD i 0) := by
  rw [claimHint_eq hr]
  refine isInK_getD (fun x hx ↦ ?_) i
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
  exact isInK_lowBytesWord c

end OfBytes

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

/-- **The hint's words are its numbers'.** -/
theorem Hint.ofBytes_words {root P msg : List UInt8} (hr : root.length ≤ 20) {r : E} {rn : ℕ} (hrn : r = word rn 0) :
    (Hint.ofBytes root P msg).Words (fun i ↦ (Prover.claimHint root P msg).getD i 0) r rn := by
  rw [claimHint_eq hr]
  exact ⟨fun i hi ↦ by interval_cases i <;> exact lowBytesWord_eq (by simp), lowBytesWord_eq (by simp; omega),
    lowBytesWord_eq (by simp), lowBytesWord_eq (by simp),
    fun i hi ↦ by interval_cases i <;> exact lowBytesWord_eq (by simp), hrn⟩

variable {h : Hint} {hv : ℕ → E} {r : E} {rn : ℕ}

theorem Hint.Words.pack_p (hw : h.Words hv r rn) (ho : h.Ok) {i j : ℕ} (hi : i < 5) (hj : j < 5) :
    hv i + word (2 ^ 32) 0 * hv j = word (h.p i + 2 ^ 32 * h.p j) 0 := by
  rw [hw.p i hi, hw.p j hj, pack32 (ho.p i hi) (ho.p j hj)]

theorem e_two : (2 : E) = 0 := CharTwo.two_eq_zero

/-- **The claim's cells** the check writes are the hint's. -/
theorem Hint.Words.gsig_eq (hw : h.Words hv r rn) (ho : h.Ok) : gsig hv r = h.claimCells := by
  have hq : gq hv = word (h.p 3 + 2 ^ 32 * h.p 4) 0 := hw.pack_p ho (i := 3) (j := 4) (by decide) (by decide)
  have h1 : gdg1 hv r + r + hv 5 = (hv 5 + word (2 ^ 32) 0 * hv 0) + y * (hv 1 + word (2 ^ 32) 0 * hv 2) := by
    unfold gdg1
    linear_combination r * e_two
  have h2 : hv 1 + word (2 ^ 32) 0 * hv 2 = word (h.p 1 + 2 ^ 32 * h.p 2) 0 :=
    hw.pack_p ho (i := 1) (j := 2) (by decide) (by decide)
  have h3 : hv 5 + word (2 ^ 32) 0 * hv 0 = word (h.rt + 2 ^ 32 * h.p 0) 0 := by
    rw [hw.rt, hw.p 0 (by decide), pack32 ho.rt (ho.p 0 (by decide))]
  simp only [gsig, Hint.claimCells, h1, h2, h3, hq, hw.l0, hw.l1,
    show hv 8 = word (h.m 0) 0 from hw.m 0 (by decide), show hv 9 = word (h.m 1) 0 from hw.m 1 (by decide),
    show hv 10 = word (h.m 2) 0 from hw.m 2 (by decide), show hv 11 = word (h.m 3) 0 from hw.m 3 (by decide),
    show hv 12 = word (h.m 4) 0 from hw.m 4 (by decide), pack_y]

/-- **The digest input's cells** `dg[1]`, `dg[2]`, `dg[3]`, `dg[5]`, `dg[6]`, `dg[7]` are the
numbers' cells, with `R`'s last four bytes `rn`, FRAME's first four `f` and the tail `T`. -/
theorem Hint.Words.gdg_eq (hw : h.Words hv r rn) (ho : h.Ok) (hrn : rn < 2 ^ 32) {f T : ℕ} :
    gdg1 hv r = cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2) ∧
    gdg2 hv = cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0 ∧
    gdg3 hv (word (2 ^ 32 * f) 0) = cellOf h.l1 (h.rt + 2 ^ 32 * f) ∧
    gdg5 hv = cellOf (h.m 0) (h.m 1) ∧ gdg6 hv = cellOf (h.m 2) (h.m 3) ∧
    gdg7 hv (word T 0) = cellOf (h.m 4) T := by
  have hq : gq hv = word (h.p 3 + 2 ^ 32 * h.p 4) 0 := hw.pack_p ho (i := 3) (j := 4) (by decide) (by decide)
  have h2 : hv 1 + word (2 ^ 32) 0 * hv 2 = word (h.p 1 + 2 ^ 32 * h.p 2) 0 :=
    hw.pack_p ho (i := 1) (j := 2) (by decide) (by decide)
  have h3 : r + word (2 ^ 32) 0 * hv 0 = word (rn + 2 ^ 32 * h.p 0) 0 := by
    rw [hw.r, hw.p 0 (by decide), pack32 hrn (ho.p 0 (by decide))]
  have h4 : hv 5 + word (2 ^ 32 * f) 0 = word (h.rt + 2 ^ 32 * f) 0 := by
    rw [hw.rt, word_add_word, Nat.xor_comm h.rt, two_pow_mul_xor ho.rt, Nat.xor_self, Nat.add_comm]
  have m : ∀ i, i < 5 → hv (8 + i) = word (h.m i) 0 := hw.m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gdg1, h3, h2, pack_y]
  · rw [gdg2, hq, hw.l0, pack_y]
  · rw [gdg3, h4, hw.l1, pack_y]
  · rw [gdg5, show hv 8 = word (h.m 0) 0 from m 0 (by decide), show hv 9 = word (h.m 1) 0 from m 1 (by decide),
      pack_y]
  · rw [gdg6, show hv 10 = word (h.m 2) 0 from m 2 (by decide), show hv 11 = word (h.m 3) 0 from m 3 (by decide),
      pack_y]
  · rw [gdg7, show hv 12 = word (h.m 4) 0 from m 4 (by decide), pack_y]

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
  have e1 : (rn + 2 ^ 32 * h.p 0) < 2 ^ 64 := by have := p 0 (by decide); omega
  have e2 : h.p 1 + 2 ^ 32 * h.p 2 < 2 ^ 64 := by have := p 1 (by decide); have := p 2 (by decide); omega
  have e3 : h.p 3 + 2 ^ 32 * h.p 4 < 2 ^ 64 := by have := p 3 (by decide); have := p 4 (by decide); omega
  have e4 : h.rt + 2 ^ 32 * f < 2 ^ 64 := by have := ho.rt; omega
  simp only [cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf e1 e2, cellBytes_cellOf e3 ho.l0,
    cellBytes_cellOf ho.l1 e4, cellBytes_cellOf (b 0 (by decide)) (b 1 (by decide)),
    cellBytes_cellOf (b 2 (by decide)) (b 3 (by decide)), cellBytes_cellOf (b 4 (by decide)) hT,
    Hint.rootBytes, Hint.pBytes, Hint.msgBytes]
  rw [leBytes_pack32 hrn, leBytes_pack32 (p 1 (by decide)), leBytes_pack32 (p 3 (by decide)),
    leBytes_pack32 ho.rt]
  simp only [List.append_assoc, List.append_nil]

/-! ## The words the hashes read -/

/-- `claim_cells`'s return, the hashes' word `0`, and `root[0]`. -/
def gc0 (hv : ℕ → E) : E := hv 0 + word (2 ^ 32) 0 * hv 1 + y * (hv 2 + word (2 ^ 32) 0 * hv 3)

def groot (hv : ℕ → E) : E := hv 6 + y * hv 7 + word 0 0 1 * hv 5

theorem Hint.Words.gc0_eq (hw : h.Words hv r rn) (ho : h.Ok) :
    gc0 hv = cellOf (h.p 0 + 2 ^ 32 * h.p 1) (h.p 2 + 2 ^ 32 * h.p 3) := by
  rw [gc0, hw.pack_p ho (i := 0) (j := 1) (by decide) (by decide),
    hw.pack_p ho (i := 2) (j := 3) (by decide) (by decide), pack_y]

/-- **The hashes' word `0`** holds sixteen bytes. -/
theorem Hint.Words.gc0_holds (hw : h.Words hv r rn) (ho : h.Ok) : WordHolds 16 (gc0 hv) := by
  rw [hw.gc0_eq ho, wordHolds_sixteen_iff]
  rfl

/-- **The hashes' word `0`** is `P`'s first sixteen bytes. -/
theorem Hint.Words.gc0_bytes (hw : h.Words hv r rn) (ho : h.Ok) :
    firstBytes 16 (gc0 hv) = h.pBytes.take 16 := by
  have p := ho.p
  have p0 := p 0 (by decide); have p1 := p 1 (by decide); have p2 := p 2 (by decide); have p3 := p 3 (by decide)
  rw [hw.gc0_eq ho, firstBytes_sixteen, cellBytes_cellOf (by omega) (by omega), leBytes_pack32 p0,
    leBytes_pack32 p2, Hint.pBytes, List.take_left' (by simp)]
  simp only [List.append_assoc]

/-- `word 0 0 1` is `y^2`. -/
theorem y2_word : word 0 0 1 = y * y := by
  rw [y_mul_y]
  simp only [word, K.ofBits_zero, K.ofBits_one]

/-- The root's word from the numbers of its three pieces. -/
theorem groot_eq_eOfNat192 {l0 l1 rt : ℕ} (h0 : l0 < 2 ^ 64) (h1 : l1 < 2 ^ 64) (e6 : hv 6 = word l0 0)
    (e7 : hv 7 = word l1 0) (e5 : hv 5 = word rt 0) :
    groot hv = eOfNat192 (l0 + 256 ^ 8 * (l1 + 256 ^ 8 * rt)) := by
  rw [groot, e6, e7, e5, pack_y, y2_word, show word rt 0 = ofK (K.ofBits rt) from rfl, add_y_mul_y_mul_ofK]
  simp only [cellOf, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, zero_add]
  exact ofLimbs_ofBits h0 h1 rt

/-- **The root's word** is the word of the root. -/
theorem Hint.Words.groot_eq (hw : h.Words hv r rn) (ho : h.Ok) : groot hv = valueWord h.rootBytes := by
  have l0 := ho.l0; have l1 := ho.l1; have rt := ho.rt
  rw [groot_eq_eOfNat192 l0 l1 hw.l0 hw.l1 hw.rt, eq_valueWord_iff (length_rootBytes h)]
  refine ⟨wordHolds_eOfNat192 (by norm_num) (by omega), ?_⟩
  rw [wordValue, firstBytes_eOfNat192 _ (by norm_num), show 20 = 8 + (8 + 4) from rfl,
    leBytes_add_mul _ _ _ _ (by omega), leBytes_add_mul _ _ _ _ (by omega), Hint.rootBytes, List.append_assoc]

/-- A word of `K` is the word of its number. -/
theorem eq_word_of_isInK {x : E} (h : IsInK x) : ∃ n < 2 ^ 64, x = word n 0 := by
  obtain ⟨a, rfl⟩ := (isInK_iff _).mp h
  exact ⟨kToNat a, kToNat_lt a, by
    rw [show word (kToNat a) 0 = ofK (K.ofBits (kToNat a)) from rfl, ofBits_kToNat]⟩

/-- **The root's last four bytes** are below `2^32` when the root's word, which a `KECCAK` writes, holds
twenty bytes. -/
theorem root_tail (h5 : IsInK (hv 5)) (h6 : IsInK (hv 6)) (h7 : IsInK (hv 7)) (hr : WordHolds 20 (groot hv)) :
    ∃ n < 2 ^ 32, hv 5 = word n 0 := by
  obtain ⟨rt, h, e5⟩ := eq_word_of_isInK h5
  obtain ⟨l0, h0, e6⟩ := eq_word_of_isInK h6
  obtain ⟨l1, h1, e7⟩ := eq_word_of_isInK h7
  rw [groot_eq_eOfNat192 h0 h1 e6 e7 e5, wordHolds_eOfNat192_iff (by norm_num) (by omega)] at hr
  exact ⟨rt, by omega, e5⟩

/-! ## The range row -/

open LeanVM.Core LeanVM.Guest.Ref LeanVM.Protocol.KeccakHash

variable {X : Type}

/-- The words that `range_row` reads for the words `xs`. -/
def rangeWords (xs : List E) : List E :=
  [word 0 0] ++ xs.map (word 0 0 1 * ·) ++ List.replicate (8 - xs.length) (word 0 0)

/-- What `range_row` writes: the value of one permutation, unused. -/
def rangeOut (xs : List E) : E :=
  valueWord (outputValue (absorbBlock zeroState ((3 : KeccakInputLayout).rate fun c ↦ (rangeWords xs).getD c 0)))

/-- **A `range_row`**: it holds exactly when each word times `y^2` holds twenty bytes, and it writes
`rangeOut`. -/
theorem rangeRow_iff {rd : Reader} {ρ : X → E} {vs : List (Tm X)} {spare : Tm X} (hl : vs.length ≤ 6) :
    (rangeRow vs spare).Sat rd ρ ↔ (∀ v ∈ vs, WordHolds 20 (word 0 0 1 * v.eval ρ)) ∧
      spare.eval ρ = rangeOut (vs.map (Tm.eval ρ)) := by
  set xs := vs.map (Tm.eval ρ) with hxs
  have hxl : xs.length = vs.length := by simp [hxs]
  have hr : (rangeWords xs).length = 9 := by simp [rangeWords, hxl]; omega
  have hins : ([kn 0] ++ vs.map (Tm.mul y2T) ++ List.replicate (8 - vs.length) (kn 0) ++ zeroRun).map (Tm.eval ρ) =
      rangeWords xs ++ [0, 0, 0, 0] := by
    simp only [rangeWords, zeroRun, List.map_append, List.map_map, List.map_replicate, hxs, List.length_map]
    rfl
  have hhold : ((3 : KeccakInputLayout).Holds fun c ↦ (rangeWords xs).getD c 0) ↔
      ∀ v ∈ vs, WordHolds 20 (word 0 0 1 * v.eval ρ) := by
    have hget : ∀ i < vs.length, (rangeWords xs).getD (1 + i) 0 = word 0 0 1 * xs.getD i 0 := fun i hi ↦ by
      rw [rangeWords, List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
        List.getD_append _ _ _ _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hxl ▸ hi : i < xs.length)]
    have hz : ∀ i, vs.length ≤ i → (rangeWords xs).getD (1 + i) 0 = 0 := fun i hi ↦ by
      rw [rangeWords, List.append_assoc, List.getD_append_right _ _ _ _ (by simp),
        List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
    have hsize : ∀ i < 6, (3 : KeccakInputLayout).size (1 + i) = 20 := by decide
    constructor
    · intro h v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have : WordHolds _ ((rangeWords xs).getD (1 + i) 0) := h ⟨1 + i, by omega⟩
      rw [hsize i (by omega), hget i hi] at this
      simpa [hxs, List.getD_eq_getElem?_getD, hi] using this
    · intro h c
      obtain ⟨c, hc⟩ := c
      rcases c with _ | i
      · exact (by decide +kernel : WordHolds ((3 : KeccakInputLayout).size 0) (word 0 0))
      · simp only [Nat.add_comm i 1]
        by_cases hi : i < vs.length
        · rw [hget i hi, hsize i (by omega)]
          simpa [hxs, List.getD_eq_getElem?_getD, hi] using h _ (List.getElem_mem hi)
        · rw [hz i (by omega)]
          exact wordHolds_zero _
  refine (and_iff_right (by rw [hins, List.length_append, hr]; rfl)).trans ((and_iff_right rfl).trans ?_)
  rw [hins]
  refine (freshRow_iff (f := ⟨3, 9⟩) hr).trans ?_
  rw [hhold]
  exact and_congr_right fun _ ↦ keccakWrites_9 rfl

/-- **A word of `K` is below `2^32`** exactly when `y^2` times it holds twenty bytes. -/
theorem holds_y2_mul_iff {n : ℕ} (hn : n < 2 ^ 64) : WordHolds 20 (word 0 0 1 * word n 0) ↔ n < 2 ^ 32 := by
  have e : word 0 0 1 * word n 0 = eOfNat192 (2 ^ 128 * n) := by
    rw [eOfNat192_two_pow_128_mul, show word n 0 = ofK (K.ofBits n) from rfl, word, ofLimbs_mul_ofK]
    simp only [K.ofBits_zero, K.ofBits_one, zero_mul, one_mul]
  rw [e, wordHolds_eOfNat192_iff (by norm_num) (by norm_num; omega)]
  norm_num
  omega

/-- **What a `range_row` establishes**: its words in `K` are numbers below `2^32`. -/
theorem rangeRow_sat {rd : Reader} {ρ : X → E} {vs : List (Tm X)} {spare : Tm X} (hl : vs.length ≤ 6)
    (h : (rangeRow vs spare).Sat rd ρ) (hk : ∀ v ∈ vs, IsInK (v.eval ρ)) :
    ∀ v ∈ vs, ∃ n < 2 ^ 32, v.eval ρ = word n 0 := fun v hv ↦ by
  have h := ((rangeRow_iff hl).mp h).1 v hv
  obtain ⟨n, hn, hw⟩ := eq_word_of_isInK (hk v hv)
  rw [hw, holds_y2_mul_iff hn] at h
  exact ⟨n, h, hw⟩

/-- **A `range_row` holds** of words of numbers below `2^32` when it writes `rangeOut`. -/
theorem rangeRow_complete {rd : Reader} {ρ : X → E} {vs : List (Tm X)} {spare : Tm X} (hl : vs.length ≤ 6)
    (hv : ∀ v ∈ vs, ∃ n < 2 ^ 32, v.eval ρ = word n 0) (ho : spare.eval ρ = rangeOut (vs.map (Tm.eval ρ))) :
    (rangeRow vs spare).Sat rd ρ :=
  (rangeRow_iff hl).mpr ⟨fun v hm ↦ by
    obtain ⟨n, hn, e⟩ := hv v hm
    rw [e]
    exact (holds_y2_mul_iff (by omega)).mpr hn, ho⟩

/-! ## Lists of hints -/

/-- A list's entries, read back from the front. -/
theorem map_getD_range {α : Type} (l : List α) (d : α) {n : ℕ} (hn : l.length = n) :
    (List.range n).map (fun i => l.getD i d) = l := by
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- A mask of `k` bits from bit `lo` keeps the number's bits `lo` to `lo + k - 1`. -/
theorem and_mask (n k lo : ℕ) : n &&& (2 ^ k - 1) * 2 ^ lo = n / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : lo ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    cases n.testBit i <;> simp
  · simp [h]

end
end LeanVM.Guest.B1.Sig
