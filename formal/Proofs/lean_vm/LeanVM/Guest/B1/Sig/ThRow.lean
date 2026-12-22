/-
  LeanVM.Guest.B1.Sig.ThRow

  An addressed hash `Th(P, A, x)` of either scheme as one `KECCAK` row with value slots: the row
  holds exactly when its output's value, placed into its cells, is one permutation of the padded
  block `P ‖ A ‖ x`.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.Value.KeccakChain
import LeanVM.Semantics.KeccakBytes
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# An addressed hash, one row

Every addressed hash of both schemes is one `KECCAK` in the even layout under `val` and a placed
write (`thFlags`), over seventeen words (`thWords`, `thIns`'s values): the cell `EP0`, a T cell,
the address cell, a zero cell, a zero cell, a tail of three cells, `CLOSE`, a zero capacity and the
two value slots. Its input's first `42` bytes are `thPre`, the prefix `P ‖ A`; then the values of
its two slots, `40` bytes; then the tail's bytes from byte `82` (`thBlock`). So the row holds
exactly when its reads are canonical and its output cells hold, at their byte `2c`, the value one
permutation of that block gives (`th_iff`).

The rows the schemes take:

* `th_one`: one value, the second slot the padding run `PAD1`, a zero tail: `kstep pre v`, a chain
  step, a FORS leaf;
* `th_two`: two values and the tail cell `PAD_NODE`: a Merkle node;
* `th_enc`: a value, then a counter's four bytes and the padding in the second slot: the WOTS+C
  encoding.

Each has its converse for completeness (`th_one_holds`, `th_two_holds`, `th_enc_holds`). `kstep pre x`
is the value one permutation of the padded block `pre ‖ x` gives: the first 20 bytes of
Keccak-256 of `pre ‖ x` (`kstep_eq_kHash`), the schemes' `Th` (`kstep_th`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-! ## The hash of a short block -/

/-- **One step over a prefix**: the value one permutation of the padded block `pre ‖ x` gives. -/
def kstep (pre x : List UInt8) : List UInt8 :=
  outputValue (keccakF1600 (xorRate zeroState (padBlock (pre ++ x))))

/-- `n` steps from step `j` over the prefixes `pre j`, `pre (j + 1)`, …: a chain's walk. -/
def kWalk (pre : ℕ → List UInt8) : ℕ → ℕ → List UInt8 → List UInt8
  | _, 0, x => x
  | j, n + 1, x => kWalk pre (j + 1) n (kstep (pre j) x)

theorem kWalk_succ (pre : ℕ → List UInt8) : ∀ (j n : ℕ) (x : List UInt8),
    kWalk pre j (n + 1) x = kstep (pre (j + n)) (kWalk pre j n x)
  | _, 0, _ => rfl
  | j, n + 1, x => by
    rw [kWalk, kWalk_succ pre (j + 1) n, kWalk, show j + 1 + n = j + (n + 1) by omega]

/-- The first 20 bytes of Keccak-256 of `bs`: the schemes' truncated hash. -/
def kHash (bs : List UInt8) : List UInt8 := (digestBytes (keccak256 bs)).take 20

theorem length_outputValue (S : KeccakState) : (outputValue S).length = 20 := by
  simp [outputValue, keccakValueBytes, wordBytes]

theorem length_kstep (pre x : List UInt8) : (kstep pre x).length = 20 := length_outputValue _

theorem length_kHash (bs : List UInt8) : (kHash bs).length = 20 := by
  simp [kHash, digestBytes, wordBytes]

/-- **A step is the truncated hash** of a message shorter than a block. -/
theorem kstep_eq_kHash {pre x : List UInt8} (h : (pre ++ x).length < 136) :
    kstep pre x = kHash (pre ++ x) := by
  rw [kstep, kHash, keccak256_one _ h, outputValue_eq_take]

/-- **leanXMSS's `Th` is a step** over the prefix `P ‖ A`. -/
theorem kstep_th {pre : List UInt8} (P : HashSig.PublicParameter) (A : List UInt8)
    (x : List UInt8) (hpre : pre = HashSig.littleEndianBytes 20 P ++ A)
    (h : (pre ++ x).length < 136) :
    kstep pre x = HashSig.littleEndianBytes 20 (Id.run (LeanXmss.Fields.th (m := Id) keccakF1600 P A x)) := by
  rw [le20_th _ _ _ (by rw [HashSig.hasherInput, ← hpre]; exact h)]
  rw [HashSig.hasherInput, ← hpre]
  rfl

/-! ## Bytes of words -/

/-- A word's eight bytes, one by one. -/
theorem wordBytes_eight (w : UInt64) : wordBytes w =
    [byteOf w 0, byteOf w 1, byteOf w 2, byteOf w 3, byteOf w 4, byteOf w 5, byteOf w 6,
      byteOf w 7] := rfl

theorem byteOf_shl16 (b : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (b <<< 16) k = if 2 ≤ k then byteOf b (k - 2) else 0 :=
  byteOf_shiftLeft' b 16 (by native_decide) (by native_decide) hk

theorem byteOf_shl48 (b : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (b <<< 48) k = if 6 ≤ k then byteOf b (k - 6) else 0 :=
  byteOf_shiftLeft' b 48 (by native_decide) (by native_decide) hk

theorem byteOf_shr16 (b : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (b >>> 16) k = if k + 2 < 8 then byteOf b (k + 2) else 0 :=
  byteOf_shiftRight' b 16 (by native_decide) (by native_decide) hk

theorem byteOf_shr48 (b : UInt64) {k : ℕ} (hk : k < 8) :
    byteOf (b >>> 48) k = if k + 6 < 8 then byteOf b (k + 6) else 0 :=
  byteOf_shiftRight' b 48 (by native_decide) (by native_decide) hk

/-- A word whose bits from `16` on are zero has zero bytes from `2` on. -/
theorem byteOf_of_shr16 {a : UInt64} (h : a >>> 16 = 0) {k : ℕ} (h2 : 2 ≤ k) (h8 : k < 8) :
    byteOf a k = 0 := by
  have e := byteOf_shiftRight' a 16 (k := k - 2) (by native_decide) (by native_decide) (by omega)
  rw [h, byteOf_zero, show (16 : UInt64).toNat / 8 = 2 from rfl, ite_eq_left (by omega),
    show k - 2 + 2 = k by omega] at e
  exact e.symm

/-- A word whose bits from `32` on are zero has zero bytes from `4` on. -/
theorem byteOf_of_shr32 {a : UInt64} (h : a >>> 32 = 0) {k : ℕ} (h2 : 4 ≤ k) (h8 : k < 8) :
    byteOf a k = 0 := by
  have e := byteOf_shiftRight' a 32 (k := k - 4) (by native_decide) (by native_decide) (by omega)
  rw [h, byteOf_zero, show (32 : UInt64).toNat / 8 = 4 from rfl, ite_eq_left (by omega),
    show k - 4 + 4 = k by omega] at e
  exact e.symm

/-- A word whose low `16` bits are zero has zero bytes below `2`. -/
theorem byteOf_of_low16 {c : UInt64} (h : c &&& 0xFFFF = 0) {k : ℕ} (hk : k < 2) :
    byteOf c k = 0 := by
  have e := congrArg (byteOf · k) h
  simp only [byteOf_and, byteOf_zero] at e
  rw [byteOf_ofNat _ (by omega)] at e
  interval_cases k <;> simpa using e

/-- **The value lanes' bytes**: lanes `5` to `10` of a `val` row (`valCells`) hold the address
cell's bytes `0` and `1`, the first slot's twenty bytes, the second slot's twenty, and the cell
`5`'s bytes from `2` on: `a` the address cell's high limb, `p, q, r` the first slot's words, `u, v,
w` the second's, `n` cell `5`'s low limb. -/
theorem wordBytes_valLanes {a p q r u v w n : UInt64} (ha : a >>> 16 = 0) (hr : r >>> 32 = 0)
    (hw : w >>> 32 = 0) (hn : n &&& 0xFFFF = 0) :
    wordBytes (a ||| p <<< 16) ++ wordBytes (p >>> 48 ||| q <<< 16) ++
        wordBytes (q >>> 48 ||| r <<< 16 ||| u <<< 48) ++ wordBytes (u >>> 16 ||| v <<< 48) ++
        wordBytes (v >>> 16 ||| w <<< 48) ++ wordBytes (n ||| w >>> 16) =
      (wordBytes a).take 2 ++ (wordBytes p ++ wordBytes q ++ (wordBytes r).take 4) ++
        (wordBytes u ++ wordBytes v ++ (wordBytes w).take 4) ++ (wordBytes n).drop 2 := by
  simp only [wordBytes_eight, List.take, List.drop, List.cons_append, List.nil_append,
    byteOf_or, byteOf_shl16 _ (show (0 : ℕ) < 8 by native_decide), byteOf_shl16 _ (show (1 : ℕ) < 8 by native_decide),
    byteOf_shl16 _ (show (2 : ℕ) < 8 by native_decide), byteOf_shl16 _ (show (3 : ℕ) < 8 by native_decide),
    byteOf_shl16 _ (show (4 : ℕ) < 8 by native_decide), byteOf_shl16 _ (show (5 : ℕ) < 8 by native_decide),
    byteOf_shl16 _ (show (6 : ℕ) < 8 by native_decide), byteOf_shl16 _ (show (7 : ℕ) < 8 by native_decide),
    byteOf_shl48 _ (show (0 : ℕ) < 8 by native_decide), byteOf_shl48 _ (show (1 : ℕ) < 8 by native_decide),
    byteOf_shl48 _ (show (2 : ℕ) < 8 by native_decide), byteOf_shl48 _ (show (3 : ℕ) < 8 by native_decide),
    byteOf_shl48 _ (show (4 : ℕ) < 8 by native_decide), byteOf_shl48 _ (show (5 : ℕ) < 8 by native_decide),
    byteOf_shl48 _ (show (6 : ℕ) < 8 by native_decide), byteOf_shl48 _ (show (7 : ℕ) < 8 by native_decide),
    byteOf_shr16 _ (show (0 : ℕ) < 8 by native_decide), byteOf_shr16 _ (show (1 : ℕ) < 8 by native_decide),
    byteOf_shr16 _ (show (2 : ℕ) < 8 by native_decide), byteOf_shr16 _ (show (3 : ℕ) < 8 by native_decide),
    byteOf_shr16 _ (show (4 : ℕ) < 8 by native_decide), byteOf_shr16 _ (show (5 : ℕ) < 8 by native_decide),
    byteOf_shr16 _ (show (6 : ℕ) < 8 by native_decide), byteOf_shr16 _ (show (7 : ℕ) < 8 by native_decide),
    byteOf_shr48 _ (show (0 : ℕ) < 8 by native_decide), byteOf_shr48 _ (show (1 : ℕ) < 8 by native_decide),
    byteOf_shr48 _ (show (2 : ℕ) < 8 by native_decide), byteOf_shr48 _ (show (3 : ℕ) < 8 by native_decide),
    byteOf_shr48 _ (show (4 : ℕ) < 8 by native_decide), byteOf_shr48 _ (show (5 : ℕ) < 8 by native_decide),
    byteOf_shr48 _ (show (6 : ℕ) < 8 by native_decide), byteOf_shr48 _ (show (7 : ℕ) < 8 by native_decide),
    byteOf_of_shr16 ha (show 2 ≤ 2 by native_decide) (show 2 < 8 by native_decide),
    byteOf_of_shr16 ha (show 2 ≤ 3 by native_decide) (show 3 < 8 by native_decide),
    byteOf_of_shr16 ha (show 2 ≤ 4 by native_decide) (show 4 < 8 by native_decide),
    byteOf_of_shr16 ha (show 2 ≤ 5 by native_decide) (show 5 < 8 by native_decide),
    byteOf_of_shr16 ha (show 2 ≤ 6 by native_decide) (show 6 < 8 by native_decide),
    byteOf_of_shr16 ha (show 2 ≤ 7 by native_decide) (show 7 < 8 by native_decide),
    byteOf_of_shr32 hr (show 4 ≤ 4 by native_decide) (show 4 < 8 by native_decide),
    byteOf_of_shr32 hr (show 4 ≤ 5 by native_decide) (show 5 < 8 by native_decide),
    byteOf_of_shr32 hr (show 4 ≤ 6 by native_decide) (show 6 < 8 by native_decide),
    byteOf_of_shr32 hr (show 4 ≤ 7 by native_decide) (show 7 < 8 by native_decide),
    byteOf_of_shr32 hw (show 4 ≤ 4 by native_decide) (show 4 < 8 by native_decide),
    byteOf_of_shr32 hw (show 4 ≤ 5 by native_decide) (show 5 < 8 by native_decide),
    byteOf_of_shr32 hw (show 4 ≤ 6 by native_decide) (show 6 < 8 by native_decide),
    byteOf_of_shr32 hw (show 4 ≤ 7 by native_decide) (show 7 < 8 by native_decide),
    byteOf_of_low16 hn (show 0 < 2 by native_decide), byteOf_of_low16 hn (show 1 < 2 by native_decide)]
  simp

/-- `wordBytes_valLanes` before the bytes `rest`. -/
theorem wordBytes_valLanes_append {a p q r u v w n : UInt64} (ha : a >>> 16 = 0) (hr : r >>> 32 = 0)
    (hw : w >>> 32 = 0) (hn : n &&& 0xFFFF = 0) (rest : List UInt8) :
    wordBytes (a ||| p <<< 16) ++ (wordBytes (p >>> 48 ||| q <<< 16) ++
        (wordBytes (q >>> 48 ||| r <<< 16 ||| u <<< 48) ++ (wordBytes (u >>> 16 ||| v <<< 48) ++
        (wordBytes (v >>> 16 ||| w <<< 48) ++ (wordBytes (n ||| w >>> 16) ++ rest))))) =
      (wordBytes a).take 2 ++ (wordBytes p ++ (wordBytes q ++ ((wordBytes r).take 4 ++
        (wordBytes u ++ (wordBytes v ++ ((wordBytes w).take 4 ++ ((wordBytes n).drop 2 ++ rest))))))) := by
  simpa only [List.append_assoc] using
    congrArg (· ++ rest) (wordBytes_valLanes ha hr hw hn)

/-- A `KECCAK` that holds reads cells with zero top limbs. -/
theorem keccakHolds_tops {f : KeccakFlags} {ins outs : List E} (h : KeccakHolds f ins outs) :
    TopsZero (cellsOf ins) := by
  obtain ⟨s, hs, -⟩ := h
  cases hv : f.val
  · exact ((keccakInput_noVal hv _ _).mp hs).1
  · exact ((keccakInput_val hv _ _).mp hs).1

/-! ## Value slots -/

/-- The bytes a placed write holds: the cells' bytes from byte `2 c`. -/
theorem placedBytes_cellBytes (c : Fin 8) (cs : List E) :
    placedBytes c cs = ((cellsBytes cs).drop (2 * c.val)).take keccakValueBytes := rfl

/-- A slot's value: its first cell's sixteen bytes, then its second cell's first four. -/
theorem slotValue_eq (a b : E) :
    slotValue a b = K.toBytes (a.limb 0) ++ K.toBytes (a.limb 1) ++ (K.toBytes (b.limb 0)).take 4 := by
  simp [slotValue, placedBytes, keccakValueBytes, K.toBytes, List.take_append, List.take_of_length_le]

/-! ## The row -/

/-- The seventeen words of a `val` row in the even layout over a prefix and two slots: `EP0` `c0`,
the T cell `t`, the address cell `a`, two zero cells, the cells `n1, n2, n3, n4`, the zero
capacity, the slots `(s0, s1)` and `(u0, u1)`. -/
def valWords (c0 t a n1 n2 n3 n4 s0 s1 u0 u1 : E) : List E :=
  [c0, t, a, word 0 0, word 0 0, n1, n2, n3, n4, word 0 0, word 0 0, word 0 0, word 0 0,
    s0, s1, u0, u1]

/-- The seventeen words of an addressed hash's row (`thIns`'s values): the cell 8 is `CLOSE`. -/
def thWords (c0 t a n1 n2 n3 s0 s1 u0 u1 : E) : List E :=
  valWords c0 t a n1 n2 n3 (word (2 ^ 63) 0) s0 s1 u0 u1

/-- A row's cells have zero top limbs when its words do. -/
theorem valWords_tops {c0 t a n1 n2 n3 n4 s0 s1 u0 u1 : E} (h0 : c0.limb 2 = 0) (h1 : t.limb 2 = 0)
    (h2 : a.limb 2 = 0) (h5 : n1.limb 2 = 0) (h6 : n2.limb 2 = 0) (h7 : n3.limb 2 = 0)
    (h8 : n4.limb 2 = 0) (h13 : s0.limb 2 = 0) (h14 : s1.limb 2 = 0) (h15 : u0.limb 2 = 0)
    (h16 : u1.limb 2 = 0) :
    TopsZero (cellsOf (valWords c0 t a n1 n2 n3 n4 s0 s1 u0 u1)) := fun k ↦ by
  fin_cases k <;> first | assumption | rfl

theorem thWords_tops {c0 t a n1 n2 n3 s0 s1 u0 u1 : E} (h0 : c0.limb 2 = 0) (h1 : t.limb 2 = 0)
    (h2 : a.limb 2 = 0) (h5 : n1.limb 2 = 0) (h6 : n2.limb 2 = 0) (h7 : n3.limb 2 = 0)
    (h13 : s0.limb 2 = 0) (h14 : s1.limb 2 = 0) (h15 : u0.limb 2 = 0) (h16 : u1.limb 2 = 0) :
    TopsZero (cellsOf (thWords c0 t a n1 n2 n3 s0 s1 u0 u1)) :=
  valWords_tops h0 h1 h2 h5 h6 h7 rfl h13 h14 h15 h16

variable {X : Type}

/-- **The prefix of an addressed hash**: `EP0`'s sixteen bytes, the T cell's, the address cell's
low limb and its high limb's first two bytes, `P ‖ A`. -/
def thPre (c0 t a : E) : List UInt8 :=
  cellBytes c0 ++ cellBytes t ++ K.toBytes (a.limb 0) ++ (K.toBytes (a.limb 1)).take 2

@[simp] theorem length_thPre (c0 t a : E) : (thPre c0 t a).length = 42 := by
  simp [thPre, K.toBytes]

/-- **An addressed hash's input block**: the prefix, the two slots' values, the tail cell `n1`'s
bytes from `2` on (the input's bytes `82` to `87`), then the cells `rest` (the tail's other two and
`CLOSE`). -/
def thBlock (c0 t a n1 s0 s1 u0 u1 : E) (rest : List E) : List UInt8 :=
  thPre c0 t a ++ slotValue s0 s1 ++ slotValue u0 u1 ++ (K.toBytes (n1.limb 0)).drop 2 ++
    K.toBytes (n1.limb 1) ++ cellsBytes rest

theorem thFlags_val (c : Fin 8) : (thFlags c).val = true := by
  fin_cases c <;> rfl

theorem thFlags_place (c : Fin 8) : (thFlags c).place = some c := by
  fin_cases c <;> rfl

theorem word_zero : word 0 0 = (0 : E) := rfl

theorem slotTail_zero : SlotTail (word 0 0) := ⟨by native_decide, rfl⟩

/-- **The nine message cells a `val` row's input holds**: the cells with the slots' values merged
in (`valCells`'s first nine), in the even layout. -/
def valBlock (c0 t a n1 n2 n3 n4 s0 s1 u0 u1 : E) : List E :=
  [c0, t, E.ofLimbs (a.limb 0) (K.ofLane ((a.limb 1).lane ||| (s0.limb 0).lane <<< 16)) 0,
    E.ofLimbs (K.ofLane ((s0.limb 0).lane >>> 48 ||| (s0.limb 1).lane <<< 16))
      (K.ofLane ((s0.limb 1).lane >>> 48 ||| (s1.limb 0).lane <<< 16 ||| (u0.limb 0).lane <<< 48)) 0,
    E.ofLimbs (K.ofLane ((u0.limb 0).lane >>> 16 ||| (u0.limb 1).lane <<< 48))
      (K.ofLane ((u0.limb 1).lane >>> 16 ||| (u1.limb 0).lane <<< 48)) 0,
    E.ofLimbs (K.ofLane ((n1.limb 0).lane ||| (u1.limb 0).lane >>> 16)) (n1.limb 1) 0,
    n2, n3, n4]

/-- **A `val` row's block bytes**: the merged cells' bytes are `thBlock`. -/
theorem blockBytes_valBlock {c0 t a n1 n2 n3 n4 s0 s1 u0 u1 : E} (ha : (a.limb 1).lane >>> 16 = 0)
    (h5 : (n1.limb 0).lane &&& 0xFFFF = 0) (hs : SlotTail s1) (hu : SlotTail u1) :
    blockBytes false (valBlock c0 t a n1 n2 n3 n4 s0 s1 u0 u1) =
      thBlock c0 t a n1 s0 s1 u0 u1 [n2, n3, n4] := by
  have e := wordBytes_valLanes_append (a := (a.limb 1).lane) (p := (s0.limb 0).lane)
    (q := (s0.limb 1).lane) (r := (s1.limb 0).lane) (u := (u0.limb 0).lane) (v := (u0.limb 1).lane)
    (w := (u1.limb 0).lane) (n := (n1.limb 0).lane) ha hs.1 hu.1 h5
    (wordBytes (n1.limb 1).lane ++ (wordBytes (n2.limb 0).lane ++ (wordBytes (n2.limb 1).lane ++
      (wordBytes (n3.limb 0).lane ++ (wordBytes (n3.limb 1).lane ++
        (wordBytes (n4.limb 0).lane ++ (wordBytes (n4.limb 1).lane ++ [])))))))
  simp only [blockBytes, Bool.false_eq_true, ↓reduceIte, valBlock, cellsBytes_cons, cellBytes,
    LeanVM.Guest.Value.ofLimbs_limb0, LeanVM.Guest.Value.ofLimbs_limb1, thBlock, thPre,
    slotValue_eq, K.toBytes, lane_ofLane, List.append_assoc, cellsBytes_nil] at e ⊢
  rw [e]

/-- **A `val` row in the even layout**: it holds exactly when its cells' top limbs are zero, the
address cell's high limb is below `2^16`, the cell `n1`'s low `16` bits are zero, both slots are
canonical, and its output is one permutation of `thBlock`. -/
theorem valRow_iff {f : KeccakFlags} (hv : f.val = true) {c0 t a n1 n2 n3 n4 s0 s1 u0 u1 : E}
    {outs : List E} :
    KeccakHolds f (valWords c0 t a n1 n2 n3 n4 s0 s1 u0 u1) outs ↔
      TopsZero (cellsOf (valWords c0 t a n1 n2 n3 n4 s0 s1 u0 u1)) ∧
        ((a.limb 1).lane >>> 16 = 0 ∧ (n1.limb 0).lane &&& 0xFFFF = 0 ∧ SlotTail s1 ∧
          SlotTail u1) ∧
        KeccakWrites f (keccakF1600 (xorRate zeroState
          (thBlock c0 t a n1 s0 s1 u0 u1 [n2, n3, n4]))) outs := by
  rw [keccakHolds_val hv]
  refine and_congr_right fun _ ↦ ?_
  set ws := valWords c0 t a n1 n2 n3 n4 s0 s1 u0 u1
  have hR : ValReads (cellsOf ws) ↔
      (a.limb 1).lane >>> 16 = 0 ∧ (n1.limb 0).lane &&& 0xFFFF = 0 ∧ SlotTail s1 ∧ SlotTail u1 := by
    show (a.limb 1).lane >>> 16 = 0 ∧ word 0 0 = 0 ∧ word 0 0 = 0 ∧ (n1.limb 0).lane &&& 0xFFFF = 0 ∧
      SlotTail s1 ∧ SlotTail u1 ↔ _
    simp only [word_zero, true_and]
  rw [hR]
  refine and_congr_right fun ⟨ha, h5, hs, hu⟩ ↦ ?_
  have hI : ∀ k : Fin 13, valCells (cellsOf ws) k =
      cellsOfState zeroState false k +
        if k.val < 9 then (valBlock c0 t a n1 n2 n3 n4 s0 s1 u0 u1).getD k 0 else 0 := by
    intro k
    rw [cellsOfState_zero, zero_add]
    fin_cases k <;> rfl
  rw [stateOfCells_xor hI, blockBytes_valBlock ha h5 hs hu]

/-- **An addressed hash's row**: `valRow_iff` under a placed write at byte `2c`: its output cells
hold, at byte `2c`, the value one permutation of `thBlock` gives. -/
theorem th_iff {c : Fin 8} {c0 t a n1 n2 n3 s0 s1 u0 u1 : E} {outs : List E} :
    KeccakHolds (thFlags c) (thWords c0 t a n1 n2 n3 s0 s1 u0 u1) outs ↔
      TopsZero (cellsOf (thWords c0 t a n1 n2 n3 s0 s1 u0 u1)) ∧
        ((a.limb 1).lane >>> 16 = 0 ∧ (n1.limb 0).lane &&& 0xFFFF = 0 ∧ SlotTail s1 ∧
          SlotTail u1) ∧ (∀ x ∈ outs, x.limb 2 = 0) ∧
        placedBytes c outs = outputValue (keccakF1600 (xorRate zeroState
          (thBlock c0 t a n1 s0 s1 u0 u1 [n2, n3, word (2 ^ 63) 0]))) := by
  rw [thWords, valRow_iff (thFlags_val c), keccakWrites_placed (thFlags_place c)]

theorem thFlags_written (c : Fin 8) : (thFlags c).written = placedCells c := by
  simp [KeccakFlagBits.written, thFlags_place c]

/-! ## The padding -/

/-- A padded block of a message shorter than `135` bytes: the message, `0x01`, zeros, `0x80`. -/
theorem padBlock_short {L : List UInt8} (h : L.length < 135) :
    padBlock L = L ++ 1 :: List.replicate (134 - L.length) 0 ++ [0x80] := by
  have hlen : (padBlock L).length = 136 := length_padBlock _ (by simp only [rate]; omega)
  refine ext_getD (by rw [hlen]; simp; omega) fun j hj ↦ ?_
  rw [hlen] at hj
  rw [getD_padBlock _ (by simp only [rate]; omega) (by simp only [rate]; omega), List.append_assoc]
  simp only [rate, show 136 - 1 = 135 from rfl]
  by_cases h1 : j < L.length
  · rw [getD_append_left' h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  rw [getD_append_right' (by omega), getD_of_length_le (by omega)]
  by_cases h2 : j = L.length
  · subst h2
    rw [ite_eq_left rfl, ite_eq_right (by omega), Nat.sub_self]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, j - L.length = i + 1 := ⟨j - L.length - 1, by omega⟩
  rw [hi, List.cons_append, List.getD_cons_succ, ite_eq_right h2]
  by_cases h3 : j = 135
  · rw [getD_append_right' (by simp; omega), ite_eq_left h3, List.length_replicate,
      show i - (134 - L.length) = 0 by omega]
    rfl
  rw [getD_append_left' (by simp; omega), ite_eq_right h3, List.getD_eq_getElem?_getD,
    List.getElem?_replicate, ite_eq_left (by omega)]
  rfl

/-- **A block that pads its message**: when the bytes past the message `L` are `0x01`, zeros and
`0x80` to byte `135`, the block XORed into the zero state is the padded message's. -/
theorem xorRate_pad {L R : List UInt8} (hL : L.length < 135)
    (hR : R.take (136 - L.length) = 1 :: List.replicate (134 - L.length) 0 ++ [0x80]) :
    xorRate zeroState (L ++ R) = xorRate zeroState (padBlock L) := by
  rw [← xorRate_take _ (L ++ R), padBlock_short hL]
  congr 1
  rw [List.take_append, List.take_of_length_le (by simp only [rate]; omega)]
  simp only [rate, hR, List.append_assoc, List.cons_append]

/-! ## The schemes' rows -/

section Rows

variable {c : Fin 8} {c0 t a x0 x1 y0 y1 : E} {outs : List E}

/-- The one-value row's block: the prefix and the value, then the padding. -/
theorem thBlock_one :
    xorRate zeroState (thBlock c0 t a (word 0 0) x0 x1 (word 1 0) (word 0 0)
      [word 0 0, word 0 0, word (2 ^ 63) 0]) =
      xorRate zeroState (padBlock (thPre c0 t a ++ slotValue x0 x1)) := by
  rw [show thBlock c0 t a (word 0 0) x0 x1 (word 1 0) (word 0 0)
      [word 0 0, word 0 0, word (2 ^ 63) 0] = (thPre c0 t a ++ slotValue x0 x1) ++
        (slotValue (word 1 0) (word 0 0) ++ (K.toBytes ((word 0 0).limb 0)).drop 2 ++
          K.toBytes ((word 0 0).limb 1) ++ cellsBytes [word 0 0, word 0 0, word (2 ^ 63) 0]) by
      simp only [thBlock, List.append_assoc]]
  refine xorRate_pad (by simp only [List.length_append, length_thPre, length_slotValue]; native_decide) ?_
  simp only [List.length_append, length_thPre, length_slotValue]
  native_decide

/-- The two-value row's block, the tail cell `PAD_NODE`. -/
theorem thBlock_two :
    xorRate zeroState (thBlock c0 t a (word (2 ^ 16) 0) x0 x1 y0 y1
      [word 0 0, word 0 0, word (2 ^ 63) 0]) =
      xorRate zeroState (padBlock (thPre c0 t a ++ (slotValue x0 x1 ++ slotValue y0 y1))) := by
  rw [show thBlock c0 t a (word (2 ^ 16) 0) x0 x1 y0 y1
      [word 0 0, word 0 0, word (2 ^ 63) 0] =
        (thPre c0 t a ++ (slotValue x0 x1 ++ slotValue y0 y1)) ++
        ((K.toBytes ((word (2 ^ 16) 0).limb 0)).drop 2 ++ K.toBytes ((word (2 ^ 16) 0).limb 1) ++
          cellsBytes [word 0 0, word 0 0, word (2 ^ 63) 0]) by
      simp only [thBlock, List.append_assoc]]
  refine xorRate_pad (by simp only [List.length_append, length_thPre, length_slotValue]; native_decide) ?_
  simp only [List.length_append, length_thPre, length_slotValue]
  native_decide

/-- The encoding row's block: the value, then the counter slot's first four bytes `cb`. -/
theorem thBlock_enc {cb : List UInt8} (hcb : cb.length = 4)
    (hy : slotValue y0 y1 = cb ++ 1 :: List.replicate 15 0) :
    xorRate zeroState (thBlock c0 t a (word 0 0) x0 x1 y0 y1
      [word 0 0, word 0 0, word (2 ^ 63) 0]) =
      xorRate zeroState (padBlock (thPre c0 t a ++ (slotValue x0 x1 ++ cb))) := by
  rw [show thBlock c0 t a (word 0 0) x0 x1 y0 y1
      [word 0 0, word 0 0, word (2 ^ 63) 0] =
        (thPre c0 t a ++ (slotValue x0 x1 ++ cb)) ++
        (1 :: List.replicate 15 0 ++ (K.toBytes ((word 0 0).limb 0)).drop 2 ++
          K.toBytes ((word 0 0).limb 1) ++ cellsBytes [word 0 0, word 0 0, word (2 ^ 63) 0]) by
      simp only [thBlock, hy, List.append_assoc]]
  refine xorRate_pad (by simp only [List.length_append, length_thPre, length_slotValue, hcb]; native_decide) ?_
  simp only [List.length_append, length_thPre, length_slotValue, hcb]
  native_decide

/-- **A one-value row** (a chain step, a FORS leaf): its output value, placed at byte `2c`, is
the step over the prefix of the slot's value. -/
theorem th_one (h : KeccakHolds (thFlags c)
      (thWords c0 t a (word 0 0) (word 0 0) (word 0 0) x0 x1 (word 1 0) (word 0 0)) outs) :
    placedBytes c outs = kstep (thPre c0 t a) (slotValue x0 x1) := by
  rw [(th_iff.mp h).2.2.2, thBlock_one]
  rfl

/-- **A two-value row** (a Merkle node): the step over the prefix of the two slots' values. -/
theorem th_two (h : KeccakHolds (thFlags c)
      (thWords c0 t a (word (2 ^ 16) 0) (word 0 0) (word 0 0) x0 x1 y0 y1) outs) :
    placedBytes c outs = kstep (thPre c0 t a) (slotValue x0 x1 ++ slotValue y0 y1) := by
  rw [(th_iff.mp h).2.2.2, thBlock_two]
  rfl

/-- **The encoding row**: the step over the prefix of the slot's value and the counter's four bytes
`cb`, which with the padding's `0x01` the counter slot holds. -/
theorem th_enc {cb : List UInt8} (hcb : cb.length = 4)
    (hy : slotValue y0 y1 = cb ++ 1 :: List.replicate 15 0)
    (h : KeccakHolds (thFlags c)
      (thWords c0 t a (word 0 0) (word 0 0) (word 0 0) x0 x1 y0 y1) outs) :
    placedBytes c outs = kstep (thPre c0 t a) (slotValue x0 x1 ++ cb) := by
  rw [(th_iff.mp h).2.2.2, thBlock_enc hcb hy]
  rfl

/-- **A one-value row holds** when the address cell is below `2^16` in its high limb, the slot is
canonical and the output cells hold the step's value at byte `2c`. -/
theorem th_one_holds (ha : (a.limb 1).lane >>> 16 = 0) (hx : SlotTail x1)
    (ht : TopsZero (cellsOf (thWords c0 t a (word 0 0) (word 0 0) (word 0 0) x0 x1 (word 1 0)
      (word 0 0)))) (ho : ∀ x ∈ outs, x.limb 2 = 0)
    (hp : placedBytes c outs = kstep (thPre c0 t a) (slotValue x0 x1)) :
    KeccakHolds (thFlags c)
      (thWords c0 t a (word 0 0) (word 0 0) (word 0 0) x0 x1 (word 1 0) (word 0 0)) outs :=
  th_iff.mpr ⟨ht, ⟨ha, by native_decide, hx, slotTail_zero⟩, ho, by rw [hp, thBlock_one]; rfl⟩

/-- **A two-value row holds** when both slots are canonical. -/
theorem th_two_holds (ha : (a.limb 1).lane >>> 16 = 0) (hx : SlotTail x1) (hy : SlotTail y1)
    (ht : TopsZero (cellsOf (thWords c0 t a (word (2 ^ 16) 0) (word 0 0) (word 0 0) x0 x1 y0 y1)))
    (ho : ∀ x ∈ outs, x.limb 2 = 0)
    (hp : placedBytes c outs = kstep (thPre c0 t a) (slotValue x0 x1 ++ slotValue y0 y1)) :
    KeccakHolds (thFlags c)
      (thWords c0 t a (word (2 ^ 16) 0) (word 0 0) (word 0 0) x0 x1 y0 y1) outs :=
  th_iff.mpr ⟨ht, ⟨ha, by native_decide, hx, hy⟩, ho, by rw [hp, thBlock_two]; rfl⟩

/-- **The encoding row holds** when both slots are canonical and the counter slot holds the
counter's bytes and the padding. -/
theorem th_enc_holds {cb : List UInt8} (hcb : cb.length = 4)
    (hyv : slotValue y0 y1 = cb ++ 1 :: List.replicate 15 0) (ha : (a.limb 1).lane >>> 16 = 0)
    (hx : SlotTail x1) (hy : SlotTail y1)
    (ht : TopsZero (cellsOf (thWords c0 t a (word 0 0) (word 0 0) (word 0 0) x0 x1 y0 y1)))
    (ho : ∀ x ∈ outs, x.limb 2 = 0)
    (hp : placedBytes c outs = kstep (thPre c0 t a) (slotValue x0 x1 ++ cb)) :
    KeccakHolds (thFlags c)
      (thWords c0 t a (word 0 0) (word 0 0) (word 0 0) x0 x1 y0 y1) outs :=
  th_iff.mpr ⟨ht, ⟨ha, by native_decide, hx, hy⟩, ho, by rw [hp, thBlock_enc hcb hyv]; rfl⟩

end Rows

/-! ## The rows as commands -/

section Cmds

variable {rd : Reader} {ρ : X → E} {p : ℕ} {c0 t a x0 x1 y0 y1 : Tm X} {outs : List (Tm X)}

/-- **`th_value`'s command**, `th_one`: the output cells hold the step over the prefix of the
slot's value at byte `p`. -/
theorem thValue_sat (h : (thValue c0 t a [x0, x1] outs p).Sat rd ρ) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ)) (slotValue (x0.eval ρ) (x1.eval ρ)) :=
  th_one h.2.2

/-- **`th_node`'s command**, `th_two`. -/
theorem thNode_sat (h : (thNode c0 t a [x0, x1] [y0, y1] outs p).Sat rd ρ) :
    placedBytes (placeAt p) (outs.map (Tm.eval ρ)) = kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ))
      (slotValue (x0.eval ρ) (x1.eval ρ) ++ slotValue (y0.eval ρ) (y1.eval ρ)) :=
  th_two h.2.2

/-- **`th_value`'s command holds** (`th_one_holds`). -/
theorem thValue_sat_of (ha : ((a.eval ρ).limb 1).lane >>> 16 = 0) (hx : SlotTail (x1.eval ρ))
    (hlen : outs.length = placedCells (placeAt p))
    (hp : placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ)) (slotValue (x0.eval ρ) (x1.eval ρ)))
    (ht : TopsZero (cellsOf (thWords (c0.eval ρ) (t.eval ρ) (a.eval ρ) (word 0 0) (word 0 0) (word 0 0)
      (x0.eval ρ) (x1.eval ρ) (word 1 0) (word 0 0))))
    (ho : ∀ x ∈ outs.map (Tm.eval ρ), x.limb 2 = 0) :
    (thValue c0 t a [x0, x1] outs p).Sat rd ρ :=
  ⟨rfl, by simp [keccakOutCount, thFlags_written, hlen], th_one_holds ha hx ht ho hp⟩

/-- **`th_node`'s command holds** (`th_two_holds`). -/
theorem thNode_sat_of (ha : ((a.eval ρ).limb 1).lane >>> 16 = 0) (hx : SlotTail (x1.eval ρ))
    (hy : SlotTail (y1.eval ρ)) (hlen : outs.length = placedCells (placeAt p))
    (hp : placedBytes (placeAt p) (outs.map (Tm.eval ρ)) =
      kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ))
        (slotValue (x0.eval ρ) (x1.eval ρ) ++ slotValue (y0.eval ρ) (y1.eval ρ)))
    (ht : TopsZero (cellsOf (thWords (c0.eval ρ) (t.eval ρ) (a.eval ρ) (word (2 ^ 16) 0) (word 0 0)
      (word 0 0) (x0.eval ρ) (x1.eval ρ) (y0.eval ρ) (y1.eval ρ))))
    (ho : ∀ x ∈ outs.map (Tm.eval ρ), x.limb 2 = 0) :
    (thNode c0 t a [x0, x1] [y0, y1] outs p).Sat rd ρ :=
  ⟨rfl, by simp [keccakOutCount, thFlags_written, hlen], th_two_holds ha hx hy ht ho hp⟩

end Cmds

end
end LeanVM.Guest.B1.Sig
