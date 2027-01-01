/-
  LeanVM.Guest.B1.Sig.ThRow

  An addressed hash `Th(P, A, x)` of either scheme as one `KECCAK`: the row holds exactly when its
  words hold their bytes and its output is the word of the hash's value.
-/

module

public import LeanVM.Guest.B1.Sig.WotsRef
public import LeanVM.Guest.B1.Sig.Names
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Core.Vc
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Tactic.SplitIfs

/-!
# An addressed hash, one row

Every addressed hash of both schemes is one `KECCAK` in input layout `2` (`thRow`), over the words
`c0`, `t`, `a` of the prefix `P ‖ A`, `42` bytes (`thPre`), then three words of twenty bytes and the
block's last bytes. It holds exactly when each word holds its bytes and the output is the word of the
value that one permutation gives of the padded block, cut in two when the row cuts it (`cutWords`):

* `thValue_iff`: one value `x`, a chain step or a FORS leaf;
* `thNode_iff`: two values, a node of a tree;
* `thEnc_iff`: a value, then a counter's four bytes, the WOTS+C encoding.

Each is an equivalence, soundness and completeness at once. `kstep pre x` is the value one
permutation of the padded block `pre ‖ x` gives: the first `20` bytes of Keccak-256 of `pre ‖ x`
(`kstep_eq_kHash`), the schemes' `Th`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak LeanVM.Core LeanVM.Guest.Ref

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

theorem length_kstep (pre x : List UInt8) : (kstep pre x).length = 20 := length_outputValue _

theorem length_kHash (bs : List UInt8) : (kHash bs).length = 20 := by
  simp [kHash, digestBytes, wordBytes]

/-- **A step is the truncated hash** of a message shorter than a block. -/
theorem kstep_eq_kHash {pre x : List UInt8} (h : (pre ++ x).length < 136) :
    kstep pre x = kHash (pre ++ x) := by
  rw [kstep, kHash, keccak256_one _ h, outputValue_eq_take]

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

/-! ## A fresh row -/

/-- **A fresh row**, in any layouts: its nine words hold their bytes and it writes one permutation of them. -/
theorem freshRow_iff {f : KeccakFlags} {xs outs : List E} (hx : xs.length = 9) :
    KeccakHolds f (xs ++ [0, 0, 0, 0]) outs ↔ (f.input.Holds fun c ↦ xs.getD c 0) ∧
      KeccakWrites f (absorbBlock zeroState (f.input.rate fun c ↦ xs.getD c 0)) outs := by
  refine keccakHolds_block (S := zeroState) fun c ↦ ?_
  rw [stateWord_zero, zero_add, cellsOf]
  split
  · exact List.getD_append _ _ _ _ (by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega), hx, show [(0 : E), 0, 0, 0] = List.replicate 4 0 from rfl,
      List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-! ## The prefix -/

/-- **The prefix of an addressed hash**, `P ‖ A`: the `16`, `18` and `8` bytes that the row's first
three words hold. -/
def thPre (c0 t a : E) : List UInt8 := firstBytes 16 c0 ++ firstBytes 18 t ++ firstBytes 8 a

@[simp] theorem length_thPre (c0 t a : E) : (thPre c0 t a).length = 42 := by
  simp [thPre, length_firstBytes]

/-- The row's first three words hold their bytes. -/
def ThHolds (c0 t a : E) : Prop := WordHolds 16 c0 ∧ WordHolds 18 t ∧ WordHolds 8 a

/-! ## The value written -/

theorem cutIndex_firstWordBytes (p : Fin 5) : cutIndex (firstWordBytes p) = p := by revert p; decide

/-- **A row that writes its value**, whole or cut at a `firstWordBytes`, writes `cutWords`. -/
theorem keccakWrites_cutWords {cut : ℕ} (hc : cut = 0 ∨ ∃ p : Fin 5, cut = firstWordBytes p) {O : KeccakState}
    {outs : List E} (ho : outs.length = if cut = 0 then 1 else 2) :
    KeccakWrites (thFlags cut) O outs ↔ outs = cutWords cut (outputValue O) := by
  rcases hc with rfl | ⟨p, rfl⟩
  · obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp ho
    refine (keccakWrites_9 rfl).trans ?_
    simp [cutWords]
  · have h0 : firstWordBytes p ≠ 0 := by simp [firstWordBytes]
    rw [ite_eq_right h0] at ho
    obtain ⟨o0, o1, rfl⟩ := List.length_eq_two.mp ho
    refine (keccakWrites_from10 (p := p) (by rw [thFlags, ite_eq_right h0, cutIndex_firstWordBytes])).trans ?_
    simp [cutWords, h0]

/-! ## The rows -/

section Rows

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 t a x y z l r : Tm X} {outs : List (Tm X)} {cut : ℕ}

/-- **An addressed hash's row**: it holds exactly when its words hold their bytes and its output is the
value one permutation of its padded message gives, when the bytes its words hold after the prefix are the
message `m`, the padding's first byte and zeros. -/
theorem thRow_iff (hc : cut = 0 ∨ ∃ p : Fin 5, cut = firstWordBytes p) (ho : outs.length = if cut = 0 then 1 else 2)
    {m : List UInt8} (hm : m.length < 60)
    (hx : wordValue (x.eval ρ) ++ wordValue (y.eval ρ) ++ wordValue (z.eval ρ) =
      m ++ 1 :: List.replicate (59 - m.length) 0) :
    (thRow c0 t a x y z outs cut).Sat rd ρ ↔ ThHolds (c0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      (WordHolds 20 (x.eval ρ) ∧ WordHolds 20 (y.eval ρ) ∧ WordHolds 20 (z.eval ρ)) ∧
      outs.map (Tm.eval ρ) = cutWords cut (kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ)) m) := by
  have hblock : xorRate zeroState (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) ++ (wordValue (x.eval ρ) ++
      wordValue (y.eval ρ) ++ wordValue (z.eval ρ)) ++ (List.replicate 33 0 ++ [0x80])) =
      xorRate zeroState (padBlock (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) ++ m)) := by
    rw [hx, List.append_assoc, List.append_assoc, ← List.append_assoc]
    refine xorRate_pad (by simp; omega) ?_
    rw [List.take_of_length_le (by simp; omega)]
    simp only [List.cons_append, ← List.append_assoc, List.replicate_append_replicate, List.length_append,
      length_thPre]
    congr 3
    omega
  have h0 : WordHolds 20 (word 0 0) := by decide +kernel
  have hclose : WordHolds 14 (wordN (2 ^ 111)) := by decide +kernel
  have hend : firstBytes 20 (word 0 0) ++ firstBytes 14 (wordN (2 ^ 111)) = List.replicate 33 0 ++ [0x80] := by
    decide +kernel
  have hcount : (outs.map (Tm.eval ρ)).length = keccakOutCount (thFlags cut) := by
    simp only [List.length_map, ho, keccakOutCount, thFlags]
    split_ifs <;> simp
  refine (and_iff_right rfl).trans ((and_iff_right hcount).trans ?_)
  refine (keccakHolds_2 rfl).trans ?_
  rw [← hend, thPre] at hblock
  simp only [List.append_assoc, wordValue, Tm.eval] at hblock ⊢
  rw [hblock, keccakWrites_cutWords hc (by simpa using ho)]
  simp only [ThHolds, h0, hclose, true_and, and_assoc, thPre, List.append_assoc, kstep]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, _, h⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, rfl, h⟩⟩

/-- The words that pad a hash's values in place of values hold their bytes. -/
theorem holds_pad : WordHolds 20 (word 1 0) ∧ WordHolds 20 (word 0 0) := by decide +kernel

/-- **`th_value`'s row**: a chain step, a FORS leaf. -/
theorem thValue_iff (hc : cut = 0 ∨ ∃ p : Fin 5, cut = firstWordBytes p) (ho : outs.length = if cut = 0 then 1 else 2) :
    (thValue c0 t a x outs cut).Sat rd ρ ↔ ThHolds (c0.eval ρ) (t.eval ρ) (a.eval ρ) ∧ WordHolds 20 (x.eval ρ) ∧
      outs.map (Tm.eval ρ) =
        cutWords cut (kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ)) (wordValue (x.eval ρ))) := by
  have hl : (wordValue (x.eval ρ)).length = 20 := length_wordValue _
  have hp : wordValue (word 1 0) ++ wordValue (word 0 0) = 1 :: List.replicate 39 0 := by decide +kernel
  rw [thValue, thRow_iff (m := wordValue (x.eval ρ)) hc ho (by omega) (by
    rw [List.append_assoc, hl]
    exact congrArg _ hp)]
  simp only [Tm.eval, holds_pad, and_true]

/-- **`th_node`'s row**: a node over the values `l` and `r`. -/
theorem thNode_iff (hc : cut = 0 ∨ ∃ p : Fin 5, cut = firstWordBytes p) (ho : outs.length = if cut = 0 then 1 else 2) :
    (thNode c0 t a l r outs cut).Sat rd ρ ↔ ThHolds (c0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      (WordHolds 20 (l.eval ρ) ∧ WordHolds 20 (r.eval ρ)) ∧
      outs.map (Tm.eval ρ) = cutWords cut (kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ))
        (wordValue (l.eval ρ) ++ wordValue (r.eval ρ))) := by
  have hl : (wordValue (l.eval ρ) ++ wordValue (r.eval ρ)).length = 40 := by
    rw [List.length_append, length_wordValue, length_wordValue]
  have hp : wordValue (word 1 0) = 1 :: List.replicate 19 0 := by decide +kernel
  rw [thNode, thRow_iff (m := wordValue (l.eval ρ) ++ wordValue (r.eval ρ)) hc ho (by omega) (by
    rw [hl]
    exact congrArg _ hp)]
  simp only [Tm.eval, holds_pad, and_true]

/-- **The encoding's row**: the value `x`, then the counter's four bytes `cb`, which the word `y` holds
with the padding's first byte. -/
theorem thEnc_iff {o : Tm X} {cb : List UInt8} (hcb : cb.length = 4)
    (hy : wordValue (y.eval ρ) = cb ++ 1 :: List.replicate 15 0) :
    (thRow c0 t a x y (kn 0) [o] 0).Sat rd ρ ↔ ThHolds (c0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      (WordHolds 20 (x.eval ρ) ∧ WordHolds 20 (y.eval ρ)) ∧
      o.eval ρ = valueWord (kstep (thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ)) (wordValue (x.eval ρ) ++ cb)) := by
  have hl : (wordValue (x.eval ρ) ++ cb).length = 24 := by rw [List.length_append, length_wordValue, hcb]
  have hp : 1 :: List.replicate 15 0 ++ wordValue (word 0 0) = 1 :: List.replicate 35 (0 : UInt8) := by
    decide +kernel
  rw [thRow_iff (m := wordValue (x.eval ρ) ++ cb) (.inl rfl) rfl (by omega) (by
    rw [hl, hy, List.append_assoc, List.append_assoc, List.append_assoc]
    exact congrArg (fun l ↦ _ ++ (cb ++ l)) hp)]
  simp only [Tm.eval, holds_pad, and_true, List.map_cons, List.map_nil, cutWords, ↓reduceIte, List.cons.injEq]

end Rows

end
end LeanVM.Guest.B1.Sig
