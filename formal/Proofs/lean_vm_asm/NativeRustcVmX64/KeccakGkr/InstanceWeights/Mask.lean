module

public import NativeVm.Equiv.KeccakRmfe
public import NativeVm.Model.KeccakGkr

/-! Model identities for the three limb-wise accumulators of the bit loop. -/

namespace NativeRustcVmX64.KeccakGkr.InstanceWeights

open NativeVm.Model LeanVM.Parameters

@[expose] public section

/-- The words `f b` of the bits `b < n` of `M`, summed. -/
def xorN (f : Nat → BitVec 64) (M : Nat) : Nat → BitVec 64
  | 0 => 0
  | n + 1 => xorN f M n ^^^ (if M.testBit n then f n else 0)

/-- The words `f b` of `M`'s bits `b < 24`, summed. -/
abbrev xorOf (f : Nat → BitVec 64) (M : Nat) : BitVec 64 := xorN f M 24

/-- The mask of weight `e`: `RMFE_EMBED`'s word. -/
def iwMask (e : Nat) : Nat := (rmfeEmbedW.getD e 0).toNat % 2 ^ 24

/-- The selected powers below bit `j`, accumulated in the three field limbs. -/
def partialWeight (s : EW) (e j : Nat) : EW :=
  let p := fun b ↦ (powers s 24).getD b 0
  let w := iwMask e
  ⟨UInt64.ofBitVec (xorN (fun b ↦ (p b).c0.toBitVec) w j),
    UInt64.ofBitVec (xorN (fun b ↦ (p b).c1.toBitVec) w j),
    UInt64.ofBitVec (xorN (fun b ↦ (p b).c2.toBitVec) w j)⟩

end

public section

/-- A sum over a word's bits, word by word. -/
theorem sumE_bits (P : Nat → EW) (w : UInt64) (f : EW → UInt64)
    (hf : ∀ x y, f (x + y) = f x ^^^ f y) (h0 : f 0 = 0) {n : Nat} (hn : n ≤ 24) :
    (f (sumE ((Array.range n).filterMap fun b ↦ if testBitW w b then some (P b) else none))).toBitVec =
      xorN (fun b ↦ (f (P b)).toBitVec) (w.toNat % 2 ^ 24) n := by
  induction n with
  | zero =>
    have e0 : (Array.range 0).filterMap (fun b ↦ if testBitW w b then some (P b) else none) = #[] :=
      Array.toList_inj.mp (by rw [Array.toList_filterMap, Array.toList_range]; rfl)
    rw [e0]
    simp [sumE, xorN, h0]
  | succ n ih =>
    have e : (Array.range (n + 1)).filterMap (fun b ↦ if testBitW w b then some (P b) else none) =
        ((Array.range n).filterMap fun b ↦ if testBitW w b then some (P b) else none) ++
          (if testBitW w n then #[P n] else #[]) := by
      apply Array.toList_inj.mp
      rw [Array.toList_filterMap, Array.toList_range, List.range_succ, List.filterMap_append,
        Array.toList_append, Array.toList_filterMap, Array.toList_range]
      split <;> simp_all
    rw [e, xorN, ← ih (by omega), NativeVm.Equiv.testBitW_eq w (by omega), Nat.testBit_mod_two_pow,
      decide_eq_true (show n < 24 by omega), Bool.true_and]
    cases w.toNat.testBit n <;> simp [sumE, hf]

/-- **The model's weight `e`**, word by word: the sum of the powers' words over its mask. -/
theorem iw_word (s : EW) {e : Nat} (he : e < 16) (f : EW → UInt64)
    (hf : ∀ x y, f (x + y) = f x ^^^ f y) (h0 : f 0 = 0) :
    (f ((keccakInstanceWeights s).getD e 0)).toBitVec =
      xorOf (fun b ↦ (f ((powers s 24).getD b 0)).toBitVec) (iwMask e) := by
  have hsz : e < rmfeEmbedW.size := by
    simp only [rmfeEmbedW, Array.size_map, List.size_toArray, NativeVm.Equiv.rmfeEmbed_length]
    exact he
  rw [keccakInstanceWeights, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_eq_getElem hsz, Option.map_some, Option.getD_some, iwMask,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz, Option.getD_some]
  exact sumE_bits _ _ f hf h0 (Nat.le_refl _)

theorem partialWeight_zero (s : EW) (e : Nat) : partialWeight s e 0 = 0 := rfl

theorem partialWeight_succ (s : EW) (e j : Nat) :
    partialWeight s e (j + 1) = partialWeight s e j +
      (if (iwMask e).testBit j then (powers s 24).getD j 0 else 0) := by
  change partialWeight s e (j + 1) = EW.add (partialWeight s e j) _
  cases h : (iwMask e).testBit j <;>
    simp only [partialWeight, xorN, h, Bool.false_eq_true, ite_false, ite_true, EW.add] <;>
    congr 1

theorem partialWeight_done (s : EW) {e : Nat} (he : e < 16) :
    partialWeight s e 24 = (keccakInstanceWeights s).getD e 0 := by
  have h0 := iw_word s he EW.c0 (fun _ _ ↦ rfl) rfl
  have h1 := iw_word s he EW.c1 (fun _ _ ↦ rfl) rfl
  have h2 := iw_word s he EW.c2 (fun _ _ ↦ rfl) rfl
  simp only [partialWeight, ← h0, ← h1, ← h2, UInt64.ofBitVec_toBitVec]

end

end NativeRustcVmX64.KeccakGkr.InstanceWeights
