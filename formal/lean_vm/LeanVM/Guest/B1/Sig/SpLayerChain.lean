/-
  LeanVM.Guest.B1.Sig.SpLayerChain

  `sp_layer`'s chains: a chain's end is its steps' hashes of its start.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSpl
public import LeanVM.Guest.B1.Sig.SpRows
import Mathlib.Tactic.IntervalCases

/-!
# `sp_layer`'s chains

Chain `i` from its digit `d < 15` (`slChain`) takes the steps `d` to `14`: step `j` is one
`th_value` row over the prefix `P ‖ ADRS(chain i, step j)`, reading the slot the step before wrote
(the hinted start at the first) and writing the next, the last writing the chain's end where the key
reads it (`slEnd`). So the end is `kWalk` of the start over the steps' prefixes (`slChain_sound`),
and leanSPHINCS's `chain` from the digit reaches it (`sl_chain_end`).
-/

set_option linter.unusedSimpArgs false

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Ref LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : LName → E} {i d : ℕ}

/-- Chain `i`'s step `j` from digit `d` (`slChain`'s command). -/
def slStep (i d j : ℕ) : Cmd LName :=
  let u := 2 * (j - d)
  if j + 1 = spSteps then
    thValue (lv .c0) (slT 0) (slAddr i j) [slSlot i d u, slSlot i d (u + 1)]
      (chainEndCells (fun k => lv (.vals k)) slSt i) (chainEndAt i)
  else thValue (lv .c0) (slT 0) (slAddr i j) [slSlot i d u, slSlot i d (u + 1)]
    [slSlot i d (u + 2), slSlot i d (u + 3)] 0

theorem slChain_eq (h : d ≠ spSteps) :
    slChain i d spSteps = (List.range' d (spSteps - d)).map (slStep i d) := by
  unfold slChain
  rw [ite_eq_right h]
  rfl

theorem placeAt_zero : placeAt 0 = 0 := rfl

/-- The cells a chain's last step writes hold its end. -/
theorem slEnd_cells (i : ℕ) :
    placedBytes (placeAt (chainEndAt i)) ((chainEndCells (fun k => lv (.vals k)) slSt i).map (Tm.eval ρ)) =
      slEnd ρ i := by
  unfold slEnd chainEndCells chainEndAt
  by_cases h : i / 2 = 0
  · simp only [h, ↓reduceIte, placeAt_zero]
    rfl
  · simp only [h, ↓reduceIte, List.map_map]
    rw [gridValue]
    have : placeAt ((42 + 20 * i) % 16) = gridPlace i := by
      apply Fin.ext
      simp only [placeAt, gridPlace]
      omega
    rw [this]
    rfl

/-- The slot's value in cells `u`, `u + 1`. -/
noncomputable abbrev slotAt (ρ : LName → E) (i d u : ℕ) : List UInt8 :=
  slotValue ((slSlot i d u).eval ρ) ((slSlot i d (u + 1)).eval ρ)

/-- **A step's row, sound**: step `d + k` hashes the slot it reads into the next slot, or at the last
step into the chain's end. -/
theorem slStep_out {k : ℕ} (h : (slStep i d (d + k)).Sat rd ρ) :
    (if d + k + 1 = spSteps then slEnd ρ i else slotAt ρ i d (2 * k + 2)) =
      kstep (thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i (d + k)).eval ρ)) (slotAt ρ i d (2 * k)) := by
  unfold slStep at h
  dsimp only at h
  rw [show d + k - d = k by omega] at h
  by_cases hl : d + k + 1 = spSteps
  · rw [ite_eq_left hl] at h ⊢
    have e := thValue_sat h
    rw [slEnd_cells] at e
    exact e
  · rw [ite_eq_right hl] at h ⊢
    have e := thValue_sat h
    rw [placeAt_zero] at e
    exact e

/-- **A chain, sound**: when chain `i`'s commands hold from digit `d < 15`, its end is `kWalk` of the
start, the slot cells `0`, `1`, over the chain's prefixes. -/
theorem slChain_sound (hd : d < spSteps) (hs : Cmd.SatList rd ρ (slChain i d spSteps)) :
    slEnd ρ i = kWalk (fun j => thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i j).eval ρ)) d (spSteps - d)
      (slotAt ρ i d 0) := by
  rw [slChain_eq (by omega), spl_satList_map] at hs
  have hrow : ∀ k, d + k < spSteps → (slStep i d (d + k)).Sat rd ρ :=
    fun k hk ↦ hs (d + k) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have step : ∀ k, d + k < spSteps →
      (if d + k + 1 = spSteps then slEnd ρ i else slotAt ρ i d (2 * k + 2)) =
        kWalk (fun j => thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i j).eval ρ)) d (k + 1) (slotAt ρ i d 0) := by
    intro k
    induction k with
    | zero => exact fun hk ↦ slStep_out (hrow 0 hk)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [ite_eq_right (by omega)] at hprev
      rw [slStep_out (hrow (k + 1) hk), kWalk_succ, show 2 * (k + 1) = 2 * k + 2 by omega, hprev]
  have h := step (spSteps - d - 1) (by omega)
  rwa [ite_eq_left (by omega), show spSteps - d - 1 + 1 = spSteps - d by omega] at h

theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, Id.run (l.mapM f) = l.map fun a => Id.run (f a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, ← mapM_id f l]
    rfl

/-- A walk reads its prefixes only at the steps it takes. -/
theorem kWalk_congr {f g : ℕ → List UInt8} :
    ∀ (d n : ℕ) (x : List UInt8), (∀ j, d ≤ j → j < d + n → f j = g j) → kWalk f d n x = kWalk g d n x
  | _, 0, _, _ => rfl
  | d, n + 1, x, h => by
    rw [kWalk, kWalk, h d le_rfl (by omega)]
    exact kWalk_congr (d + 1) n _ fun j h1 h2 => h j (by omega) (by omega)

/-- **A chain reaches its end**: from the value the signature carries at its digit, leanSPHINCS's
`chain` reaches the end the key reads, over the steps' prefixes `P ‖ ADRS(chain i, step j)`. -/
theorem sl_chain_end {P : HashSig.HashInput} (hP : P.length = 20) {l tree leaf : ℕ}
    (hpre : ∀ j < spSteps, thPre (ρ .c0) ((slT 0).eval ρ) ((slAddr i j).eval ρ) =
      P ++ HashSig.address l tree Sphincs.AddressType.chain leaf i j)
    (hk : spDigit ρ i < 16) (hs : Cmd.SatList rd ρ (slChain i (spDigit ρ i) spSteps)) :
    Id.run (Sphincs.chain (m := Id) keccakF1600 P l tree leaf i (spChainValue ρ i) (spDigit ρ i) 15) =
      slEnd ρ i := by
  unfold spChainValue
  by_cases h15 : spDigit ρ i = 15
  · rw [ite_eq_left h15, h15]
    rfl
  · rw [ite_eq_right h15]
    have hd : spDigit ρ i < spSteps := by simp only [spSteps]; omega
    have hw := slChain_sound hd hs
    have e := sp_chain_kWalk hP l tree leaf i (15 - spDigit ρ i) (spDigit ρ i)
      (slotValue (ρ (.start (2 * i))) (ρ (.start (2 * i + 1)))) (length_slotValue _ _)
    rw [show spDigit ρ i + (15 - spDigit ρ i) = 15 by omega] at e
    rw [e, hw]
    refine kWalk_congr _ _ _ fun j _ h2 => (hpre j (by simp only [spSteps]; omega)).symm

end
end LeanVM.Guest.B1.Sig
