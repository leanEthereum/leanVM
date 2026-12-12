/-
  LeanVM.Guest.B1.Sig.WotsChain

  `wots_chain`'s commands: a chain's end is its steps' hashes of its start, and an honest chain's
  commands hold.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow

/-!
# A chain

Each step `j` of `wotsChain` is a one-value row (`th_one_sat`) over the prefix `chainPre j`: the
cell `EP0`, the T cell and the address word `(i, j)`. It reads the slot the step before wrote (the
hinted start at the first) and writes its output's value at byte `0` of the next step's slot, the
last at byte `(8 + 2 i) mod 16` of the key's grid, where `gridValue` reads value `i`. So the end is
`kWalk` of the start over the chain's prefixes (`wotsChain_sound`), and the commands hold when each
slot a step reads is canonical and each step's output cells hold its value (`wotsChain_honest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak

@[expose] public section

variable {X : Type} {rd : Reader} {ρ : X → E} {c0 tc : Tm X} {slot stream : ℕ → Tm X}
  {i d steps : ℕ}

/-- The prefix of chain `i`'s step `j`: `EP0`, the T cell, the address word `(i, j)`. -/
def chainPre (c0 tc : E) (i j : ℕ) : List UInt8 := thPre c0 tc (word (chainAddr i j) 0)

/-- Step `j`'s command (`wotsChain`'s). -/
def chainRow (c0 tc : Tm X) (slot stream : ℕ → Tm X) (i d steps j : ℕ) : Cmd X :=
  let m := (8 + 18 * i) / 16
  let u := 2 * (j - d)
  let ins := thIns c0 tc (kn (chainAddr i j)) zeroRun [slot u, slot (u + 1)] pad1
  if j + 1 = steps then
    .keccak ins [stream m, stream (m + 1)] (thFlags ⟨(4 + i) % 8, Nat.mod_lt _ (by decide)⟩)
  else .keccak ins [slot (u + 2), slot (u + 3)] (thFlags 0)

theorem wotsChain_eq (c0 tc : Tm X) (slot stream : ℕ → Tm X) (i d steps : ℕ) :
    wotsChain c0 tc slot stream i d steps =
      (List.range' d (steps - d)).map (chainRow c0 tc slot stream i d steps) := rfl

/-- Every command of a mapped list holds. -/
theorem satList_map {α : Type} {F : α → Cmd X} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, satList_map]
    simp

/-- The grid's value `i` from its terms. -/
abbrev gridAt (stream : ℕ → Tm X) (ρ : X → E) (i : ℕ) : List UInt8 :=
  gridValue (fun k ↦ (stream k).eval ρ) i

/-- The value in slot cells `u`, `u + 1`. -/
abbrev slotAt (slot : ℕ → Tm X) (ρ : X → E) (u : ℕ) : List UInt8 :=
  slotValue ((slot u).eval ρ) ((slot (u + 1)).eval ρ)

/-- **A step's row, sound**: step `d + k` hashes the slot it reads into the next slot, or at the
last step into the grid's value `i`. -/
theorem chainRow_out {k : ℕ} (h : (chainRow c0 tc slot stream i d steps (d + k)).Sat rd ρ) :
    (if d + k + 1 = steps then gridAt stream ρ i else slotAt slot ρ (2 * k + 2)) =
      kstep (chainPre (c0.eval ρ) (tc.eval ρ) i (d + k)) (slotAt slot ρ (2 * k)) := by
  unfold chainRow at h
  rw [show d + k - d = k by omega] at h
  by_cases hl : d + k + 1 = steps
  · rw [ite_eq_left hl] at h ⊢
    have e := th_one_sat h
    rw [gridAt, gridValue]
    exact e
  · rw [ite_eq_right hl] at h ⊢
    have e := th_one_sat h
    rw [slotAt, slotValue, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
    exact e

/-- **A chain, sound**: when chain `i`'s commands hold, from digit `d < steps`, the grid's value
`i` is `kWalk` of the start, the slot cells `0`, `1`, over the chain's prefixes. -/
theorem wotsChain_sound (hd : d < steps) (hs : Cmd.SatList rd ρ (wotsChain c0 tc slot stream i d steps)) :
    gridAt stream ρ i =
      kWalk (chainPre (c0.eval ρ) (tc.eval ρ) i) d (steps - d) (slotAt slot ρ 0) := by
  rw [wotsChain_eq, satList_map] at hs
  have hrow : ∀ k, d + k < steps → (chainRow c0 tc slot stream i d steps (d + k)).Sat rd ρ :=
    fun k hk ↦ hs (d + k) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  have step : ∀ k, d + k < steps →
      (if d + k + 1 = steps then gridAt stream ρ i else slotAt slot ρ (2 * k + 2)) =
        kWalk (chainPre (c0.eval ρ) (tc.eval ρ) i) d (k + 1) (slotAt slot ρ 0) := by
    intro k
    induction k with
    | zero => exact fun hk ↦ chainRow_out (hrow 0 hk)
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      rw [ite_eq_right (by omega)] at hprev
      rw [chainRow_out (hrow (k + 1) hk), kWalk_succ, show 2 * (k + 1) = 2 * k + 2 by omega, hprev]
  have h := step (steps - d - 1) (by omega)
  rwa [ite_eq_left (by omega), show steps - d - 1 + 1 = steps - d by omega] at h

/-- **An honest chain's commands hold**: each slot a step reads is canonical, and each step's
output cells hold the step's value, in the next slot or, at the last step, at the grid's value
`i`; every cell a step reads or writes has a zero top limb. -/
theorem wotsChain_honest (hc0 : (c0.eval ρ).limb 2 = 0) (htc : (tc.eval ρ).limb 2 = 0)
    (hslot : ∀ u, ((slot u).eval ρ).limb 2 = 0) (hstream : ∀ m, ((stream m).eval ρ).limb 2 = 0)
    (htail : ∀ k, d + k < steps → SlotTail ((slot (2 * k + 1)).eval ρ))
    (hout : ∀ k, d + k < steps →
      (if d + k + 1 = steps then gridAt stream ρ i else slotAt slot ρ (2 * k + 2)) =
        kstep (chainPre (c0.eval ρ) (tc.eval ρ) i (d + k)) (slotAt slot ρ (2 * k))) :
    Cmd.SatList rd ρ (wotsChain c0 tc slot stream i d steps) := by
  rw [wotsChain_eq, satList_map]
  intro j hj
  obtain ⟨hj1, hj2⟩ := List.mem_range'_1.mp hj
  obtain ⟨k, rfl⟩ : ∃ k, j = d + k := ⟨j - d, by omega⟩
  have ho := hout k (by omega)
  have ht := htail k (by omega)
  show (chainRow c0 tc slot stream i d steps (d + k)).Sat rd ρ
  unfold chainRow
  rw [show d + k - d = k by omega]
  by_cases hl : d + k + 1 = steps
  · rw [ite_eq_left hl] at ho ⊢
    exact th_one_sat_of rfl ht ho (thWords_tops hc0 htc rfl rfl rfl rfl rfl (hslot _) (hslot _) rfl rfl)
      (hstream _) (hstream _)
  · rw [ite_eq_right hl] at ho ⊢
    exact th_one_sat_of rfl ht ho (thWords_tops hc0 htc rfl rfl rfl rfl rfl (hslot _) (hslot _) rfl rfl)
      (hslot _) (hslot _)

end
end LeanVM.Guest.B1.Sig
