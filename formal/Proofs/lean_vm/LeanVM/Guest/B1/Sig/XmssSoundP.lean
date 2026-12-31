/-
  LeanVM.Guest.B1.Sig.XmssSoundP

  leanXMSS's soundness, the prologue: what the hinted words, the range row, the root's word and the
  claim's stores of `verify_lean_xmss` establish.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# leanXMSS's prologue

`xPrologue_sound`: the guest's hint (the thirteen words `h` and `rnd[1]`) is a `Hint` of numbers in
range, and `signer`'s five cells hold the claim's cells. The words are in `K`; `P`'s and `R`'s are
below `2^32` by the range row, and the root's last four bytes because the root's word, which the path's
last hash writes, holds twenty bytes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
  LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-- **A word of `K`** is the word of a number below `2^64`. -/
theorem isInK_word {x : E} (hx : IsInK x) : ∃ n < 2 ^ 64, x = word n 0 := by
  obtain ⟨a, rfl⟩ := (isInK_iff _).mp hx
  exact ⟨kToNat a, kToNat_lt _, by rw [show word (kToNat a) 0 = ofK (K.ofBits (kToNat a)) from rfl, ofBits_kToNat]⟩

/-- **The prologue**: the hint is the `Hint` of numbers in range, and the claim's cells are stored. -/
theorem xPrologue_sound {rd : Reader} {ρ : XName → E} (hK : Cmd.SatList rd ρ xInK)
    (hR : xRange.Sat rd ρ) (hroot : WordHolds 20 (xRoot.eval ρ)) (hC : Cmd.SatList rd ρ xClaim) :
    ∃ (h : Hint) (rn : ℕ), h.Ok ∧ h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn ∧ rn < 2 ^ 32 ∧
      ∀ i < 5, LoadHolds rd (ρ .signer) i (h.claimCells.getD i 0) := by
  -- the hinted words, in `K`
  simp only [xInK, Cmd.satList_append, Cmd.satList_unroll] at hK
  obtain ⟨hK6, hK12, -⟩ := hK
  have k2 : ∀ k < 6, IsInK (ρ (.h (2 * k))) ∧ IsInK (ρ (.h (2 * k + 1))) := fun k hk ↦
    (hK6 k (Nat.zero_le _) hk).1
  have kh : ∀ i < 13, IsInK (ρ (.h i)) := fun i hi ↦ by
    rcases (by omega : i = 12 ∨ i = 2 * (i / 2) ∧ i / 2 < 6 ∨ i = 2 * (i / 2) + 1 ∧ i / 2 < 6) with rfl | ⟨e, h⟩ | ⟨e, h⟩
    · exact hK12.1
    · rw [e]; exact (k2 _ h).1
    · rw [e]; exact (k2 _ h).2
  -- the 32-bit words
  have hr := rangeRow_sat (by decide) hR (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨kh 0 (by decide), kh 1 (by decide), kh 2 (by decide), kh 3 (by decide), kh 4 (by decide), hK12.2⟩)
  have hp : ∀ i < 5, ∃ n < 2 ^ 32, ρ (.h i) = word n 0 := fun i hi ↦ by
    interval_cases i <;> exact hr (xh _) (by simp)
  obtain ⟨rn, hrn, er⟩ := hr (xRnd 1) (by simp)
  obtain ⟨rt, hrt, ert⟩ := root_tail (hv := fun i ↦ ρ (.h i)) (kh 5 (by decide)) (kh 6 (by decide))
    (kh 7 (by decide)) hroot
  obtain ⟨l0, hl0, e6⟩ := isInK_word (kh 6 (by decide))
  obtain ⟨l1, hl1, e7⟩ := isInK_word (kh 7 (by decide))
  choose! p hp32 ep using hp
  choose! m hm64 em using fun i (hi : i < 5) ↦ isInK_word (kh (8 + i) (by omega))
  let h : Hint := ⟨p, rt, l0, l1, m⟩
  have ho : h.Ok := ⟨hp32, hrt, hl0, hl1, hm64⟩
  have hw : h.Words (fun i => ρ (.h i)) (ρ (.rnd 1)) rn := ⟨ep, ert, e6, e7, em, er⟩
  refine ⟨h, rn, ho, hw, hrn, ?_⟩
  obtain ⟨c0, c1, c2, c3, c4, -⟩ := hC
  intro i hi
  rw [← hw.gsig_eq ho]
  interval_cases i
  exacts [c0, c1, c2, c3, c4]

end
end LeanVM.Guest.B1.Sig
