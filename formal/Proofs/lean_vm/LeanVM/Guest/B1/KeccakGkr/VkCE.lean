/-
  LeanVM.Guest.B1.KeccakGkr.VkCE

  `verify_keccak`'s slices, completely.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCCK
import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD

/-!
# The slices, completely

`slices_complete`: on `verify_keccak`'s evaluated valuation, the 64 slices `sl` at the cursor
(`724`), the slot rounds' returned run naming `S` (`723`), the stores of the slices at `slices`
and the zero slots `63`, `64`: the values read are the slices, the section holds, and its last
permutation's run holds the state the sponge permutes after absorbing them (a full queue).
Every atom of the section holds by its equations but its residual ones (`slRes`, a kernel check):
the reads at the cursor and through the pointer, the stores and the permutations
(`keccakA_complete`, each on the cells of the slices' `fs_pack` and the capacity before it). The section's facts then come from its soundness (`slicesT_holds`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The slices' section of the body. -/
abbrev slSec : List Stmt := slicesT (.n 724) (.n 8) (.n 723) 726

/-- A read of the slices' section: through the cursor or the slot rounds' pointer. -/
def slRdB : Atom → Bool
  | .load _ p off => (vEqb p (.n 724) && decide (off < 64)) ||
      (vEqb p (.n 723) && decide (8 ≤ off) && decide (off < 13))
  | _ => false

/-- A residual atom of the slices' section: a read, a store of slice `off` at `slices`, or group
`g`'s permutation. -/
def slResB (a : Atom) : Bool :=
  slRdB a || match a with
    | .load d p off => vEqb p (.n 8) && decide (off < 64) && vEqb d (.n (slB 726 off))
    | .keccak ins outs f => decide (f = fsFlags) && (List.range 16).any fun g ↦
        vsEqb ins (slCells 726 g ++ slCap 726 g ++ zeroSlots 63) && vsEqb outs (vRun (slP 726 g) 13)
    | _ => false

theorem sl_ker : slSec.all isAtom = true ∧ (resid (atomsL slSec)).all slResB = true := by
  decide +kernel

theorem sl_st : noneIn ((resid (atomsL slSec)).filter slRdB) vkSt = true := by decide +kernel

theorem sl_rd : ∀ z < 64,
    slSec.any (fun s ↦ stmtEqb s (.atom (.load (.n (slB 726 z)) (.n 724) z))) = true := by
  decide +kernel

theorem sl_ld0 : ∀ j < 5,
    slSec.any (fun s ↦ stmtEqb s (.atom (.load (.n (762 + j)) (.n 723) (8 + j)))) = true := by
  decide +kernel

theorem mem_of_any {B : List Stmt} {t : Stmt} (h : B.any (fun s ↦ stmtEqb s t) = true) : t ∈ B := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  rwa [← stmtEqb_sound he]

/-- Slice `z`'s `fs_next` is in the section. -/
theorem slSec_fsNext {z : ℕ} (hz : z < 64) : ∀ s ∈ fsNextT (.n 724) z (slB 726 z), s ∈ slSec := by
  intro s hs
  rw [show z = 4 * (z / 4) + z % 4 by omega] at hs
  simp only [slSec, slicesT, List.mem_flatten, List.mem_map, List.mem_range]
  refine ⟨_, ⟨z / 4, by omega, rfl⟩, List.mem_append_left _ (List.mem_append_left _ ?_)⟩
  simp only [List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨_, ⟨z % 4, by omega, rfl⟩, List.mem_append_left _ hs⟩

/-- Group `g`'s permutation is in the section. -/
theorem slSec_perm {g : ℕ} (hg : g < 16) : permA (slCells 726 g ++ slCap 726 g) (vRun (slP 726 g) 13) 63 ∈ slSec := by
  simp only [slSec, slicesT, List.mem_flatten, List.mem_map, List.mem_range]
  exact ⟨_, ⟨g, hg, rfl⟩, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩

theorem slIns_length (b g : ℕ) : (slCells b g ++ slCap b g).length = 13 := by
  have : (slCap b g).length = 5 := by unfold slCap; split <;> simp
  simp [slCells, this, List.range_succ]

/-- **The slices, completely**, on stores `S` none of the section's reads is. -/
theorem slices_completeS {St : List Atom}
    (kS : noneIn ((resid (atomsL slSec)).filter slRdB) St = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ slSec, GoodS rd St w σ s) (hz : σ (.n 63) = 0 ∧ σ (.n (63 + 1)) = 0)
    {sl : List E} (hslL : sl.length = 64) (hcur : ReadsAt rd (σ (.n 724)) sl) {S : KeccakState}
    (hp : PtrAt rd (σ (.n 723)) S) (hdst : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (sl.getD z 0)) :
    (∀ z < 64, σ (.n (slB 726 z)) = sl.getD z 0) ∧
      ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).pend.length = rateScalars ∧
      RunOf σ (vRun (slP 726 15) 13) ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).perm ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ slSec next kret := by
  obtain ⟨kA, kR⟩ := sl_ker
  have kRd : ∀ {d p : V} {off : ℕ}, .load d p off ∈ atomsL slSec → slRdB (.load d p off) = true →
      Atom.load d p off ∉ St := fun ha hr ↦
    not_mem_of_noneIn kS _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨ha, by simp [needsSide, inkB]⟩, hr⟩)
  have hcurL : ∀ z < 64, LoadHolds rd (σ (.n 724)) z (sl.getD z 0) := fun z hz ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hcur z (by omega)
  have hv : ∀ z < 64, σ (.n (slB 726 z)) = sl.getD z 0 := fun z hz ↦
    load_val (w := w) (hg (.atom _) (mem_of_any (sl_rd z hz)))
      (kRd (mem_atomsL.mpr (mem_of_any (sl_rd z hz))) (by simp [slRdB, vEqb]; omega)) (hcurL z hz)
  -- the words the permutations read are `KECCAK` cells
  have cL : ∀ z < 64, (σ (.n (slB 726 z + 6))).limb 2 = 0 ∧ (σ (.n (slB 726 z + 8))).limb 2 = 0 :=
    fun z hz ↦ fsPack_cells_limb2 (x := .n (slB 726 z)) (b := slB 726 z + 1) (t := dsObserve) (by simp)
      fun s hs ↦ hg s (slSec_fsNext hz s (List.mem_cons_of_mem _ hs))
  have hcap0 : CapV σ (vRun 762 5) S := by
    refine List.ext_getElem (by simp [length_capOf]) fun j h1 h2 ↦ ?_
    simp only [List.length_map, length_vRun] at h1
    rw [List.getElem_map, getElem_vRun, ← List.getD_eq_getElem _ 0 h2]
    exact load_val (w := w) (hg (.atom _) (mem_of_any (sl_ld0 j h1)))
      (kRd (mem_atomsL.mpr (mem_of_any (sl_ld0 j h1))) (by simp [slRdB, vEqb]; omega)) (hp j h1)
  have KC : ∀ g < 16, (∀ v ∈ slCap 726 g, (σ v).limb 2 = 0) →
      (Atom.keccak (slCells 726 g ++ slCap 726 g ++ zeroSlots 63) (vRun (slP 726 g) 13) fsFlags).Holds
        rd σ := fun g h16 hc ↦
    keccakA_complete (S := St) (slIns_length 726 g) (by simp) (hg _ (slSec_perm h16)) hz fun v hv ↦ by
      rcases List.mem_append.mp hv with hv | hv
      · simp only [slCells, List.mem_flatten, List.mem_map, List.mem_range] at hv
        obtain ⟨_, ⟨j, hj, rfl⟩, hv⟩ := hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        exacts [(cL _ (by omega)).1, (cL _ (by omega)).2]
      · exact hc v hv
  have KH : ∀ g < 16,
      (Atom.keccak (slCells 726 g ++ slCap 726 g ++ zeroSlots 63) (vRun (slP 726 g) 13) fsFlags).Holds
        rd σ := by
    intro g
    induction g with
    | zero => exact fun h ↦ KC 0 h (capV_limb2 hcap0)
    | succ g ih =>
      intro h
      refine KC _ h fun v hv ↦ ?_
      have hk := (holds_keccak_permA (slIns_length 726 g) (by simp) hz).1 (ih (by omega))
      simp only [slCap, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      simp only [length_vRun] at hi
      have := hk.2 ⟨8 + i, by omega⟩
      simp only [getElem_vRun, ← Nat.add_assoc] at this ⊢
      rw [this]; exact cellsOfState_limb2 _ _ _
  have H : ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ slSec next kret := by
    refine fun hn ↦ block_holds kA hσ hg (fun a ha ↦ ?_) hn
    have hr := List.all_eq_true.mp kR a ha
    cases hrd : slRdB a
    · cases a with
      | load d p off =>
        simp only [slResB, hrd, Bool.false_or, Bool.and_eq_true, vEqb_iff, decide_eq_true_eq] at hr
        obtain ⟨⟨h1, hoff⟩, h2⟩ := hr
        left
        rw [h1, h2]
        show LoadHolds rd (σ (.n 8)) off (σ (.n (slB 726 off)))
        rw [hv off hoff]; exact hdst off hoff
      | keccak ins outs f =>
        simp only [slResB, hrd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          List.mem_range, vsEqb_iff] at hr
        obtain ⟨rfl, g, hg16, rfl, rfl⟩ := hr
        exact .inl (KH g hg16)
      | _ => simp only [slResB, slRdB, Bool.false_or, Bool.false_eq_true] at hr
    · right
      have hS := not_mem_of_noneIn kS a (List.mem_filter.mpr ⟨ha, hrd⟩)
      cases a with
      | load d p off =>
        simp only [slRdB, Bool.or_eq_true, Bool.and_eq_true, vEqb_iff, decide_eq_true_eq] at hrd
        cases hrd with
        | inl h =>
          rw [h.1] at hS ⊢
          exact side_load hS (hcurL off h.2)
        | inr h =>
          rw [h.1.1] at hS ⊢
          have := hp (off - 8) (by omega)
          rw [show 8 + (off - 8) = off by omega] at this
          exact side_load hS this
      | _ => simp only [slRdB, Bool.false_eq_true] at hrd
  obtain ⟨-, -, hpend, hrun, -⟩ := slicesT_holds (C := C) hp.ptrOf hz (H (next := True)
    (kret := fun _ ↦ True) trivial)
  have hsl : ((List.range 64).map fun z ↦ σ (.n (slB 726 z))) = sl :=
    List.ext_getElem (by simp [hslL]) fun z h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range, hv z h1, List.getD_eq_getElem _ _ h2]
  rw [hsl] at hpend hrun
  exact ⟨hv, hpend, hrun, H⟩

/-- **The slices, completely**, on the body's stores. -/
theorem slices_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ slSec, GoodS rd vkSt w σ s) (hz : σ (.n 63) = 0 ∧ σ (.n (63 + 1)) = 0)
    {sl : List E} (hslL : sl.length = 64) (hcur : ReadsAt rd (σ (.n 724)) sl) {S : KeccakState}
    (hp : PtrAt rd (σ (.n 723)) S) (hdst : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (sl.getD z 0)) :
    (∀ z < 64, σ (.n (slB 726 z)) = sl.getD z 0) ∧
      ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).pend.length = rateScalars ∧
      RunOf σ (vRun (slP 726 15) 13) ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).perm ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ slSec next kret :=
  slices_completeS sl_st hσ hg hz hslL hcur hp hdst

end
end LeanVM.Guest.B1.VerifySub
