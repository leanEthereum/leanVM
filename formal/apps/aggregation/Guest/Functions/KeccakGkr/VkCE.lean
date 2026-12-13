/-
  Guest.Functions.KeccakGkr.VkCE

  `verify_keccak`'s slices, completely.
-/

module

public import Guest.Functions.KeccakGkr.VkCCK
import Guest.Functions.KeccakGkr.VkIn
import Guest.Functions.KeccakGkr.FsComplete
import Guest.Functions.KeccakGkr.Lib
import Mathlib.Data.List.GetD

/-!
# The slices, completely

`slices_complete`: on `verify_keccak`'s evaluated valuation, the 64 slices `sl` at the cursor
(`713`), the slot rounds' returned run naming `S` (`712`), the stores of the slices at `slices`
and the zero slots `64`, `65`: the values read are the slices, the section holds, and its last
permutation's run holds the state the sponge permutes after absorbing them (a full queue).
Every atom of the section holds by its equations but its residual ones (`slRes`, a kernel check):
the reads at the cursor and through the pointer, the stores and the permutations
(`keccakA_complete`). The section's facts then come from its soundness (`slicesT_holds`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.Functions.ForwardEval Finset
open Common

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The slices' section of the body. -/
abbrev slSec : List Stmt := slicesT (.n 713) (.n 8) (.n 712) 715

/-- A read of the slices' section: through the cursor or the slot rounds' pointer. -/
def slRdB : Atom → Bool
  | .load _ p off => (vEqb p (.n 713) && decide (off < 64)) ||
      (vEqb p (.n 712) && decide (8 ≤ off) && decide (off < 13))
  | _ => false

/-- A residual atom of the slices' section: a read, a store of slice `off` at `slices`, or a
permutation on the zero slots `64`, `65`. -/
def slResB (a : Atom) : Bool :=
  slRdB a || match a with
    | .load d p off => vEqb p (.n 8) && decide (off < 64) && vEqb d (.n (slB 715 off))
    | .keccak ins outs f => decide (f = fsFlags) && ins.length == 17 &&
        vsEqb (ins.drop 13) (zeroSlots 64) && outs.length == 13
    | _ => false

theorem sl_ker : slSec.all isAtom = true ∧ (resid (atomsL slSec)).all slResB = true := by
  decide +kernel

theorem sl_st : noneIn ((resid (atomsL slSec)).filter slRdB) vkSt = true := by decide +kernel

theorem sl_rd : ∀ z < 64,
    slSec.any (fun s ↦ stmtEqb s (.atom (.load (.n (slB 715 z)) (.n 713) z))) = true := by
  decide +kernel

theorem mem_of_any {B : List Stmt} {t : Stmt} (h : B.any (fun s ↦ stmtEqb s t) = true) : t ∈ B := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  rwa [← stmtEqb_sound he]

/-- **The slices, completely**, on stores `S` none of the section's reads is. -/
theorem slices_completeS {St : List Atom}
    (kS : noneIn ((resid (atomsL slSec)).filter slRdB) St = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ slSec, GoodS rd St w σ s) (hz : σ (.n 64) = 0 ∧ σ (.n (64 + 1)) = 0)
    {sl : List E} (hslL : sl.length = 64) (hcur : ReadsAt rd (σ (.n 713)) sl) {S : KeccakState}
    (hp : PtrAt rd (σ (.n 712)) S) (hdst : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (sl.getD z 0)) :
    (∀ z < 64, σ (.n (slB 715 z)) = sl.getD z 0) ∧
      ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).pend.length = rateScalars ∧
      RunOf σ (vRun (slP 715 15) 13) ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).perm ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ slSec next kret := by
  obtain ⟨kA, kR⟩ := sl_ker
  have kRd : ∀ z < 64, Atom.load (.n (slB 715 z)) (.n 713) z ∉ St := fun z hz ↦
    not_mem_of_noneIn kS _ (List.mem_filter.mpr ⟨List.mem_filter.mpr
      ⟨mem_atomsL.mpr (mem_of_any (sl_rd z hz)), by simp [needsSide, inkB]⟩, by simp [slRdB, vEqb]; omega⟩)
  have hcurL : ∀ z < 64, LoadHolds rd (σ (.n 713)) z (sl.getD z 0) := fun z hz ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hcur z (by omega)
  have hv : ∀ z < 64, σ (.n (slB 715 z)) = sl.getD z 0 := fun z hz ↦
    load_val (w := w) (hg (.atom _) (mem_of_any (sl_rd z hz))) (kRd z hz) (hcurL z hz)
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
        show LoadHolds rd (σ (.n 8)) off (σ (.n (slB 715 off)))
        rw [hv off hoff]; exact hdst off hoff
      | keccak ins outs f =>
        simp only [slResB, hrd, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          vsEqb_iff] at hr
        obtain ⟨⟨⟨rfl, hl⟩, hd⟩, ho⟩ := hr
        left
        have hins : ins = ins.take 13 ++ zeroSlots 64 := by rw [← hd, List.take_append_drop]
        have hga : Good rd St w σ (.keccak (ins.take 13 ++ zeroSlots 64) outs fsFlags) := by
          rw [← hins]; exact hg (.atom _) (mem_atomsL.mp (List.mem_filter.mp ha).1)
        have := keccakA_complete (by simp [hl]) ho hga hz
        rwa [← hins] at this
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
  have hsl : ((List.range 64).map fun z ↦ σ (.n (slB 715 z))) = sl :=
    List.ext_getElem (by simp [hslL]) fun z h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range, hv z h1, List.getD_eq_getElem _ _ h2]
  rw [hsl] at hpend hrun
  exact ⟨hv, hpend, hrun, H⟩

/-- **The slices, completely**, on the body's stores. -/
theorem slices_complete (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ slSec, GoodS rd vkSt w σ s) (hz : σ (.n 64) = 0 ∧ σ (.n (64 + 1)) = 0)
    {sl : List E} (hslL : sl.length = 64) (hcur : ReadsAt rd (σ (.n 713)) sl) {S : KeccakState}
    (hp : PtrAt rd (σ (.n 712)) S) (hdst : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (sl.getD z 0)) :
    (∀ z < 64, σ (.n (slB 715 z)) = sl.getD z 0) ∧
      ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).pend.length = rateScalars ∧
      RunOf σ (vRun (slP 715 15) 13) ((⟨S, []⟩ : Fs).absorbAll sl dsObserve).perm ∧
      ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ slSec next kret :=
  slices_completeS sl_st hσ hg hz hslL hcur hp hdst

end
end LeanVM.Guest.Functions.VerifySub
