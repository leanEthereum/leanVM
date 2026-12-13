/-
  Guest.Functions.KeccakGkr.VkCH

  `verify_keccak`'s final check and return, completely.
-/

module

public import Guest.Functions.KeccakGkr.VkCCK
public import Guest.Functions.KeccakGkr.VkChecks
import Guest.Functions.KeccakGkr.VkCA

/-!
# The final check and the return, completely

`vkFinA_complete`: on `verify_keccak`'s evaluated valuation, the words the section reads in memory
(`finPs`: the weights, `z_vals`, the slices, the last claim's record, the last opening record, the
slot point, the last claim's point, local point and lanes), every statement up to the checked value
holds (its residual atoms are reads, not stores, a kernel check); the values are then the
soundness's (`vkFinA_holds`). `vkFinTail_complete`: the check holding at the honest values and the
returned run's address placed, the tail holds and returns the address and the cursor `·g^64`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Functions.ForwardEval LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters Common.Transcript
open LeanVM.Protocol.KeccakGkr

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The pointers the final section reads through, and their ranges. -/
def finPs : List (V × ℕ × ℕ) :=
  [(.n 4, 0, 56), (.n 7, 0, 4), (.n 8, 0, 64), (.n 84, 267, 286), (.n 707, 3, 5), (.n 708, 0, 6),
    (.n 1253, 0, 1), (.n 1358, 0, 6), (.n 2611, 0, 25)]

theorem fin_ker : vkFinA.all isAtom = true ∧ (resid (atomsL vkFinA)).all (ldR finPs) = true := by
  decide +kernel

theorem fin_st : noneIn (resid (atomsL vkFinA)) vkSt = true := by decide +kernel

/-- **The final section up to the checked value, completely**, on stores none of its reads is. -/
theorem vkFinA_completeS {St : List Atom} (kS : noneIn (resid (atomsL vkFinA)) St = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkFinA, GoodS rd St w σ s)
    (hW : ∀ q ∈ finPs, ∀ off, q.2.1 ≤ off → off < q.2.2 → ∃ v, LoadHolds rd (σ q.1) off v) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkFinA next kret :=
  loads_complete fin_ker.1 hσ hg fin_ker.2 kS hW

/-- **The final section up to the checked value, completely.** -/
theorem vkFinA_complete (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ vkFinA, GoodS rd vkSt w σ s)
    (hW : ∀ q ∈ finPs, ∀ off, q.2.1 ≤ off → off < q.2.2 → ∃ v, LoadHolds rd (σ q.1) off v) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ vkFinA next kret :=
  vkFinA_completeS fin_st hσ hg hW

theorem vkE_eq : vkE = 3404 := by decide +kernel

/-- **The check and the return, completely**: the checked value the slot rounds' claim, and the
address of the slices' last run placed. -/
theorem vkFinTail_complete (hg : ∀ s ∈ vkFinTail, GoodS rd vkSt w σ s)
    (hchk : σ (.n (vkE + 5)) = σ (.n 714))
    (hA : (Atom.frameAddr (.n (vkE + 6)) (vRun (slP 715 15) 13)).Holds rd σ) :
    σ (.n (vkE + 7)) = σ (.n (vkE + 6)) ∧ σ (.n (vkE + 10)) = σ (.n 713) * gen ^ 64 ∧
      ∀ {next : Prop} {kret : List E → Prop}, kret [σ (.n (vkE + 7)), σ (.n (vkE + 10))] →
        Stmt.HoldsList C rd σ vkFinTail next kret := by
  have gA : ∀ a, Stmt.atom a ∈ vkFinTail → Good rd vkSt w σ a := fun a h ↦ hg (.atom a) h
  have p7 : σ (.n (vkE + 7)) = σ (.n (vkE + 6)) := gA (.copy (.n (vkE + 7)) (.n (vkE + 6))) (by simp [vkFinTail])
  have c8 : σ (.n (vkE + 8)) = word 27 0 := gA (.const (.n (vkE + 8)) (word 27 0)) (by simp [vkFinTail])
  have m9 := good_mul (by show 713 < vkE + 9 ∧ vkE + 8 < vkE + 9; rw [vkE_eq]; omega)
    (gA (.mul (.n (vkE + 9)) (.n 713) (.n (vkE + 8))) (by simp [vkFinTail]))
  have p10 : σ (.n (vkE + 10)) = σ (.n (vkE + 9)) :=
    gA (.copy (.n (vkE + 10)) (.n (vkE + 9))) (by simp [vkFinTail])
  have e10 : σ (.n (vkE + 10)) = σ (.n 713) * gen ^ 64 := by rw [p10, m9, c8, word_g64]
  refine ⟨p7, e10, fun {next kret} hk ↦ ?_⟩
  simp only [vkFinTail, addrT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
  exact ⟨by rw [hchk]; exact e_add_self _, hA, p7, c8, m9, p10, hk⟩

end
end LeanVM.Guest.Functions.VerifySub
