/-
  LeanVM.Guest.B1.KeccakGkr.VkCH

  `verify_keccak`'s final check and return, completely.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCCK
public import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.LitRef
import LeanVM.Facts.LayoutNumbers
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The final check and the return, completely

`vkFinA_complete`: on `verify_keccak`'s evaluated valuation, the words the section reads in memory
(`finPs`: the weights, `z_vals`, the slices, the last claim's record, the last opening record, the
slot point, the last claim's point, local point and lanes), every statement up to the checked value
holds (its residual atoms are reads, not stores, a kernel check); the values are then the
soundness's (`vkFinA_holds`). `vkFinTail_complete`: the check holding at the honest values and the
returned run's address placed, the tail holds and returns the address, the cursor `·g^64` and the
last state's challenge.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- The pointers the final section reads through, and their ranges. -/
def finPs : List (V × ℕ × ℕ) :=
  [(.n v% "weights", 0, lit% nVirtualCols), (.n v% "z_vals", 0, 4), (.n v% "slices", 0, 64),
    (.n v% "claims", 267, 286), (.n v% "opened", 3, 5), (.n v% "slot_z", 0, 6),
    (.n v% "last_seg", 0, 1), (.n v% "slice_point", 0, 6), (.n v% "kc_lanes", 0, 25)]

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

theorem lt_vkE : v% "slot_cursor" < vkE := by decide +kernel

/-- The tail's product, on a variable for `vkE`, which the elaborator would evaluate to compare the values' numbers. -/
private theorem finTail_mul {n : ℕ} (hn : v% "slot_cursor" < n)
    (hg : ∀ a, Stmt.atom a ∈ vkFinTail → Good rd vkSt w σ a)
    (hm : Stmt.atom (.mul (.n (n + 9)) (.n v% "slot_cursor") (.n (n + 8))) ∈ vkFinTail) :
    σ (.n (n + 9)) = σ (.n v% "slot_cursor") * σ (.n (n + 8)) :=
  good_mul ⟨show v% "slot_cursor" < n + 9 by omega, Nat.lt_succ_self _⟩ (hg _ hm)

/-- **The check and the return, completely**: the checked value the slot rounds' claim, and the
address of the slices' last run placed, the last state's challenge copied. -/
theorem vkFinTail_complete (hg : ∀ s ∈ vkFinTail, GoodS rd vkSt w σ s)
    (hchk : σ (.n (vkE + 5)) = σ (.n v% "final_claim"))
    (hA : (Atom.frameAddr (.n (vkE + 6)) (vRun (slP v% "slice" 15) 13)).Holds rd σ) :
    σ (.n (vkE + 7)) = σ (.n (vkE + 6)) ∧ σ (.n (vkE + 10)) = σ (.n v% "slot_cursor") * gen ^ 64 ∧
      σ (.n (vkE + 11)) = σ (.n (slP v% "slice" 15 + 15)) ∧
      ∀ {next : Prop} {kret : List E → Prop},
        kret [σ (.n (vkE + 7)), σ (.n (vkE + 10)), σ (.n (vkE + 11))] →
        Stmt.HoldsList C rd σ vkFinTail next kret := by
  have gA : ∀ a, Stmt.atom a ∈ vkFinTail → Good rd vkSt w σ a := fun a h ↦ hg (.atom a) h
  have p7 : σ (.n (vkE + 7)) = σ (.n (vkE + 6)) := gA (.copy (.n (vkE + 7)) (.n (vkE + 6))) (by simp [vkFinTail])
  have c8 : σ (.n (vkE + 8)) = word 27 0 := gA (.const (.n (vkE + 8)) (word 27 0)) (by simp [vkFinTail])
  have m9 : σ (.n (vkE + 9)) = σ (.n v% "slot_cursor") * σ (.n (vkE + 8)) :=
    finTail_mul lt_vkE gA (by simp [vkFinTail])
  have p10 : σ (.n (vkE + 10)) = σ (.n (vkE + 9)) :=
    gA (.copy (.n (vkE + 10)) (.n (vkE + 9))) (by simp [vkFinTail])
  have e10 : σ (.n (vkE + 10)) = σ (.n v% "slot_cursor") * gen ^ 64 := by rw [p10, m9, c8, word_g64]
  have p11 : σ (.n (vkE + 11)) = σ (.n (slP v% "slice" 15 + 15)) :=
    gA (.copy (.n (vkE + 11)) (.n (slP v% "slice" 15 + 15))) (by simp [vkFinTail])
  refine ⟨p7, e10, p11, fun {next kret} hk ↦ ?_⟩
  simp only [vkFinTail, addrT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil]
  exact ⟨by rw [hchk]; exact e_add_self _, hA, p7, c8, m9, p10, p11, hk⟩

end
end LeanVM.Guest.B1.VerifySub
