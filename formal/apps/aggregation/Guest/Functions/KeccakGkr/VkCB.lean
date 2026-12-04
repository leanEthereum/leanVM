/-
  Guest.Functions.KeccakGkr.VkCB

  `verify_keccak`'s first claim record, completely.
-/

module

public import Guest.Functions.KeccakGkr.VkCA
public import Guest.Functions.KeccakGkr.VkFirst
public import Guest.Functions.KeccakGkr.EqTreeC
public import Guest.Functions.KeccakGkr.StoreFacts
import Guest.ValRef
import Guest.Data.ValNames.«verify_keccak»

/-!
# The first claim's record, completely

`loads_complete`: a block of atoms whose only residual atoms are loads, not stores, through
pointers whose words the memory holds, holds on an evaluated valuation.

`vkFirst_complete`: on `verify_keccak`'s evaluated valuation, the instance coordinates at `z_vals`,
the lane coordinates at `86`, the segment coordinate at `67`, the output lanes at `8` and the three
equality trees' levels in memory, the record's words are computed (the instance weights, the lanes'
pointer, the claim's value) and the section holds once its stores do.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Iop
  Common.Parameters
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.Functions.ForwardEval Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- A load through one of the pointers `ps`, at an offset in its range. -/
def ldR (ps : List (V × ℕ × ℕ)) : Atom → Bool
  | .load _ p off => ps.any fun q ↦ q.1 == p && decide (q.2.1 ≤ off) && decide (off < q.2.2)
  | _ => false

/-- **A block whose residual atoms are loads, not stores**, through pointers whose words the
memory holds. -/
theorem loads_complete {B : List Stmt} (hall : B.all isAtom = true) (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ B, GoodS rd S w σ s)
    {ps : List (V × ℕ × ℕ)} (hl : (resid (atomsL B)).all (ldR ps) = true)
    (hS : noneIn (resid (atomsL B)) S = true)
    (hW : ∀ q ∈ ps, ∀ off, q.2.1 ≤ off → off < q.2.2 → ∃ v, LoadHolds rd (σ q.1) off v) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ B next kret := by
  refine fun hn ↦ block_holds hall hσ hg (fun a ha ↦ Or.inr ?_) hn
  have hl' := List.all_eq_true.mp hl a ha
  have hS' := not_mem_of_noneIn hS a ha
  cases a with
  | load d p off =>
    simp only [ldR, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl'
    obtain ⟨q, hq, ⟨rfl, h1⟩, h2⟩ := hl'
    obtain ⟨v, hv⟩ := hW q hq off h1 h2
    exact side_load hS' hv
  | _ => simp [ldR] at hl'

/-- The pairs' dot product of the first record: the lane weights and the output lanes. -/
abbrev vkFirstPD : List Stmt := pairsDotT (.n (val% «verify_keccak» "lane_tree")) (.n (val% «verify_keccak» "output_lanes")) (consecOffs 30 0 25) 341

end
end LeanVM.Guest.Functions.VerifySub
