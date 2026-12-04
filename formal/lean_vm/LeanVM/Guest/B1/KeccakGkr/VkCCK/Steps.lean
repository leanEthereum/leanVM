/-
  LeanVM.Guest.B1.KeccakGkr.VkCCK.Steps

  `verify_keccak`'s steps: their cores, and what the kernel checks of them.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkChain
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.KeccakGkr.VkCA
public import LeanVM.Guest.B1.KeccakGkr.VkFirst
public import LeanVM.Guest.B1.KeccakGkr.EqTreeC
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts

/-!
# The steps' cores

`stepCore s b`: step `s` but its call (`stepT = stepCore ++ stepTailT`). `stepKer`: what the
kernel checks of it (the loads that are not stores, the residual loads' pointers), checked for the
twelve steps in one evaluation in `VkCDK.lean` (`step_ker`).
-/

/-!
# The first claim's record, completely

`loads_complete`: a block of atoms whose only residual atoms are loads, not stores, through
pointers whose words the memory holds, holds on an evaluated valuation.

`vkFirst_complete`: on `verify_keccak`'s evaluated valuation, the instance coordinates at `z_vals`,
the lane coordinates at `86`, the segment coordinate at `67`, the output lanes at `8` and the three
equality trees' levels in memory, the record's words are computed (the instance weights, the lanes'
pointer, the claim's value) and the section holds once its stores do.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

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
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {w : ℕ → E} {σ : Val}

/-- Where step `s` starts. -/
def stepB (s : ℕ) : ℕ :=
  [443, 484, 519, 553, 596, 637, 680, 713, 754, 792, 835, 876].getD s 0

/-- The capacity step `s` passes. -/
def stepCap (s : ℕ) : List ℕ :=
  if s = 0 then [148, 149, 150, 151, 152] else (List.range 5).map fun j ↦ stepB s - 6 + j

/-- The cursor step `s ≥ 1` passes. -/
def stepCur (s : ℕ) : ℕ := if s = 0 then 0 else stepB s - 1

/-- The value step `s ≥ 1` reads its claim's pointer from (`cb`: `claims·g^(22 (s - 1))`). -/
def stepCb (s : ℕ) : ℕ := if s ≤ 1 then 156 else stepB (s - 1) - 7

/-- The value step `s ≥ 1` reads the next claim's pointer from (`pn`: `claims·g^(22 s)`). -/
def stepPn (s : ℕ) : ℕ := if s = 0 then 0 else stepB s - 7

/-- Step `s` but its call. -/
def stepCore (s b : ℕ) : List Stmt :=
  [.atom (.load (.n b) (.n (val% «verify_keccak» "claims")) (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n (val% «verify_keccak» "pack_g")))] ⧺
  eqfLevel0T (.n (b + 1)) 0 (b + 2) ⧺ flipsT s (b + 6) ⧺
  iotaSegT s (b + 6) (b + 6 + flipSz s * (iotaUsed s).length) (b + 4) (b + 5)

/-- Where step `s`'s call starts. -/
def stepT0 (s b : ℕ) : ℕ := iotaSegEnd s (b + 6 + flipSz s * (iotaUsed s).length)

theorem stepT_split (s b : ℕ) (cap : List ℕ) (cur cb pn : ℕ) :
    stepT s b cap cur cb pn =
      stepCore s b ++ stepTailT s (stepT0 s b) cap cur cb pn (stepT0 s b - 1) := rfl

/-- The pointers the flips load through, and their ranges. -/
def flipPs (s b : ℕ) : List (V × ℕ × ℕ) :=
  if s = 0 then [(.n (val% «verify_keccak» "lane_tree"), 30, 31)]
  else (.n (val% «verify_keccak» "claims"), 22 * s + 5, 22 * s + 6) :: (List.range (iotaUsed s).length).map fun j ↦
    (.n (b + 6 + 2 * j), 0, 7)

/-- What the kernel checks of step `s`'s core. -/
def stepKer (s b : ℕ) : Prop :=
  noneIn [.load (.n b) (.n (val% «verify_keccak» "claims")) (22 * s + 2), .load (.n (b + 2)) (.n (b + 1)) 0] vkSt = true ∧
  (flipsT s (b + 6)).all isAtom = true ∧
  (resid (atomsL (flipsT s (b + 6)))).all (ldR (flipPs s b)) = true ∧
  noneIn (resid (atomsL (flipsT s (b + 6)))) vkSt = true ∧
  (iotaSegT s (b + 6) (b + 6 + flipSz s * (iotaUsed s).length) (b + 4) (b + 5)).all isAtom = true ∧
  resid (atomsL (iotaSegT s (b + 6) (b + 6 + flipSz s * (iotaUsed s).length) (b + 4) (b + 5)))
    = []

instance (s b : ℕ) : Decidable (stepKer s b) := by unfold stepKer; infer_instance

end
end LeanVM.Guest.B1.VerifySub
