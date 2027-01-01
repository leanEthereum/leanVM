/-
  LeanVM.Guest.B1.KeccakGkr.VkCCK

  `verify_keccak`'s steps: their cores, and what the kernel checks of them.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCSpec
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.KeccakGkr.StoreFacts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# Stores and the steps' cores

* `loads_complete`: a block of atoms whose only residual atoms are loads, not stores, through
  pointers whose words the memory holds, holds on an evaluated valuation.
* `stepCore s b`: step `s ≥ 1` but its call (`stepT = stepCore ++ stepTailT`); `stepCore0`: the
  first step's flips and `ι` term. `stepKer`, `stepKer0`: what the kernel checks of them (the loads
  that are not stores, the residual loads' pointers).
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-! ## Stores -/

/-! ## Blocks of loads -/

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

/-! ## The steps -/

/-- Step `s ≥ 1` but its call. -/
def stepCore (s b : ℕ) : List Stmt :=
  [.atom (.load (.n b) (.n v% "claims") (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n v% "pack_g"))] ⧺
  eqfLevel0T (.n (b + 1)) 0 (b + 2) ⧺ flipsT s (b + 6) ⧺
  iotaSegT s (b + 6) (flipsEnd s (b + 6)) (b + 4) (b + 5)

/-- Where step `s ≥ 1`'s call starts. -/
def stepTI (s b : ℕ) : ℕ := iotaSegEnd s (flipsEnd s (b + 6))

theorem stepT_split (s b tok cur cb pn : ℕ) :
    stepT s b tok cur cb pn = stepCore s b ++ stepTailT s (stepTI s b) tok cur cb pn (stepTI s b - 1) :=
  rfl

/-- The first step but its address and call: the flips and the `ι` term on the first claim's
segment weights. -/
def stepCore0 : List Stmt := flipsT 0 v% "flips" ⧺ iotaSegT 0 v% "flips" (flipsEnd 0 v% "flips") v% "seg_w[0]"
    v% "seg_w[1]"

theorem stepT0_split :
    stepT0 = stepCore0 ++ ([addrT step0I (vRun v% "seg_run" 12)] ⧺ stepTailT 0 (step0I + 1) step0I 0 0 0 (step0I - 1))
        :=
  by simp only [stepT0, stepCore0, List.append_assoc]

/-- The pointers the flips load through, and their ranges: the output words' weights for the first
claim, a later claim's record and its flips. -/
def flipPs (s b : ℕ) : List (V × ℕ × ℕ) :=
  if s = 0 then [(.n v% "weights", 0, keccakOutputWords)]
  else (.n v% "claims", 22 * s + 5, 22 * s + 6) :: (List.range (iotaUsed s).length).map fun j ↦
    (.n (b + 6 + 2 * j), 0, 7)

/-- What the kernel checks of step `s ≥ 1`'s core. -/
def stepKer (s b : ℕ) : Prop :=
  noneIn [.load (.n b) (.n v% "claims") (22 * s + 2), .load (.n (b + 2)) (.n (b + 1)) 0] vkSt = true ∧
  (flipsT s (b + 6)).all isAtom = true ∧
  (resid (atomsL (flipsT s (b + 6)))).all (ldR (flipPs s b)) = true ∧
  noneIn (resid (atomsL (flipsT s (b + 6)))) vkSt = true ∧
  (iotaSegT s (b + 6) (flipsEnd s (b + 6)) (b + 4) (b + 5)).all isAtom = true ∧
  resid (atomsL (iotaSegT s (b + 6) (flipsEnd s (b + 6)) (b + 4) (b + 5))) = []

instance (s b : ℕ) : Decidable (stepKer s b) := by unfold stepKer; infer_instance

/-- What the kernel checks of the first step's core. -/
def stepKer0 : Prop :=
  (flipsT 0 v% "flips").all isAtom = true ∧
  (resid (atomsL (flipsT 0 v% "flips"))).all (ldR (flipPs 0 v% "flips")) = true ∧
  noneIn (resid (atomsL (flipsT 0 v% "flips"))) vkSt = true ∧
  (iotaSegT 0 v% "flips" (flipsEnd 0 v% "flips") v% "seg_w[0]" v% "seg_w[1]").all isAtom = true ∧
  resid (atomsL (iotaSegT 0 v% "flips" (flipsEnd 0 v% "flips") v% "seg_w[0]" v% "seg_w[1]")) = []

instance : Decidable stepKer0 := by unfold stepKer0; infer_instance

theorem step_ker0 : stepKer0 := by decide +kernel

theorem step_ker : ∀ s, 1 ≤ s → s < 12 → stepKer s (stepB s) := by decide +kernel

end
end LeanVM.Guest.B1.VerifySub
