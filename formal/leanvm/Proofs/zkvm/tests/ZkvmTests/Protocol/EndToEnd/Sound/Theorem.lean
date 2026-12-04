import Zkvm.EndToEnd.Sound.Moves
import Zkvm.Verifier.Claims
import Zkvm.EndToEnd.Sound.Returns
import Zkvm.EndToEnd.Sound.Statements
import Zkvm.FiatShamir.WithHash

-- tests/LeanVMTests/Protocol/EndToEnd/Sound/Moves.lean
section

/-!
# The prover moves' tests

* **Statement locks** of `grindBits_le_of_reachable`, `grindThenSample_leanVmProgram` and
  `moves_ringSwitch`.
* **The trust audit**: `grindBits_le_of_reachable` and `grindThenSample_leanVmProgram` depend on
  `propext`, `Classical.choice` and `Quot.sound` only.
* **What is load-bearing.** The bound on the bits is the predicate's: a proof of work of `65` bits
  is not allowed at `64`, while WHIR's query grind is; a proof of work must be followed by a
  challenge (one ending a program whose follower is unconstrained is not); a commitment is not
  allowed where commitments are excluded.
-/

namespace LeanVMTests.Protocol.EndToEnd.Sound.Moves

open LeanVM.Parameters Pcs.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Iop
  LeanVM.Protocol.Verifier Pcs.Verifier Common Common.Parameters
open LeanVM.Protocol.EndToEnd.Sound
open Pcs.Whir.Sound (G64 Moves MovesOK moves_ringSwitch)
open Pcs (eBatchOf)

/-! ## Statement locks -/

example (bytecode : List K) (publicInput : Digest256) {h : List Ev}
    (hh : (leanVmVerifierProgram bytecode publicInput).Reachable h) : grindBits h ≤ 64 :=
  grindBits_le_of_reachable bytecode publicInput hh

example (bytecode : List K) (publicInput : Digest256) :
    GrindThenSample (leanVmVerifierProgram bytecode publicInput) :=
  grindThenSample_leanVmProgram bytecode publicInput

example (point s : List E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ringSwitch point s) :=
  moves_ringSwitch point s

/-! ## The trust audit -/

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.grindBits_le_of_reachable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grindBits_le_of_reachable

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.grindThenSample_leanVmProgram' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms grindThenSample_leanVmProgram

/-! ## What is load-bearing -/

/-- A proof of work of `65` bits is not allowed at `64`. -/
example : ¬ MovesOK G64 True (VerifierProgram.grindProofOfWork 65) := fun h ↦ absurd h.1 (by decide)

/-- WHIR's query proof of work is allowed at `64`. -/
example : MovesOK G64 True (VerifierProgram.grindProofOfWork Whir.queryGrindingBits) :=
  Moves.grindP fun _ ↦ by decide

/-- A proof of work ending a program whose returns admit no follower is not followed by a
challenge. -/
example : ¬ Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (VerifierProgram.grindProofOfWork 3) :=
  fun h ↦ h.2.1

/-- A commitment is not allowed where commitments are excluded. -/
example : ¬ MovesOK (fun _ ↦ False) False (VerifierProgram.readCommitment 1 1) := fun h ↦ h.1

/-- The stack's root is a commitment: `commitStack` is not commitment-free on an admissible
stack. -/
example : ¬ MovesOK (fun _ ↦ False) False (commitStack 28 1) := by
  intro h
  obtain ⟨level, rest, hd⟩ : ∃ level rest, Whir.ladder 28 1 = some (level :: rest) := by
    cases hd : Whir.ladder 28 1 with
    | none => exact absurd hd (by decide)
    | some l =>
      cases l with
      | nil => exact absurd hd (by decide)
      | cons level rest => exact ⟨level, rest, rfl⟩
  unfold commitStack at h
  rw [hd] at h
  exact h.1

end LeanVMTests.Protocol.EndToEnd.Sound.Moves

end

-- tests/LeanVMTests/Protocol/EndToEnd/Sound/Returns.lean
section

/-!
# The return invariant's tests

* **Statement locks** of the bounds on the claims the bus and table phases and the public-input
  phase return.
* **The trust audit**: the bounds depend on `propext`, `Classical.choice` and `Quot.sound` only.
* **What is load-bearing**: the predicate constrains the returns (a program returning `3` does not
  return at most `2`), and a rejecting program satisfies every predicate.
-/

namespace LeanVMTests.Protocol.EndToEnd.Sound.Returns

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Iop Common Common.Parameters
open LeanVM.Protocol.EndToEnd.Sound

/-! ## Statement locks -/

example (layout : LeanVM.Protocol.Verifier.Layout) :
    RetOK (fun claims : List LeanVM.Protocol.Verifier.ColumnClaim ↦ claims.length ≤ 157)
      ((LeanVM.Protocol.Verifier.verifyBusBalance LeanVM.Protocol.Verifier.computedBytecodeValue layout).bind
        (LeanVM.Protocol.Verifier.tablePhaseClaims layout)) :=
  retOK_busTable _ layout

example (layout : LeanVM.Protocol.Verifier.Layout) (publicInput : Digest256) :
    RetOK (fun claims : List LeanVM.Protocol.Verifier.ColumnClaim ↦ claims.length ≤ 2)
      (LeanVM.Protocol.Verifier.publicInputPhase layout publicInput) :=
  retOK_publicInputPhase layout publicInput

/-! ## The trust audit -/

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.retOK_busTable' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retOK_busTable

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.retOK_publicInputPhase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retOK_publicInputPhase

/-! ## What is load-bearing -/

/-- The predicate constrains the returns: `3` is not at most `2`. -/
example : ¬ RetOK (fun n : ℕ ↦ n ≤ 2) (VerifierProgram.ret 3) := by
  intro h
  have := h [] 3 rfl
  omega

/-- The bound is on the returns, not the reads: `readN 4` returns four scalars, not three. -/
example : ¬ RetOK (fun xs : List E ↦ xs.length ≤ 3) (VerifierProgram.readScalars 4) := by
  intro h
  have := h ([0, 0, 0, 0].map Ev.read) [0, 0, 0, 0] rfl
  simp at this

/-- A rejecting program returns nothing, so it satisfies even the false predicate. -/
example : RetOK (fun _ : ℕ ↦ False) VerifierProgram.fail := RetOK.fail

end LeanVMTests.Protocol.EndToEnd.Sound.Returns

end

-- tests/ZkvmTests/Protocol/EndToEnd/Sound/Theorem.lean
section

/-!
# The end-to-end knowledge soundness's tests

* **Statement locks** of the whole program's specification, leanVM's composed polynomial IOP (its
  program is the verifier's reduction, and it is knowledge sound with no hypothesis beyond the
  sizes'), the knowledge statement and the execution statement for an adversary that
  chooses the statement, the numeric bound, and the facts that make the statement a family (roots
  are prefix-free; the bytecode and the digest name the program and the public input). The
  stacked opening enters as the interface `O : OpeningIface`, the statement's contract
  `Pcs.StackedOpeningSoundWith` with its threshold, list bound and extractor.
* **The trust audit**: the theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.
* **What is load-bearing.** The error arithmetic: `8/|E|` is within `2^-125`, `9/|E|` is not.
-/

namespace LeanVMTests.Protocol.EndToEnd.Sound.Theorem

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Common
  Common.Parameters
open LeanVM.Protocol.Compile _root_.Pcs Snark Snark.Rom LeanVM.Protocol.Verifier Common.Grinding
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open Common.KeccakHash
open LeanVM (publicInputDigest)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Statement locks -/

noncomputable example (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput) :
    Spec (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) (fun _ ↦ False)
      (fun b h ↦ b = false ∨ stmtG O prog input h) ((2 : ℝ≥0∞)⁻¹ ^ 125) 0 0 :=
  leanVmSpec O prog input (bytecodeWords prog)

example (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) {ρ : ℕ}
    (hs : s.Admissible prog) (hadm : Pcs.Parameters.Whir.Admissible (μs prog s) ρ) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Refuting
      Pcs.Verifier.maxStackedClaims (μs prog s) (validOf prog input s) ((2 : ℝ≥0∞)⁻¹ ^ 125)
      ((2 : ℝ≥0∞)⁻¹ ^ 125)
      (Pcs.eBatchOf Pcs.Verifier.maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :=
  leanVmLsi_refuting prog input s O hs hadm

example (layout : Layout) (pd : Digest256) :
    leanVmReduce computedBytecodeValue layout pd = (leanVmLsi layout pd).prog () :=
  leanVmReduce_eq layout pd

example (O : OpeningIface) (A : OracleComp KeccakCalls (Statement × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam leanVmSeeds anyProgram)}[z.1.2 = true ∧
      ¬ Extracted O z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2] ≤
      ((QA + 13708 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13708)) :=
  leanVm_knowledge O A QA hA

example (O : OpeningIface) (A : OracleComp KeccakCalls (Statement × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam leanVmSeeds anyProgram)}[z.1.2 = true ∧
      ¬ ∃ (s : Sizes) (q : Column (leanIsaμ z.1.1.1.1 s)),
        extractStack O z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2 =
          some (⟨s, q⟩ : Σ s : Sizes, Column (leanIsaμ z.1.1.1.1 s)) ∧
        ∃ t, AssignmentRepresents (witnessOf z.1.1.1.1 s q) t ∧
          ValidExecution z.1.1.1.1 z.1.1.1.2 t] ≤
      ((QA + 13708 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13708)) :=
  leanVm_execution O A QA hA

example (QA : ℕ) (hQ : QA ≤ 2 ^ 64) :
    ((QA + 13708 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + failBound leanVmSeeds (QA + 13708)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 60 :=
  leanVm_bound_le hQ

/-- The verifier of a statement and a proof is the deployed verifier of that statement. -/
example (z : Statement × Proof) :
    verifierFam leanVmSeeds anyProgram z =
      verifierComp (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2 :=
  verifierFam_leanVm z

example {x x' : Statement} {h : List Ev} (hx : stmtHistory x <+: h)
    (hx' : stmtHistory x' <+: h) : x = x' :=
  stmt_eq_of_prefix hx hx'

example : Function.Injective bytecodeWords := bytecodeWords_injective

example : Function.Injective publicInputDigest :=
  LeanVM.Protocol.EndToEnd.Complete.publicDigest_injective

/-! ## The trust audit -/

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVmLsi_refuting' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVmLsi_refuting

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVm_knowledge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVm_knowledge

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVm_execution' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVm_execution

/--
info: 'LeanVM.Protocol.EndToEnd.Sound.leanVm_bound_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leanVm_bound_le

/-! ## What is load-bearing -/

/-- `8` over `|E|` is within `2^-125`. -/
example : ((8 : ℕ) : ℝ≥0∞) / Fintype.card E ≤ εmsg := le_εmsg rfl le_rfl

/-- `9` over `|E|` is not. -/
example : ¬ ((9 : ℕ) : ℝ≥0∞) / Fintype.card E ≤ εmsg := by
  rw [not_le]
  calc εmsg = ((8 : ℕ) : ℝ≥0∞) / Fintype.card E := by
        rw [Common.Parameters.card_E, εmsg, securityBits, inv_pow_eq_div 125 128 (by norm_num)]
        norm_num
    _ < ((9 : ℕ) : ℝ≥0∞) / Fintype.card E :=
        ENNReal.div_lt_div_right (by simp) (by simp) (by norm_num)

end LeanVMTests.Protocol.EndToEnd.Sound.Theorem

end
