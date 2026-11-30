/-
  Snark.EndToEnd.Sound.Runs

  Facts about runs of the compiled verifier the knowledge statement reads: the extracted history
  of an accepted run as a return of the program with well-shaped commitments, and the shape of the
  first phases' runs.
-/

module

public import Snark.Verifier.Claims
import Pcs.FiatShamir.Compile.SpecRules.CommitStack
public import Snark.FiatShamir.Compile.Rom.History
public import CompPoly.Univariate.Basic
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost

/-!
# Runs of the compiled verifier

* `xrun_after`: the extracted history of a compiled run that returns `a` is a history of the
  program that returns `a`, and every commitment in it holds a well-shaped word;
  `after_extractedHistory`: hence for an accepted proof.
* `readSizes_ne_ret`: the announced sizes are read (the stack's root's runs are
  `commitStack_after_ret`, `Pcs/FiatShamir/Compile/SpecRules/CommitStack.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

/-! ## The extracted history of an accepted run -/

section XRun

variable (H : Bytes → Option Digest) (F : KeccakState → Option KeccakState)

/-- **The extracted history of a compiled run is a run of the program**: it extends the
starting history by a history along which the program returns the run's value, and every
commitment in it holds a well-shaped word. -/
theorem xrun_after {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α} {s' :
        VerifierProgramState} {hist : List Ev},
      xrun H F p s h = some (a, s', hist) →
        ∃ l, hist = h ++ l ∧ p.after l = some (.ret a) ∧
          ∀ ht w W, Ev.commit ht w W ∈ l → WellShaped w W
  | .ret a, s, h, _, _, _, hr => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -, rfl⟩ := hr
    exact ⟨[], by simp, rfl, by simp⟩
  | .fail, s, h, _, _, _, hr => by simp [xrun] at hr
  | .read k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
      refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
      intro ht w W hm
      simp only [List.mem_cons, reduceCtorEq, false_or] at hm
      exact hw _ _ _ hm
    · simp at hr
  | .sample k, s, h, _, _, _, hr => by
    simp only [xrun, Option.bind_eq_some_iff] at hr
    obtain ⟨_, _, hr⟩ := hr
    obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
    refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
    intro ht w W hm
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm
    exact hw _ _ _ hm
  | .grind bits k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, hr⟩ := hr
      split at hr
      · obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
        refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
        intro ht w W hm
        simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact hw _ _ _ hm
      · simp at hr
    · simp at hr
  | .commit height width k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · simp only [Option.bind_eq_some_iff] at hr
      obtain ⟨_, _, _, _, hr⟩ := hr
      obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
      refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
      intro ht w W hm
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Ev.commit.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        exact wellShaped_extract _ _ _ _
      · exact hw _ _ _ hm
    · simp at hr
  | .query i ps k, s, h, _, _, _, hr => by
    simp only [xrun] at hr
    split at hr
    · split at hr
      · obtain ⟨l, rfl, hl, hw⟩ := xrun_after _ _ _ hr
        refine ⟨_ :: l, List.append_assoc _ _ _, by simpa [VerifierProgram.after] using hl, ?_⟩
        intro ht w W hm
        simp only [List.mem_cons, reduceCtorEq, false_or] at hm
        exact hw _ _ _ hm
      · simp at hr
    · simp at hr

/-- **An accepted proof's extracted history is an accepting history of the program**, whose
commitments hold well-shaped words. -/
theorem after_extractedHistory {σ : Seed} {P : VerifierProgram Bool} {π : Proof}
    (hv : Rom.verify H F σ P π = some true) :
    P.after (extractedHistory H F σ P π) = some (.ret true) ∧
      ∀ ht w W, Ev.commit ht w W ∈ extractedHistory H F σ P π → WellShaped w W := by
  obtain ⟨seed, s, -, hx⟩ := xrun_of_verify hv
  obtain ⟨l, hl, ha, hw⟩ := xrun_after H F P _ [] hx
  simp only [List.nil_append] at hl
  rw [hl]
  exact ⟨ha, hw⟩

end XRun

/-! ## The first phases' runs -/

/-- The announced sizes are read: `readAnnouncedSizes` does not return without an event. -/
theorem readSizes_ne_ret (bytecode : List K) (a : Layout × ℕ) : readAnnouncedSizes bytecode ≠ .ret
    a := by
  intro h
  obtain ⟨x, hx, -⟩ := bind_eq_ret_iff h
  rw [show 2 + tables.length = 7 + 1 from rfl] at hx
  simp [VerifierProgram.readScalars, VerifierProgram.readScalar, VerifierProgram.bind] at hx

end
end LeanVM.Protocol.EndToEnd.Sound
