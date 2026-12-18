module

public import LeanVM.Pcs.Zk.Hybrids
public import VCVio.EvalDist.Monad.Disagreement.Measure

/-!
# The Merkle-lazy world as a commitment stage and the rest

`lazyWorldWith` reads as `lazyHead` (the distinguisher's choice, the masks and the commitment,
which may be refused) followed by `lazyTail` (everything after). The two worlds of the refusals'
step (`total` false or true) share the head and differ in the tail only when the commitment is
refused (`lazyTail_eq`), so their outputs are within the probability of that refusal
(`refuseClose_of_head`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

section Split

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- **What the commitment stage leaves**: none if the layout is not admitted; otherwise the
distinguisher's choice and the commitment made, none if every attempt is refused. -/
abbrev HeadResult : Type := Option ((choice : ZeroKnowledgeChoice) × Option (LazyCommitted choice.n))

/-- **The commitment stage of the Merkle-lazy world**: the distinguisher's choice and, if the
layout is admitted, the masks and the Merkle-lazy commitment. -/
def lazyHead (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : M HeadResult := do
  let choice ← ops.lift distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← ops.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    let made ← lazyCommit ops (pick choice.n choice.data) choice.logInvRate masks
    pure (some ⟨choice, made⟩)
  else
    pure none

/-- **The rest of the Merkle-lazy world** after the commitment stage: false if the layout is not
admitted or no commitment is made, or, if `total`, the opening on the commitment that stands for
none. -/
def lazyTail (total : Bool) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) :
    HeadResult → M Bool
  | none => pure false
  | some ⟨choice, made⟩ =>
    match if total then some (made.getD (LazyCommitted.none choice.n)) else made with
    | none => pure false
    | some committed => do
      let (p, decide) ← ops.lift (choice.choosePoint committed.commitment)
      let value := multilinearEval (choice.data.toList.map ofK) p.toList
      let (proof, _) ← lazyProve ops (pick choice.n choice.data) choice.logInvRate committed p value
      ops.lift (decide proof)

/-- Every attempt of a commitment stage was refused. -/
def Refused : HeadResult → Prop
  | some ⟨_, none⟩ => True
  | _ => False

/-- **The tail does not depend on `total` unless the commitment is refused.** -/
theorem lazyTail_eq (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) {r : HeadResult}
    (h : ¬Refused r) : lazyTail ops false pick r = lazyTail ops true pick r := by
  rcases r with _ | ⟨choice, _ | committed⟩
  · rfl
  · exact absurd trivial h
  · rfl

/-- **The world is the commitment stage and the rest.** -/
theorem lazyWorldWith_eq [LawfulMonad M] (total : Bool)
    (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorldWith ops total pick distinguisher =
      lazyHead ops pick distinguisher >>= lazyTail ops total pick := by
  simp only [lazyWorldWith, lazyHead, bind_assoc]
  refine bind_congr fun choice ↦ ?_
  by_cases h : ZkValid choice.n choice.logInvRate
  · simp only [h, ite_true, bind_assoc, pure_bind]
    refine bind_congr fun masks ↦ ?_
    refine bind_congr fun made ↦ ?_
    rfl
  · simp [h, lazyTail]

end Split

/-! ## The run in the random-oracle model -/

/-- The commitment stage in the two-oracle random-oracle model, with the final states. -/
noncomputable def headRun (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp (HeadResult × RomSim × RomCache) :=
  (fun z ↦ (z.1.1, z.1.2, z.2)) <$>
    (((simulateQ (lazyImpl plainBase) (lazyHead lazyOps pick distinguisher)).run
      (Common.SimState.init Common.KState320.zero)).run ∅)

/-- The rest, run from the states the commitment stage left. -/
noncomputable def tailRun (total : Bool) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (z : HeadResult × RomSim × RomCache) : ProbComp Bool :=
  ((simulateQ (lazyImpl plainBase) (lazyTail lazyOps total pick z.1)).run' z.2.1).run' z.2.2

/-- **The Merkle-lazy world in the random-oracle model is the commitment stage and the rest.** -/
theorem lazyWorld_eq_head_tail (total : Bool) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorld total pick distinguisher = headRun pick distinguisher >>= tailRun total pick := by
  simp only [lazyWorld, lazyGame, runRom, lazyWorldWith_eq, simulateQ_bind, headRun, tailRun,
    StateT.run'_eq, StateT.run_bind, map_bind, bind_map_left]

/-- **The two worlds of the refusals' step are within the probability that the commitment is
refused**, both ways. -/
theorem refuseClose_of_head (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) {ε : ℝ≥0∞}
    (h : Pr{let z ← headRun pick distinguisher}[Refused z.1] ≤ ε) :
    Pr{let b ← lazyWorld false pick distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld true pick distinguisher}[b = true] + ε ∧
      Pr{let b ← lazyWorld true pick distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false pick distinguisher}[b = true] + ε := by
  have hz : ∀ total, ∀ z ∈ support (headRun pick distinguisher), ¬Refused z.1 →
      Pr{let b ← tailRun total pick z}[b = true] ≤
        Pr{let b ← tailRun (!total) pick z}[b = true] + 0 := by
    intro total z _ hz
    cases total
    · simp only [tailRun, lazyTail_eq lazyOps pick hz, Bool.not_false, add_zero, le_refl]
    · simp only [tailRun, lazyTail_eq lazyOps pick hz, Bool.not_true, add_zero, le_refl]
  refine ⟨?_, ?_⟩
  · rw [lazyWorld_eq_head_tail, lazyWorld_eq_head_tail]
    simpa using prEvent_bind_le_add_of_disagree (mx := headRun pick distinguisher)
      (my := tailRun false pick) (oc := tailRun true pick) (q := fun b ↦ b = true)
      (D := fun z ↦ Refused z.1) (ε₁ := ε) (ε₂ := 0) h (hz false)
  · rw [lazyWorld_eq_head_tail, lazyWorld_eq_head_tail]
    simpa using prEvent_bind_le_add_of_disagree (mx := headRun pick distinguisher)
      (my := tailRun true pick) (oc := tailRun false pick) (q := fun b ↦ b = true)
      (D := fun z ↦ Refused z.1) (ε₁ := ε) (ε₂ := 0) h (hz true)

end LeanPcs.Zk

end
