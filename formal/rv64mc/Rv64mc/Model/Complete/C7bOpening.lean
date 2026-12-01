module

public import Rv64mc.Model.Complete.C7bLevels

/-!
# Completeness, track C: the stacked opening (step 7b)

`stackedOpeningComp : StackedOpeningCompGoal`: `verify_stacked_opening` returns wherever the
statement's `verifyStackedOpening` runs, from the stack's root (`StackRoots`), on claims both ways
(`StackClaimComp`). `derive_config` is the statement's ladder (`deriveConfigRust_eq`), the level
loop is `CompRoots.whirLevels`, and the Rust-only failure points are the target's `dot` (as many
scales as values) and the basis closure, which returns at every point of the stack's variables:
each claim's weight returns there (`StackClaimComp`), and its `dot` has as many scales as weights.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_whir` returns wherever `verifyWhir` runs**, the stack's root `d` the only one read,
with a basis that agrees with the statement's wherever it returns and returns at every point of
the stack's variables. -/
theorem CompRoots.verifyWhir (hcommit : CommitGoal) (logN logInvRate : ℕ) (target : E)
    (d : Digest) {basis : List E → Option E} {evaluateBasis : List E → E}
    (hb : ∀ x v, x.length = logN → basis x = some v → v = evaluateBasis x)
    (hbc : ∀ x : List E, x.length = logN → (basis x).isSome) :
    CompRoots (StackRoots logN logInvRate d)
      (verifyWhirRust logN logInvRate target (digestBits d) basis)
      (verifyWhir logN logInvRate target evaluateBasis) := by
  unfold verifyWhirRust LeanVM.Protocol.Verifier.verifyWhir
  rw [deriveConfigRust_eq]
  cases hl : Whir.ladder logN logInvRate with
  | none => exact Comp.toRoots (Comp.fail_left _)
  | some ls =>
    have hf := ladder_facts hl
    refine CompRoots.ofOption_bind rfl ?_
    have hz : (configOf ls).folds.zip (configOf ls).logInvRates =
        ls.map fun l ↦ (l.fold, l.logInvRate) := by
      simp only [configOf, List.zip_map']
    have h6 : (ls.head?.map (·.fold)).getD 0 = 6 := by rw [hf.2.2.1]; rfl
    show CompRoots _ _ (LeanVM.Protocol.Verifier.whirLevels logN ((ls.head?.map (·.fold)).getD 0)
      evaluateBasis 0 ls ⟨target, [], []⟩)
    rw [hz, h6]
    refine CompRoots.weaken ?_ (CompRoots.whirLevels hcommit logN ls hf (ladder_foldsFit hl) hb hbc
      ls 0 _ _ d rfl rfl rfl List.Forall₂.nil rfl (by simp))
    intro roots hroots l hlm
    rw [hroots ls hl l hlm]
    refine ⟨rfl, ?_⟩
    simp [levelShape, levelOpenShape]

private theorem powersFrom_length (acc base : E) : ∀ n, (powersFrom acc base n).length = n
  | 0 => rfl
  | n + 1 => by simp [powersFrom, powersFrom_length _ base n]

/-- Every claim's weight returns at a point of the stack's variables, the statement's. -/
private theorem mapM_evaluate {stackLog : ℕ} {x : List E} (hx : x.length = stackLog) :
    ∀ {claims : List (StackWeightRust × E)} {claims' : List StackClaim},
    List.Forall₂ (StackClaimComp stackLog) claims claims' →
      claims.mapM (fun c ↦ c.1.evaluate x) = some (claims'.map fun c ↦ c.1 x)
  | [], [], .nil => rfl
  | c :: cs, c' :: cs', .cons hc hcs => by
    rw [List.mapM_cons, hc.2 x hx, mapM_evaluate hx hcs]
    rfl

/-- **Step 7b: the stacked opening returns wherever the statement's does.** -/
theorem stackedOpeningComp : StackedOpeningCompGoal := by
  intro hcommit stackLog logInvRate d claims claims' _ _ _ _ hc
  have hlen := hc.length_eq
  have hrel : List.Forall₂ (StackClaimRel stackLog) claims claims' := hc.imp fun _ _ h ↦ h.1
  unfold verifyStackedOpeningRust LeanVM.Protocol.Verifier.verifyStackedOpening
  rw [hlen]
  refine CompRoots.bindE (Comp.require_iff Iff.rfl) (Sim.require _) (NoCommit.require _) fun _ ↦ ?_
  refine CompRoots.bindE Comp.sample Sim.sample NoCommit.sampleChallenge fun lam ↦ ?_
  have hp : (powersM (limbs lam) claims'.length).map ofLimbsW = powers lam claims'.length := by
    rw [powersM_eq, List.map_map]
    simp [Function.comp_def, ofLimbsW_limbs]
  rw [hp]
  have hv : claims.map (·.2) = claims'.map (·.2) := by
    clear hlen hp hc
    induction hrel with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, List.map_cons, h.1, ih]
  have hpl : (powers lam claims'.length).length = claims'.length := powersFrom_length _ _ _
  refine CompRoots.ofOption_bind (dotRust_eq (by rw [hpl, List.length_map, hlen])) ?_
  rw [hv]
  refine CompRoots.verifyWhir hcommit stackLog logInvRate _ d (fun x v hx h ↦ ?_) fun x hx ↦ ?_
  · simp only [Option.bind_eq_bind, mapM_evaluate hx hc, Option.bind_some] at h
    rw [dotRust_some h]
  · simp only [Option.bind_eq_bind, mapM_evaluate hx hc, Option.bind_some]
    rw [dotRust_eq (by rw [hpl, List.length_map])]
    rfl

end

/-- info: 'Rv64mc.Model.CompRoots.verifyWhir' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CompRoots.verifyWhir

/-- info: 'Rv64mc.Model.stackedOpeningComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stackedOpeningComp

end Rv64mc.Model
