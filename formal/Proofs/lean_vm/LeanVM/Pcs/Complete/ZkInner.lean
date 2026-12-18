module

public import LeanVM.Pcs.Complete.ZkExperiment
import Common.QueryCost

/-!
# After the choice: the statement's event, a refusal, or a failed grind

`zk_inner_le`: from any edges of the lazy permutation, after the adversary's choice on an admitted
layout, the event of `LeanPcs.ZkCompleteness` (the point hides the data, and yet no opening is
accepted with the data's value) has at most the probability of a refusal (`zkInnerR`) plus that
of the honest side saying false on the ticket (`zkInnerC`). The three computations share their
first parts; on every path the runs are the runs in `Id` at a function that agrees with the
final edges (`lazy_evalK`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The coins and returned values -/

/-- **Every list `draws` can return has as many entries as draws.** -/
theorem allOut_draws_length {A : Type} (draw : Rpm.Coins A) :
    ∀ count : ℕ, AllOut (fun l : List A ↦ l.length = count) (draws count draw)
  | 0 => by
    simp only [draws, List.replicate_zero, List.mapM_nil]
    exact AllOut.pure' rfl
  | count + 1 => by
    simp only [draws, List.replicate_succ, List.mapM_cons]
    refine AllOut.bind (P := fun _ ↦ True) (allOut_true draw) fun x _ ↦ ?_
    refine AllOut.bind (P := fun l : List A ↦ l.length = count)
      (allOut_draws_length draw count) fun xs hxs ↦ ?_
    exact AllOut.pure' (by simp [hxs])

/-- An event that holds of a returned value has probability one. -/
private theorem pr_lazy_pure_one {α : Type} (a : α) (E : Common.PermutationEdges KeccakState)
    (p : α → Prop) (h : p a) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
      (pure a : OracleComp Common.RandomPermutationOracles α)).run' E}[p y] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb ↦ ?_
  simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff] at hb
  rw [hb]
  exact h

/-- An event that fails of a returned value has probability zero. -/
private theorem pr_lazy_pure_zero {α : Type} (a : α) (E : Common.PermutationEdges KeccakState)
    (p : α → Prop) (h : ¬ p a) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
      (pure a : OracleComp Common.RandomPermutationOracles α)).run' E}[p y] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_
  simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure, support_pure,
    Set.mem_singleton_iff] at hb
  rw [hb]
  exact h

/-! ## Facts in `Id` -/

/-- **A commitment of the zero-knowledge layout holds the table of some masks**, and is the
commitment to it, on a valid shape, for every permutation in `Id`. -/
theorem zkCommit_table (π : KeccakState → Id KeccakState) {n logInvRate : ℕ}
    (hs : Shape.Valid ⟨n + 2, logInvRate⟩) (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))) (c : Committed ⟨n + 2, logInvRate⟩)
    (h : Prover.Zk.commit (M := Id) π logInvRate data masks = some c) :
    ∃ m, Prover.commit (M := Id) π ⟨n + 2, logInvRate⟩ (Zk.table data m) = some c ∧
      c.words = Zk.table data m := by
  obtain ⟨m, -, hc⟩ := zkCommit_some π logInvRate data masks c h
  obtain ⟨first, rest, hl, -⟩ := exists_ladder hs
  refine ⟨m, hc, ?_⟩
  have hc' := hc
  rw [commit_eq (shape := ⟨n + 2, logInvRate⟩) π hl] at hc'
  obtain rfl := Option.some.inj hc'
  rfl

/-- **The claim on a table at `Zk.point p` is the value of the data at `p`**, for data of at
least `2^5` words. -/
theorem claimAt_table {n logInvRate : ℕ} (hn : 5 ≤ n) (data : Vector K (2 ^ n))
    (m : Vector K (2 ^ (n + 2))) (c : Committed ⟨n + 2, logInvRate⟩)
    (hw : c.words = Zk.table data m) (p : Vector E n) :
    (c.claimAt (Zk.point p)).value = multilinearEval (data.toList.map ofK) p.toList := by
  change multilinearEval (c.words.toList.map ofK) (Zk.point p).toList = _
  rw [hw]
  exact multilinearEval_table hn data m p

/-! ## After the opening -/

section Cases

variable {n logInvRate : ℕ} (hs : Shape.Valid ⟨n + 2, logInvRate⟩) (data : Vector K (2 ^ n))
  (masks : List (Vector K (2 ^ (n + 2)))) (c : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
  (r : Option Proof × Hints) (E : Common.PermutationEdges KeccakState)

include hs in
/-- **With no opening, the honest side says false on the ticket**, on every path: `c` and `r`
being the commitment and the opening in `Id` at every function of later edges. -/
theorem zk_honest_false (hr : r.1 = none)
    (key : ∀ E5 : Common.PermutationEdges KeccakState, Ext E E5 →
      Prover.Zk.commit (M := Id) (gOf E5) logInvRate data masks = some c ∧
        proveLog (M := Id) (gOf E5) c (Zk.point p) proverFuel = r) :
    Pr{let z ← (simulateQ Common.lazyRandomPermutationOracles
        ((fun v ↦ ((⟨n + 2, logInvRate⟩ : Shape), v)) <$>
          honestM ⟨⟨n + 2, logInvRate⟩, c.words, Zk.point p, r.2⟩)).run' E}[
      z.1.Valid ∧ z.2 = false] = 1 := by
  rw [pr_lazy_map]
  refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb ↦ ?_
  simp only [StateT.run'_eq, support_map, Set.mem_image] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  have h5 := fwdOnly_ext (fwdOnly_simulate _) E z hz
  obtain ⟨hc, hp⟩ := key z.2 h5
  obtain ⟨m, hcm, hw⟩ := zkCommit_table (gOf z.2) hs data masks c hc
  have hv := lazy_evalK _ (gOf z.2) E z hz (gOf_agrees z.2)
  rw [evalK_honestV] at hv
  have hh := honestWith_proveLog (gOf z.2) hs (Zk.table data m) hcm (Zk.point p) proverFuel
  rw [hp, ← hw] at hh
  rw [← hv, hh, hr]
  exact ⟨hs, rfl⟩

include hs in
/-- **With an opening, the statement's event is a refusal**: the verifier's fold challenges are
made, and either one of level `0` lies in `K`, or the verifier accepts and the claim is the
value of the data at the point. -/
theorem zk_proof_le (hn : 5 ≤ n) (proof : Proof) (hr : r.1 = some proof)
    (key : ∀ E5 : Common.PermutationEdges KeccakState, Ext E E5 →
      Prover.Zk.commit (M := Id) (gOf E5) logInvRate data masks = some c ∧
        proveLog (M := Id) (gOf E5) c (Zk.point p) proverFuel = r) :
    Pr{let x ← (simulateQ Common.lazyRandomPermutationOracles
        (sTail c p (some proof) >>= fun acc ↦ pure (true, acc, decide
          ((c.claimAt (Zk.point p)).value = multilinearEval (data.toList.map ofK) p.toList)))).run'
        E}[x.1 = true ∧ ¬ (x.2.1 = true ∧ x.2.2 = true)] ≤
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles
        (rTail c p (some proof) >>= fun refused ↦ pure (true, refused))).run' E}[
        y.1 = true ∧ y.2 = true] := by
  simp only [sTail, rTail, bind_assoc]
  refine lazy_bind_le _ _ _ _ _ E fun r5 hr5 ↦ ?_
  have hext5 := fwdOnly_ext (fwdOnly_simulate _) E r5 hr5
  -- In `Id` at a function of later edges, the verifier makes its fold challenges on the table.
  have hfolds : ∀ E6 : Common.PermutationEdges KeccakState, Ext r5.2 E6 →
      ∃ m folds, c.words = Zk.table data m ∧
        verifyFoldsWith (M := Id) (gOf E6) ⟨n + 2, logInvRate⟩ c.commitment
          (c.claimAt (Zk.point p)) proof = some folds := by
    intro E6 h6
    obtain ⟨hc, hp⟩ := key E6 (hext5.trans h6)
    obtain ⟨m, hcm, hw⟩ := zkCommit_table (gOf E6) hs data masks c hc
    have hprove : Prover.prove (M := Id) (gOf E6) c (Zk.point p) proverFuel = some proof := by
      rw [← fst_proveLog]
      change (proveLog (M := Id) (gOf E6) c (Zk.point p) proverFuel).1 = some proof
      rw [hp]
      exact hr
    obtain ⟨folds, hf⟩ := verifyFoldsWith_prove (gOf E6) hs (Zk.table data m) hcm (Zk.point p)
      proverFuel hprove
    exact ⟨m, folds, hw, hf⟩
  have hv := lazy_evalK _ (gOf r5.2) E r5 hr5 (gOf_agrees r5.2)
  rw [evalK_verifyFoldsWith] at hv
  obtain ⟨-, folds, -, hf⟩ := hfolds r5.2 (Ext.refl _)
  rw [hf] at hv
  rw [← hv]
  dsimp only
  cases hok : foldsOk folds
  · -- A fold challenge of level `0` in `K`: a refusal.
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact le_of_le_of_eq (prEvent_le_one _) (pr_lazy_pure_one _ _ _ ⟨rfl, rfl⟩).symm
  · -- The verifier accepts on every path, and the claim is the data's value.
    simp only [↓reduceIte, bind_pure_comp]
    refine le_of_eq_of_le ?_ bot_le
    rw [pr_lazy_map]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_
    simp only [StateT.run'_eq, support_map, Set.mem_image] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    have h6 := fwdOnly_ext (fwdOnly_simulate _) r5.2 z hz
    obtain ⟨m, folds', hw, hf'⟩ := hfolds z.2 h6
    have hz1 := lazy_evalK _ (gOf z.2) r5.2 z hz (gOf_agrees z.2)
    rw [evalK_verifyWith] at hz1
    have hacc : verifyWith (M := Id) (gOf z.2) ⟨n + 2, logInvRate⟩ c.commitment
        (c.claimAt (Zk.point p)) proof = true := by
      change (verifyFoldsWith (M := Id) (gOf z.2) ⟨n + 2, logInvRate⟩ c.commitment
        (c.claimAt (Zk.point p)) proof).isSome = true
      rw [hf']
      rfl
    rw [← hz1, hacc, decide_eq_true (claimAt_table hn data m c hw p)]
    simp

end Cases

/-! ## The comparison -/

/-- **After the choice, the statement's event is a refusal or a false of the honest side**, on an
admitted layout, from edges and a budget below `2^254`. -/
theorem zk_inner_le {Q : ℕ} (choice : ZkCompletenessChoice)
    (hV : ZkValid choice.n choice.logInvRate) (rest : ℕ)
    (hnext : ∀ commitment, (choice.choosePoint commitment).QueryCostAtMost
      Rpm.permutationCallCost rest)
    (E1 : Common.PermutationEdges KeccakState) (hE1 : E1.length + rest ≤ Q) (hQ : Q < 2 ^ 254) :
    Pr{let x ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerS choice)).run' E1}[
        x.1 = true ∧ ¬ (x.2.1 = true ∧ x.2.2 = true)] ≤
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerR choice)).run' E1}[
        y.1 = true ∧ y.2 = true] +
      Pr{let z ← (simulateQ Common.lazyRandomPermutationOracles (zkInnerC choice)).run' E1}[
        z.1.Valid ∧ z.2 = false] := by
  have hn : 5 ≤ choice.n := by
    have h := hV.2
    unfold LeanPcs.Zk.minVariables at h
    omega
  unfold zkInnerS zkInnerR zkInnerC
  -- The masks: the coins leave the edges.
  refine lazy_bind_le_add _ _ _ _ _ _ _ E1 fun r1 hr1 ↦ ?_
  obtain ⟨hE, hlen⟩ := lazy_coins (allOut_draws_length (uniformTable (choice.n + 2)) zkAttempts)
    E1 r1 hr1
  rw [hE]
  -- The commitment.
  refine lazy_bind_le_add _ _ _ _ _ _ _ E1 fun r2 hr2 ↦ ?_
  have hq := qc_simulate (qc_zkCommit choice.logInvRate choice.data r1.1)
  rw [hlen] at hq
  obtain ⟨hext2, hlen2⟩ := ext_of_support hq E1 (by unfold zkAttempts; omega) r2 hr2
  rcases r2 with ⟨o, E2⟩
  dsimp only at hext2 hlen2
  rcases o with _ | c
  · -- No commitment: a refusal.
    exact le_add_of_le_left
      (le_of_le_of_eq (prEvent_le_one _) (pr_lazy_pure_one _ _ _ ⟨rfl, rfl⟩).symm)
  · dsimp only
    -- The adversary's point.
    refine lazy_bind_le_add _ _ _ _ _ _ _ E2 fun r3 hr3 ↦ ?_
    have hcp := (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hnext c.commitment)
    obtain ⟨hext3, -⟩ := ext_of_support hcp E2 (by unfold zkAttempts at hlen2; omega) r3 hr3
    by_cases hh : Zk.hides r3.1 = true
    · simp only [hh, ↓reduceIte]
      -- The opening.
      refine lazy_bind_le_add _ _ _ _ _ _ _ r3.2 fun r4 hr4 ↦ ?_
      have hext4 := fwdOnly_ext (fwdOnly_simulate _) r3.2 r4 hr4
      -- The runs in `Id` at a function that agrees with later edges `E5`.
      have key : ∀ E5 : Common.PermutationEdges KeccakState, Ext r4.2 E5 →
          Prover.Zk.commit (M := Id) (gOf E5) choice.logInvRate choice.data r1.1 = some c ∧
            proveLog (M := Id) (gOf E5) c (Zk.point r3.1) proverFuel = r4.1 := by
        intro E5 h5
        have hg4 : ∀ x y, Common.forwardLookup r4.2 x = some y → gOf E5 x = y :=
          fun x y h ↦ gOf_agrees E5 x y (h5 x y h)
        have hg2 : ∀ x y, Common.forwardLookup E2 x = some y → gOf E5 x = y :=
          fun x y h ↦ hg4 x y (hext4 x y (hext3 x y h))
        have hc := lazy_evalK _ (gOf E5) E1 (some c, E2) hr2 hg2
        have hp := lazy_evalK _ (gOf E5) r3.2 r4 hr4 hg4
        rw [evalK_zkCommit] at hc
        rw [evalK_proveLog] at hp
        exact ⟨hc, hp⟩
      rcases hproof : r4.1.1 with _ | proof
      · -- No opening: the honest side says false on the ticket.
        exact le_add_of_le_right (le_of_le_of_eq (prEvent_le_one _)
          (zk_honest_false hV.1 choice.data r1.1 c r3.1 r4.1 r4.2 hproof key).symm)
      · -- An opening: a refusal, or the verifier accepts the data's value.
        exact le_add_of_le_left
          (zk_proof_le hV.1 choice.data r1.1 c r3.1 r4.1 r4.2 hn proof hproof key)
    · -- The point does not hide the data.
      simp only [hh]
      exact le_of_eq_of_le (pr_lazy_pure_zero _ _ _ (by simp)) bot_le

end LeanPcs.Complete

end
