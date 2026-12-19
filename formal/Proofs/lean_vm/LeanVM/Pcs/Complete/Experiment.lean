module

public import LeanVM.Pcs.Complete.Honest
public import LeanVM.Pcs.Complete.ExpTools
import Common.QueryCost

/-!
# The completeness experiment as an adversary then an honest computation

The experiment of `LeanPcs.Completeness` interleaves the adversary and the honest prover: the
adversary's choice, the commitment, the adversary's point, the opening, the verdict. Here it is
cut in two, as the transfer to the random-oracle model needs (`RpmVcv.runAdversaryThen`):

* `ticketOf`: the adversary's side, a computation of the model: the adversary's choice, the
  commitment over `π`, the point, and the honest opening over `π` with what it hashes
  (`proveLog`). It outputs a `Ticket`.
* `honestV` (`Honest.lean`): the honest side, over the permutation call alone.

`prEvent_experiment_le`: the statement's event has at most the probability of the cut
experiment's. On every path the runs are the runs in `Id` at a function that agrees with the
final edges of the lazy permutation (`lazy_evalK`); there the verifier accepts every proof the
opening makes (`verifyFoldsWith_prove`), and the honest side says false when it makes none
(`honestWith_proveLog`). The adversary's side makes at most `Q + 2^40 + 2^60` calls of `π` and
`π⁻¹` (`queryCost_ticketOf`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM.Prover (grindTries)

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-! ## A computation over the permutation call, three ways -/

/-- A computation over the two calls, at the function `g` for the permutation, in `Id`. -/
def evalK (g : KeccakState → KeccakState) {α : Type} (Y : OracleComp KeccakCalls α) : Id α :=
  simulateQ (idImpl g) (simulateQ keccakCallsOverQueryPermutation Y)

/-- Evaluating a pure computation gives it back. -/
theorem evalK_pure (g : KeccakState → KeccakState) {α : Type} (a : α) :
    evalK g (pure a : OracleComp KeccakCalls α) = pure a := by
  simp [evalK]

/-- Evaluating a bind is the bind of the evaluations. -/
theorem evalK_bind (g : KeccakState → KeccakState) {α β : Type} (x : OracleComp KeccakCalls α)
    (f : α → OracleComp KeccakCalls β) : evalK g (x >>= f) = evalK g x >>= fun a ↦ evalK g (f a) := by
  simp [evalK]

/-- Evaluating a Keccak call applies the function. -/
theorem evalK_F (g : KeccakState → KeccakState) :
    (fun x ↦ evalK g (callKeccakF1600 x)) = fun x ↦ (pure (g x) : Id KeccakState) := by
  funext x
  simp [evalK, callKeccakF1600, keccakCallsOverQueryPermutation, Common.queryPermutation, idImpl]

/-- **A run over `π` against the lazy permutation is the run in `Id`** at any function that
agrees with its final edges. -/
theorem lazy_evalK {α : Type} (Y : OracleComp KeccakCalls α) (g : KeccakState → KeccakState)
    (E : Common.PermutationEdges KeccakState) (r : α × Common.PermutationEdges KeccakState)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (simulateQ keccakCallsOverQueryPermutation Y)).run E))
    (hg : ∀ x y, Common.forwardLookup r.2 x = some y → g x = y) : evalK g Y = r.1 :=
  fwdOnly_eval (fwdOnly_simulate Y) g E r hr hg

/-- Evaluating the commitment with a function is the commitment with that function. -/
theorem evalK_commit (g : KeccakState → KeccakState) (shape : Shape)
    (words : Vector K (2 ^ shape.n)) :
    evalK g (Prover.commit callKeccakF1600 shape words) = Prover.commit (M := Id) g shape words := by
  rw [commit_natural (evalK g) (evalK_pure g) (evalK_bind g), evalK_F]
  rfl

/-- Evaluating the logarithmic-fuel proof with a function is the proof with that function. -/
theorem evalK_proveLog (g : KeccakState → KeccakState) {shape : Shape} (c : Committed shape)
    (point : Vector E shape.n) (fuel : ℕ) :
    evalK g (proveLog callKeccakF1600 c point fuel) = proveLog (M := Id) g c point fuel := by
  rw [proveLog_natural (evalK g) (evalK_pure g) (evalK_bind g), evalK_F]
  rfl

/-- Evaluating the verifier with a function is the verifier with that function. -/
theorem evalK_verifyWith (g : KeccakState → KeccakState) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    evalK g (verifyWith callKeccakF1600 shape commitment claim proof) =
      verifyWith (M := Id) g shape commitment claim proof := by
  rw [verifyWith_natural (evalK g) (evalK_pure g) (evalK_bind g), evalK_F]
  rfl

/-- Evaluating the honest verifier with a function is the honest run with that function. -/
theorem evalK_honestV (g : KeccakState → KeccakState) (t : Ticket) :
    evalK g (honestV t) = honestWith (M := Id) g grindTries t := by
  rw [honestV, honestWith_natural (evalK g) (evalK_pure g) (evalK_bind g), evalK_F]
  rfl

/-- The model's permutation call, read in VCVio, is the permutation call over `π`. -/
theorem toOracleComp_F : (fun x ↦ Rpm.toOracleComp (Rpm.queryPermutation x)) =
    fun x ↦ simulateQ keccakCallsOverQueryPermutation (callKeccakF1600 x) := by
  funext x
  simp [callKeccakF1600, keccakCallsOverQueryPermutation]

/-- The commitment in the random-permutation model is the simulated commitment. -/
theorem toOracleComp_commit (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    Rpm.toOracleComp (Prover.commit Rpm.queryPermutation shape words) =
      simulateQ keccakCallsOverQueryPermutation (Prover.commit callKeccakF1600 shape words) := by
  rw [commit_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    commit_natural (fun x ↦ simulateQ keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f), toOracleComp_F]

/-- The logarithmic-fuel proof in the random-permutation model is the simulated proof. -/
theorem toOracleComp_proveLog {shape : Shape} (c : Committed shape) (point : Vector E shape.n)
    (fuel : ℕ) :
    Rpm.toOracleComp (proveLog Rpm.queryPermutation c point fuel) =
      simulateQ keccakCallsOverQueryPermutation (proveLog callKeccakF1600 c point fuel) := by
  rw [proveLog_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    proveLog_natural (fun x ↦ simulateQ keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f), toOracleComp_F]

/-- The verifier in the random-permutation model is the simulated verifier. -/
theorem toOracleComp_verifyWith (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    Rpm.toOracleComp (verifyWith Rpm.queryPermutation shape commitment claim proof) =
      simulateQ keccakCallsOverQueryPermutation
        (verifyWith callKeccakF1600 shape commitment claim proof) := by
  rw [verifyWith_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    verifyWith_natural (fun x ↦ simulateQ keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f), toOracleComp_F]

/-! ## The cut -/

/-- The ticket of a choice whose commitment was not made, which a valid shape never meets. -/
def noTicket (choice : CompletenessChoice) : Ticket :=
  ⟨choice.shape, choice.words, Vector.replicate _ 0, ⟨[], default, []⟩⟩

/-- **The adversary's side**: the adversary's choice, the commitment over `π`, the point the
adversary chooses from it, and the honest opening over `π` with what it hashes. -/
def ticketOf (adversary : CompletenessAdversary) : Rpm.Comp Ticket := do
  let choice ← adversary
  match ← Prover.commit Rpm.queryPermutation choice.shape choice.words with
  | none => pure (noTicket choice)
  | some committed =>
    let point ← choice.choosePoint committed.commitment
    let r ← proveLog Rpm.queryPermutation committed point grindTries
    pure ⟨choice.shape, choice.words, point, r.2⟩

/-- The honest side's verdict on a ticket, over the model. -/
noncomputable abbrev honestM (t : Ticket) : OracleComp Common.RandomPermutationOracles Bool :=
  simulateQ keccakCallsOverQueryPermutation (honestV t)

/-- The rest of the statement's experiment after the choice: the verdict, false if no proof. -/
noncomputable def innerE (choice : CompletenessChoice) :
    OracleComp Common.RandomPermutationOracles Bool :=
  simulateQ keccakCallsOverQueryPermutation
    (Prover.commit callKeccakF1600 choice.shape choice.words) >>= fun o ↦
  match o with
  | none => pure false
  | some committed =>
    Rpm.toOracleComp (choice.choosePoint committed.commitment) >>= fun point ↦
    simulateQ keccakCallsOverQueryPermutation
      (proveLog callKeccakF1600 committed point grindTries) >>= fun r ↦
    match r.1 with
    | none => pure false
    | some proof =>
      simulateQ keccakCallsOverQueryPermutation
        (verifyWith callKeccakF1600 choice.shape committed.commitment
          (committed.claimAt point) proof)

/-- The rest of the cut experiment after the choice: the honest side's verdict on the ticket. -/
noncomputable def innerC (choice : CompletenessChoice) :
    OracleComp Common.RandomPermutationOracles Bool :=
  simulateQ keccakCallsOverQueryPermutation
    (Prover.commit callKeccakF1600 choice.shape choice.words) >>= fun o ↦
  match o with
  | none => honestM (noTicket choice)
  | some committed =>
    Rpm.toOracleComp (choice.choosePoint committed.commitment) >>= fun point ↦
    simulateQ keccakCallsOverQueryPermutation
      (proveLog callKeccakF1600 committed point grindTries) >>= fun r ↦
    honestM ⟨choice.shape, choice.words, point, r.2⟩

/-- **The statement's experiment, read in VCVio**: the choice, then `innerE`. -/
theorem toOracleComp_experiment (adversary : CompletenessAdversary) :
    Rpm.toOracleComp (completenessExperiment adversary) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun b ↦ (decide choice.shape.Valid, b)) <$> innerE choice := by
  unfold completenessExperiment honestOpening innerE
  simp only [Rpm.toOracleComp_bind, bind_assoc, toOracleComp_commit, map_bind]
  refine bind_congr fun choice ↦ bind_congr fun o ↦ ?_
  rcases o with _ | committed
  · rfl
  · simp only [Rpm.toOracleComp_bind, bind_assoc, ← fst_proveLog, toOracleComp_proveLog,
      bind_map_left, map_bind]
    refine bind_congr fun point ↦ bind_congr fun r ↦ ?_
    rcases r with ⟨_ | proof, hints⟩
    · rfl
    · simp [toOracleComp_free_pure, toOracleComp_free_bind, toOracleComp_verifyWith]

/-- **The cut experiment, read in VCVio**: the choice, then `innerC`. -/
theorem ticket_eq (adversary : CompletenessAdversary) :
    (Rpm.toOracleComp (ticketOf adversary) >>= fun t ↦ (fun v ↦ (t.shape, v)) <$> honestM t) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun b ↦ (choice.shape, b)) <$> innerC choice := by
  unfold ticketOf innerC
  simp only [Rpm.toOracleComp_bind, bind_assoc, toOracleComp_commit, map_bind]
  refine bind_congr fun choice ↦ bind_congr fun o ↦ ?_
  rcases o with _ | committed
  · simp [toOracleComp_free_pure, noTicket]
  · simp [toOracleComp_free_bind, toOracleComp_free_pure, toOracleComp_proveLog]

/-! ## The comparison -/

/-- The probability of a predicate on a mapped computation is that of the composed predicate. -/
theorem pr_lazy_map {α β : Type} (f : α → β) (X : OracleComp Common.RandomPermutationOracles α)
    (E : Common.PermutationEdges KeccakState) (p : β → Prop) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (f <$> X)).run' E}[p y] =
      Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles X).run' E}[p (f b)] := by
  rw [simulateQ_map, StateT.run'_eq, StateT.run_map, StateT.run'_eq, Functor.map_map, prEvent_map,
    prEvent_map]

/-- **After the choice, the statement's experiment rejects with at most the cut experiment's
probability**, on a valid shape, from edges and a budget below `2^254`. -/
theorem inner_le {Q : ℕ} (choice : CompletenessChoice) (hV : choice.shape.Valid) (rest : ℕ)
    (hnext : ∀ commitment, (choice.choosePoint commitment).QueryCostAtMost
      Rpm.permutationCallCost rest)
    (E1 : Common.PermutationEdges KeccakState) (hE1 : E1.length + rest ≤ Q) (hQ : Q < 2 ^ 254) :
    Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles (innerE choice)).run' E1}[b = false] ≤
      Pr{let b ← (simulateQ Common.lazyRandomPermutationOracles (innerC choice)).run' E1}[
        b = false] := by
  unfold innerE innerC
  refine lazy_bind_le _ _ _ _ _ E1 fun r2 hr2 ↦ ?_
  have hq := qc_simulate (qc_commit choice.shape choice.words)
  obtain ⟨hext2, hlen2⟩ := ext_of_support hq E1 (by omega) r2 hr2
  obtain ⟨first, rest', hl, -⟩ := exists_ladder hV
  rcases r2 with ⟨o, E2⟩
  dsimp only at hext2 hlen2
  rcases o with _ | committed
  · exfalso
    have h := lazy_evalK _ (gOf E2) E1 _ hr2 (gOf_agrees E2)
    rw [evalK_commit, commit_eq _ hl] at h
    cases h
  · dsimp only
    refine lazy_bind_le _ _ _ _ _ E2 fun r3 hr3 ↦ ?_
    have hcp := (Rpm.queryCostAtMost_permutationCallCost_iff _ _).1 (hnext committed.commitment)
    obtain ⟨hext3, -⟩ := ext_of_support hcp E2 (by omega) r3 hr3
    refine lazy_bind_le _ _ _ _ _ r3.2 fun r4 hr4 ↦ ?_
    have hext4 := fwdOnly_ext (fwdOnly_simulate _) r3.2 r4 hr4
    -- The runs in `Id` at a function `g` that agrees with later edges `E5`.
    have key : ∀ E5 : Common.PermutationEdges KeccakState, Ext r4.2 E5 →
        Prover.commit (M := Id) (gOf E5) choice.shape choice.words = some committed ∧
        proveLog (M := Id) (gOf E5) committed r3.1 grindTries = r4.1 := by
      intro E5 h5
      have hg4 : ∀ x y, Common.forwardLookup r4.2 x = some y → gOf E5 x = y :=
        fun x y h ↦ gOf_agrees E5 x y (h5 x y h)
      have hg2 : ∀ x y, Common.forwardLookup E2 x = some y → gOf E5 x = y :=
        fun x y h ↦ hg4 x y (hext4 x y (hext3 x y h))
      have hc := lazy_evalK _ (gOf E5) E1 (some committed, E2) hr2 hg2
      have hp := lazy_evalK _ (gOf E5) r3.2 r4 hr4 hg4
      rw [evalK_commit] at hc
      rw [evalK_proveLog] at hp
      exact ⟨hc, hp⟩
    rcases hproof : r4.1.1 with _ | proof
    · -- No proof: the honest side says false on every path.
      refine le_of_le_of_eq (prEvent_le_one _) (Eq.symm ?_)
      refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb ↦ ?_
      simp only [StateT.run'_eq, support_map, Set.mem_image] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      have h5 := fwdOnly_ext (fwdOnly_simulate _) r4.2 z hz
      obtain ⟨hc, hp⟩ := key z.2 h5
      have hv := lazy_evalK _ (gOf z.2) r4.2 z hz (gOf_agrees z.2)
      rw [evalK_honestV] at hv
      have hh := honestWith_proveLog (gOf z.2) hV choice.words hc r3.1 grindTries
      rw [hp] at hh
      rw [← hv, hh, hproof]
      rfl
    · -- A proof: the verifier accepts it on every path.
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun b hb ↦ ?_) bot_le
      simp only [StateT.run'_eq, support_map, Set.mem_image] at hb
      obtain ⟨z, hz, rfl⟩ := hb
      have h5 := fwdOnly_ext (fwdOnly_simulate _) r4.2 z hz
      obtain ⟨hc, hp⟩ := key z.2 h5
      have hv := lazy_evalK _ (gOf z.2) r4.2 z hz (gOf_agrees z.2)
      rw [evalK_verifyWith] at hv
      have hprove : Prover.prove (M := Id) (gOf z.2) committed r3.1 = some proof := by
        rw [← fst_proveLog]
        change (proveLog (M := Id) (gOf z.2) committed r3.1 grindTries).1 = some proof
        rw [hp]
        exact hproof
      obtain ⟨folds, hfolds⟩ := verifyFoldsWith_prove (gOf z.2) hV choice.words hc r3.1
        hprove
      have hacc : verifyWith (M := Id) (gOf z.2) choice.shape committed.commitment
          (committed.claimAt r3.1) proof = true := by
        change (verifyFoldsWith (M := Id) (gOf z.2) choice.shape committed.commitment
          (committed.claimAt r3.1) proof).isSome = true
        rw [hfolds]
        rfl
      rw [← hv, hacc]
      simp

/-- **The statement's experiment is bounded by the cut one**: the shape valid and the honest
opening rejected or not made, for an adversary of fewer than `2^254` calls of `π` and `π⁻¹`. -/
theorem prEvent_experiment_le {adversary : CompletenessAdversary} {Q : Nat}
    (h : adversary.CallsAtMost Q) (hQ : Q < 2 ^ 254) :
    Pr{let a ← Common.runWithRandomPermutation
        (Rpm.toOracleComp (completenessExperiment adversary))}[a.1 = true ∧ a.2 = false] ≤
      Pr{let z ← runAdversaryThen (Rpm.toOracleComp (ticketOf adversary)) honestV}[
        z.1.1.shape.Valid ∧ z.1.2 = false] := by
  have hR : Pr{let z ← runAdversaryThen (Rpm.toOracleComp (ticketOf adversary)) honestV}[
        z.1.1.shape.Valid ∧ z.1.2 = false] =
      Pr{let a ← Common.runWithRandomPermutation (Rpm.toOracleComp adversary >>= fun choice ↦
        (fun b ↦ (choice.shape, b)) <$> innerC choice)}[a.1.Valid ∧ a.2 = false] := by
    rw [← ticket_eq]
    have e1 : (fun z : Ticket × Bool ↦ (z.1.shape, z.2)) <$>
        (Rpm.toOracleComp (ticketOf adversary) >>= fun t ↦
          (fun v ↦ (t, v)) <$> honestM t) =
        (Rpm.toOracleComp (ticketOf adversary) >>= fun t ↦ (fun v ↦ (t.shape, v)) <$> honestM t) := by
      simp only [map_bind, Functor.map_map]
    rw [← e1, Common.runWithRandomPermutation_map, prEvent_map]
    rw [← runAdversaryThen_fst, prEvent_map]
  rw [hR, toOracleComp_experiment]
  unfold Common.runWithRandomPermutation
  refine lazy_bind_le _ _ _ _ _ [] fun r hr ↦ ?_
  obtain ⟨rest, hnext, hlen, -⟩ := lazy_within _ Q h [] (by simp; omega) r hr
  rw [pr_lazy_map, pr_lazy_map]
  by_cases hV : r.1.shape.Valid
  · simp only [hV, decide_true, true_and]
    exact inner_le r.1 hV rest hnext r.2 (by simpa using hlen) hQ
  · simp [hV]

/-! ## The calls of the adversary's side -/

/-- **The adversary's side makes at most `Q + 2^40 + 2^60` calls of `π` and `π⁻¹`**: the
adversary's, the commitment's at most `2^40` and the opening's at most `2^60`. -/
theorem queryCost_ticketOf {adversary : CompletenessAdversary} {Q : Nat}
    (h : adversary.CallsAtMost Q) :
    Common.QueryCostAtMost (Rpm.toOracleComp (ticketOf adversary)) Common.permutationCallCost
      (Q + (2 ^ 40 + 2 ^ 60)) := by
  rw [← Rpm.queryCostAtMost_permutationCallCost_iff]
  unfold ticketOf
  refine free_within_bind _ h fun choice rest hnext ↦ ?_
  have hcommit : (Prover.commit Rpm.queryPermutation choice.shape choice.words).QueryCostAtMost
      Rpm.permutationCallCost (2 ^ 40) := by
    rw [Rpm.queryCostAtMost_permutationCallCost_iff, toOracleComp_commit]
    exact qc_simulate (qc_commit _ _)
  rw [Nat.add_left_comm]
  refine free_bind _ hcommit fun o ↦ ?_
  rcases o with _ | committed
  · exact (show (pure _ : Rpm.Comp _).QueryCostAtMost _ (rest + 2 ^ 60) from trivial)
  · dsimp only
    refine free_bind _ (hnext committed.commitment) fun point ↦ ?_
    have hp : (proveLog Rpm.queryPermutation committed point grindTries).QueryCostAtMost
        Rpm.permutationCallCost (2 ^ 60) := by
      rw [Rpm.queryCostAtMost_permutationCallCost_iff, toOracleComp_proveLog]
      exact qc_simulate (qc_proveLog _ _ (by norm_num [grindTries]))
    rw [show (2 : ℕ) ^ 60 = 2 ^ 60 + 0 from rfl]
    exact free_bind _ hp fun r ↦ trivial

end LeanPcs.Complete

end
