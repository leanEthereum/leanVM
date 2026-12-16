module

public import LeanVM.Pcs.Complete.Experiment
public import LeanVM.Pcs.Complete.ExpReplay
public import LeanVM.Pcs.Complete.ExpCoins
public import LeanVM.Pcs.Complete.ExpTicket
public import LeanVM.Protocol.ExperimentBridge

/-!
# The experiment as one computation over the model's oracles
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed)
open OracleComp OracleSpec

/-- The statement's experiment, read in VCVio, over the two calls. -/
noncomputable def expE (adversary : CompletenessAdversary) :
    OracleComp Common.RandomPermutationOracles (Bool × Bool) :=
  Rpm.toOracleComp adversary >>= fun choice ↦
  Rpm.toOracleComp (Rpm.liftCoins (sampleCommitRandomness choice.shape)) >>= fun rc ↦
  simulateQ keccakCallsOverQueryPermutation
    (commitWithHash callKeccak256 choice.shape choice.words rc) >>= fun o ↦
  match o with
  | none => pure (decide choice.shape.Valid, false)
  | some committed =>
    Rpm.toOracleComp (choice.choosePoint committed.commitment) >>= fun point ↦
    Rpm.toOracleComp (Rpm.liftCoins (sampleProveRandomness choice.shape)) >>= fun coins ↦
    simulateQ keccakCallsOverQueryPermutation
      (proveWithHash callKeccak256 callKeccakF1600 committed point coins proverFuel) >>= fun o2 ↦
    match o2 with
    | none => pure (decide choice.shape.Valid, false)
    | some proof =>
      simulateQ keccakCallsOverQueryPermutation
        (verifyWithHash callKeccak256 callKeccakF1600 choice.shape committed.commitment
          (committed.claimAt point) proof) >>= fun acc ↦
      pure (decide choice.shape.Valid, acc)

theorem toOracleComp_prove {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : ℕ) :
    Rpm.toOracleComp (Prover.prove Rpm.queryPermutation committed point coins fuel) =
      simulateQ keccakCallsOverQueryPermutation
        (proveWithHash callKeccak256 callKeccakF1600 committed point coins fuel) := by
  rw [prove_eq_withHash]
  rw [proveWithHash_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    proveWithHash_natural (fun x ↦ simulateQ keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f)]
  congr 1
  funext x
  rw [Rpm.toOracleComp_keccak256With]
  simp [callKeccak256, keccakCallsOverQueryPermutation]

theorem toOracleComp_verifyWith (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    Rpm.toOracleComp (verifyWith Rpm.queryPermutation shape commitment claim proof) =
      simulateQ keccakCallsOverQueryPermutation
        (verifyWithHash callKeccak256 callKeccakF1600 shape commitment claim proof) := by
  rw [verifyWith_eq_withHash]
  rw [verifyWithHash_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    verifyWithHash_natural (fun x ↦ simulateQ keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f)]
  congr 1
  funext x
  rw [Rpm.toOracleComp_keccak256With]
  simp [callKeccak256, keccakCallsOverQueryPermutation]

theorem toOracleComp_free_pure {α : Type} (a : α) :
    Rpm.toOracleComp (Rpm.Free.pure a : Rpm.Comp α) = pure a := rfl

theorem toOracleComp_free_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    Rpm.toOracleComp (Rpm.Free.bind c f) = Rpm.toOracleComp c >>= fun a ↦ Rpm.toOracleComp (f a) :=
  Rpm.toOracleComp_bind c f

theorem toOracleComp_experiment (adversary : CompletenessAdversary) :
    Rpm.toOracleComp (completenessExperiment adversary) = expE adversary := by
  unfold completenessExperiment honestOpening expE
  simp only [Rpm.toOracleComp_bind, bind_assoc, pure_bind, toOracleComp_commit]
  refine bind_congr fun choice ↦ bind_congr fun rc ↦ bind_congr fun o ↦ ?_
  rcases o with _ | committed
  · simp [toOracleComp_free_pure]
  · simp only [Rpm.toOracleComp_bind, bind_assoc, toOracleComp_prove]
    refine bind_congr fun point ↦ bind_congr fun coins ↦ bind_congr fun o2 ↦ ?_
    rcases o2 with _ | proof
    · simp [toOracleComp_free_pure]
    · simp [toOracleComp_free_pure, toOracleComp_free_bind, toOracleComp_verifyWith]

theorem within_aux {α : Type} {next : α → ℕ → Prop} (t : Common.RandomPermutationOracles.Domain)
    (budget : ℕ) (k' : Common.RandomPermutationOracles.Range t →
      OracleComp Common.RandomPermutationOracles α)
    (hcost : Common.permutationCallCost t ≤ budget)
    (ih : ∀ (u : Common.RandomPermutationOracles.Range t) (E1 : Common.PermutationEdges KeccakState),
      E1.length + (budget - Common.permutationCallCost t) < 2 ^ 255 →
      ∀ r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (k' u)).run E1),
        ∃ rest, next r.1 rest ∧ r.2.length + rest ≤ E1.length + (budget - Common.permutationCallCost t)
          ∧ Ext E1 r.2)
    (E : Common.PermutationEdges KeccakState) (hE : E.length + budget < 2 ^ 255)
    (r : α × Common.PermutationEdges KeccakState)
    (hr : r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
      (liftM (Common.RandomPermutationOracles.query t) >>= k')).run E)) :
    ∃ rest, next r.1 rest ∧ r.2.length + rest ≤ E.length + budget ∧ Ext E r.2 := by
  simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
    id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
  obtain ⟨s, hs, hr⟩ := hr
  obtain ⟨h1, h2⟩ := step_ext t E (by omega) s hs
  obtain ⟨rest, hn, hl, he⟩ := ih s.1 s.2 (by omega) r hr
  exact ⟨rest, hn, by omega, h1.trans he⟩

/-- **The adversary's part keeps the answers and leaves its budget**: a computation of the model
within a budget, from fewer than `2^255` edges. -/
theorem lazy_within {α : Type} {next : α → ℕ → Prop} (c : Rpm.Comp α) :
    ∀ (budget : ℕ), c.QueryCostWithin Rpm.permutationCallCost budget next →
      ∀ (E : Common.PermutationEdges KeccakState), E.length + budget < 2 ^ 255 →
        ∀ r ∈ support ((simulateQ Common.lazyRandomPermutationOracles (Rpm.toOracleComp c)).run E),
          ∃ rest, next r.1 rest ∧ r.2.length + rest ≤ E.length + budget ∧ Ext E r.2 := by
  induction c with
  | pure a =>
    intro budget hc E hE r hr
    have : Rpm.toOracleComp (Rpm.Free.pure a : Rpm.Comp α) = pure a := rfl
    rw [this] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨budget, hc, le_rfl, Ext.refl _⟩
  | query q k ih =>
    intro budget hc E hE r hr
    rcases q with n | (x | y)
    · exact within_aux (.inl n) budget (fun u ↦ Rpm.toOracleComp (k u)) hc.1
        (fun u E1 h r hr ↦ ih u _ (hc.2 u) E1 h r hr) E hE r hr
    · exact within_aux (.inr (.forward x)) budget (fun u ↦ Rpm.toOracleComp (k u)) hc.1
        (fun u E1 h r hr ↦ ih u _ (hc.2 u) E1 h r hr) E hE r hr
    · exact within_aux (.inr (.inverse y)) budget (fun u ↦ Rpm.toOracleComp (k u)) hc.1
        (fun u E1 h r hr ↦ ih u _ (hc.2 u) E1 h r hr) E hE r hr

/-! ## The two experiments with one prefix -/

/-- The honest side's verdict on a ticket, over the model. -/
noncomputable abbrev honestM (t : Ticket) : OracleComp Common.RandomPermutationOracles Bool :=
  simulateQ keccakCallsOverQueryPermutation (honestV t)

/-- The rest of the statement's experiment after the choice: the verdict, false if no proof. -/
noncomputable def innerE (choice : CompletenessChoice) :
    OracleComp Common.RandomPermutationOracles Bool :=
  Rpm.toOracleComp (Rpm.liftCoins (sampleCommitRandomness choice.shape)) >>= fun rc ↦
  simulateQ keccakCallsOverQueryPermutation
    (commitWithHash callKeccak256 choice.shape choice.words rc) >>= fun o ↦
  match o with
  | none => pure false
  | some committed =>
    Rpm.toOracleComp (choice.choosePoint committed.commitment) >>= fun point ↦
    Rpm.toOracleComp (Rpm.liftCoins (sampleProveRandomness choice.shape)) >>= fun coins ↦
    simulateQ keccakCallsOverQueryPermutation
      (proveWithHash callKeccak256 callKeccakF1600 committed point coins proverFuel) >>= fun o2 ↦
    match o2 with
    | none => pure false
    | some proof =>
      simulateQ keccakCallsOverQueryPermutation
        (verifyWithHash callKeccak256 callKeccakF1600 choice.shape committed.commitment
          (committed.claimAt point) proof)

/-- The rest of the cut experiment after the choice: the honest side's verdict on the ticket. -/
noncomputable def innerC (choice : CompletenessChoice) :
    OracleComp Common.RandomPermutationOracles Bool :=
  Rpm.toOracleComp (Rpm.liftCoins (sampleCommitRandomness choice.shape)) >>= fun rc ↦
  simulateQ keccakCallsOverQueryPermutation
    (commitWithHash callKeccak256 choice.shape choice.words rc) >>= fun o ↦
  match o with
  | none => honestM ⟨choice.shape, choice.words, rc, none, []⟩
  | some committed =>
    Rpm.toOracleComp (choice.choosePoint committed.commitment) >>= fun point ↦
    Rpm.toOracleComp (Rpm.liftCoins (sampleProveRandomness choice.shape)) >>= fun coins ↦
    honestM ⟨choice.shape, choice.words, rc, some point, coins⟩

theorem expE_eq (adversary : CompletenessAdversary) :
    expE adversary = Rpm.toOracleComp adversary >>= fun choice ↦
      (fun b ↦ (decide choice.shape.Valid, b)) <$> innerE choice := by
  unfold expE innerE
  refine bind_congr fun choice ↦ ?_
  simp only [map_bind]
  refine bind_congr fun rc ↦ bind_congr fun o ↦ ?_
  rcases o with _ | committed
  · simp
  · simp only [map_bind]
    refine bind_congr fun point ↦ bind_congr fun coins ↦ bind_congr fun o2 ↦ ?_
    rcases o2 with _ | proof
    · simp
    · simp

theorem ticket_eq (adversary : CompletenessAdversary) :
    (Rpm.toOracleComp (ticketOf adversary) >>= fun t ↦ (fun v ↦ (t.shape, v)) <$> honestM t) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun b ↦ (choice.shape, b)) <$> innerC choice := by
  unfold ticketOf innerC
  simp only [Rpm.toOracleComp_bind, bind_assoc, toOracleComp_commit, map_bind]
  refine bind_congr fun choice ↦ bind_congr fun rc ↦ bind_congr fun o ↦ ?_
  rcases o with _ | committed
  · simp [toOracleComp_free_pure]
  · simp [toOracleComp_free_bind, toOracleComp_free_pure]

/-! ## Comparing runs against the lazy permutation -/

open scoped ENNReal in
/-- **A common draw**: if every possible outcome of a first part leaves the first computation's
event at most the second's, the whole is. -/
theorem lazy_bind_le {α β γ : Type} (X : OracleComp Common.RandomPermutationOracles α)
    (f : α → OracleComp Common.RandomPermutationOracles β)
    (g : α → OracleComp Common.RandomPermutationOracles γ) (p : β → Prop) (q : γ → Prop)
    (E : Common.PermutationEdges KeccakState)
    (h : ∀ r ∈ support ((simulateQ Common.lazyRandomPermutationOracles X).run E),
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (f r.1)).run' r.2}[p y] ≤
        Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (g r.1)).run' r.2}[q y]) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (X >>= f)).run' E}[p y] ≤
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (X >>= g)).run' E}[q y] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have := prEvent_bind_mono_of_forall_le_of_support
    ((simulateQ Common.lazyRandomPermutationOracles X).run E) _ _ p q h
  simpa only [StateT.run'_eq, bind_assoc, map_bind] using this

/-! ## The commitment -/

theorem fwdOnly_simulate {α : Type} (Y : OracleComp KeccakCalls α) :
    FwdOnly (simulateQ keccakCallsOverQueryPermutation Y) := by
  induction Y using OracleComp.inductionOn with
  | pure a => simpa using fwdOnly_pure a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    refine fwdOnly_bind ?_ ih
    rcases t with x | s
    · exact fwdOnly_keccak256With x
    · exact fwdOnly_queryPermutation s

/-- **A run's value is a value of the computation**: the possible outcomes of a stateful simulation
are outcomes of the computation. -/
theorem support_run_simulateQ {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (X : OracleComp spec α) :
    ∀ (s : σ) (r : α × σ), r ∈ support ((simulateQ impl X).run s) → r.1 ∈ support X := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp
  | query_bind t k ih =>
    intro s r hr
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨u, hu, hr⟩ := hr
    have := ih u.1 u.2 r hr
    simp only [support_bind, Set.mem_iUnion]
    exact ⟨u.1, by simp, this⟩

theorem commit_isSome {shape : Shape} (hs : shape.Valid) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) (v : Option (Committed shape))
    (hv : v ∈ support (commitWithHash callKeccak256 shape words rc)) : v.isSome := by
  obtain ⟨first, rest, hL⟩ := levels_of_valid hs
  unfold commitWithHash at hv
  rw [hL.ladder] at hv
  dsimp only at hv
  simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨_, _, _, _, rfl⟩ := hv
  rfl

theorem runAdversaryThen_fst {α β : Type} (A : OracleComp Common.RandomPermutationOracles α)
    (V : α → OracleComp KeccakCalls β) :
    Prod.fst <$> runAdversaryThen A V = Common.runWithRandomPermutation
      (A >>= fun a ↦ (fun v ↦ (a, v)) <$> simulateQ keccakCallsOverQueryPermutation (V a)) := by
  have hsplit : ∀ f : α → OracleComp Common.RandomPermutationOracles (α × β),
      (simulateQ Common.lazyRandomPermutationOracles (A >>= f)).run' [] =
        (simulateQ Common.lazyRandomPermutationOracles A).run [] >>= fun p ↦
          (simulateQ Common.lazyRandomPermutationOracles (f p.1)).run' p.2 := by
    intro f
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [Common.runWithRandomPermutation, hsplit, ← logged_run_forget A [] [], bind_map_left]
  unfold runAdversaryThen
  simp only [map_bind]
  refine bind_congr fun p ↦ ?_
  rw [simulateQ_map, simulateQ_lazy_keccakCallsOverQueryPermutation]
  simp [StateT.run'_eq, StateT.run_map, Functor.map_map, bind_pure_comp]

end LeanPcs.Complete

end
