module

public import LeanVM.Pcs.Complete.ExpReplay
public import LeanVM.Protocol.ExperimentBridge
public import LeanVM.Protocol.Rpm.Cost
public import Security.Probability
public import Common.Probability
import Common.QueryCost

/-!
# Tools for an experiment against the lazy permutation

What the cut of a completeness experiment uses, for any scheme:

* the permutation calls of a hash over `π`, and of a computation over leanVM's two calls run
  over `π` (`qc_simulate`);
* the cost of a bind in the statement's free monad (`free_bind`, `free_within_bind`,
  `liftCoins_bind`);
* an adversary within its budget keeps the answers of the lazy permutation and leaves the rest
  of its budget (`lazy_within`);
* coins in the model leave the edges, and return what the coin computation can (`AllOut`,
  `lazy_coins`);
* two runs with a common first part compare by its outcomes (`lazy_bind_le`,
  `lazy_bind_le_add`);
* a computation over the two calls, run over `π`, makes forward calls only (`fwdOnly_simulate`),
  and `runAdversaryThen` is one run against the lazy permutation (`runAdversaryThen_fst`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

/-! ## Hashing over `π` -/

/-- Absorbing `k` blocks costs at most `k + 1` permutation calls. -/
theorem qc_absorbWith : ∀ (k : ℕ) (state : KeccakState) (data : List UInt8),
    Common.QueryCostAtMost (absorbWith Common.queryPermutation k state data)
      Common.permutationCallCost (k + 1)
  | 0, state, data => by
    simp only [absorbWith, absorbBlockWith]
    exact (Common.isWeightBound_query Common.permutationCallCost (.inr (.forward _))).mono
      (by simp [Common.permutationCallCost])
  | k + 1, state, data => by
    simp only [absorbWith, absorbBlockWith]
    exact ((Common.isWeightBound_query Common.permutationCallCost (.inr (.forward _))).bind
      fun st ↦ qc_absorbWith k _ _).mono (by simp [Common.permutationCallCost]; omega)

/-- The Keccak hash costs at most one permutation call per block and one more. -/
theorem qc_keccak256With (data : List UInt8) :
    Common.QueryCostAtMost (keccak256With Common.queryPermutation data)
      Common.permutationCallCost (data.length / 136 + 1) := by
  unfold keccak256With
  exact (qc_absorbWith _ _ _).bind (fun _ ↦ Common.isWeightBound_pure _ _ 0) |>.mono (by
    simp [rate])

/-- **Weights through the two calls over `π`**: a computation of `N` permutation calls over the two
calls makes at most `N` calls of `π`. -/
theorem qc_simulate {α : Type} {X : OracleComp KeccakCalls α} {N : ℕ}
    (h : Common.QueryCostAtMost X hashBlocks N) :
    Common.QueryCostAtMost (simulateQ keccakCallsOverQueryPermutation X)
      Common.permutationCallCost N := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    have hstep : Common.QueryCostAtMost (keccakCallsOverQueryPermutation t)
        Common.permutationCallCost (hashBlocks t) := by
      rcases t with x | s
      · exact qc_keccak256With x
      · exact (Common.isWeightBound_query Common.permutationCallCost (.inr (.forward s))).mono
          (by simp [Common.permutationCallCost, hashBlocks])
    exact (hstep.bind fun u ↦ ih u (h.2 u)).mono (by omega)

/-! ## The adversary's side -/

section Free

variable {Q : Type} {A : Q → Type} {α β : Type}

/-- The query cost of a bind of free computations is the sum of the bounds. -/
theorem free_bind (cost : Q → ℕ) {c : Rpm.Free Q A α} {f : α → Rpm.Free Q A β} {a b : ℕ}
    (hc : c.QueryCostAtMost cost a) (hf : ∀ x, (f x).QueryCostAtMost cost b) :
    (c >>= f).QueryCostAtMost cost (a + b) := by
  induction c generalizing a with
  | pure x => exact (free_mono cost (hf x) (by omega))
  | query q k ih =>
    refine ⟨by have := hc.1; omega, fun r ↦ ?_⟩
    have := ih r (hc.2 r)
    rwa [show a - cost q + b = a + b - cost q by have := hc.1; omega] at this
where
  free_mono (cost : Q → ℕ) {c : Rpm.Free Q A β} {a b : ℕ} (h : c.QueryCostAtMost cost a)
      (hab : a ≤ b) : c.QueryCostAtMost cost b := by
    induction c generalizing a b with
    | pure x => trivial
    | query q k ih => exact ⟨by have := h.1; omega, fun r ↦ ih r (h.2 r) (by omega)⟩

end Free


section Free2

variable {Q : Type} {A : Q → Type} {α β : Type}

/-- A bind whose first part is within a budget costs at most the budget plus the rest. -/
theorem free_within_bind (cost : Q → ℕ) {c : Rpm.Free Q A α} {f : α → Rpm.Free Q A β}
    {budget e : ℕ} {next : α → ℕ → Prop}
    (hc : c.QueryCostWithin cost budget next)
    (hf : ∀ x rest, next x rest → (f x).QueryCostAtMost cost (rest + e)) :
    (c >>= f).QueryCostAtMost cost (budget + e) := by
  induction c generalizing budget with
  | pure x => exact hf x budget hc
  | query q k ih =>
    refine ⟨by have := hc.1; omega, fun r ↦ ?_⟩
    have := ih r (hc.2 r)
    rwa [show budget - cost q + e = budget + e - cost q by have := hc.1; omega] at this

end Free2

/-- Lifting coins before a computation adds no query cost. -/
theorem liftCoins_bind {α β : Type} (cost : Rpm.Query → ℕ) (hc : ∀ n, cost (.coin n) = 0)
    (c : Rpm.Coins α) (g : α → Rpm.Comp β) (B : ℕ)
    (hg : ∀ x, (g x).QueryCostAtMost cost B) :
    (Rpm.liftCoins c >>= g).QueryCostAtMost cost B := by
  induction c with
  | pure a => exact hg a
  | query n k ih =>
    refine ⟨by rw [hc]; omega, fun r ↦ ?_⟩
    rw [hc, Nat.sub_zero]
    exact ih r

/-! ## The model's computations in VCVio -/

/-- A pure free computation is a pure oracle computation. -/
theorem toOracleComp_free_pure {α : Type} (a : α) :
    Rpm.toOracleComp (Rpm.Free.pure a : Rpm.Comp α) = pure a := rfl

/-- A bind of free computations is a bind of oracle computations. -/
theorem toOracleComp_free_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    Rpm.toOracleComp (Rpm.Free.bind c f) = Rpm.toOracleComp c >>= fun a ↦ Rpm.toOracleComp (f a) :=
  Rpm.toOracleComp_bind c f

/-- A permutation query within the budget keeps the simulation's cost bound for its continuation. -/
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

/-! ## Coins -/

/-- **Every value the coin computation can return satisfies `P`.** -/
def AllOut {α : Type} (P : α → Prop) : Rpm.Coins α → Prop
  | .pure a => P a
  | .query _ k => ∀ i, AllOut P (k i)

namespace AllOut

variable {α β : Type}

/-- A monotone predicate carries over to all coin outcomes. -/
theorem mono {P Q : α → Prop} (h : ∀ a, P a → Q a) : ∀ {c : Rpm.Coins α}, AllOut P c → AllOut Q c
  | .pure a, hc => h a hc
  | .query _ _, hc => fun i ↦ mono h (hc i)

/-- A pure coin computation satisfies a predicate its value does. -/
theorem pure' {P : α → Prop} {a : α} (h : P a) : AllOut P (pure a : Rpm.Coins α) := h

/-- A bind of coin computations whose results satisfy their predicates satisfies the last one. -/
theorem bind {P : α → Prop} {Q : β → Prop} {f : α → Rpm.Coins β} :
    ∀ {c : Rpm.Coins α}, AllOut P c → (∀ a, P a → AllOut Q (f a)) → AllOut Q (c >>= f)
  | .pure a, hc, hf => hf a hc
  | .query _ _, hc, hf => fun i ↦ bind (hc i) hf

/-- A map of coin computations satisfies a predicate when the mapped values do. -/
theorem map {P : β → Prop} (f : α → β) {c : Rpm.Coins α} (hc : AllOut (fun a ↦ P (f a)) c) :
    AllOut P (f <$> c) := by
  rw [map_eq_bind_pure_comp]
  exact hc.bind fun a ha ↦ pure' ha

end AllOut

/-- Every coin computation has only outcomes satisfying `True`. -/
theorem allOut_true {α : Type} : ∀ c : Rpm.Coins α, AllOut (fun _ ↦ True) c
  | .pure _ => trivial
  | .query _ k => fun i ↦ allOut_true (k i)

/-- **Coins in the model** leave the edges and return a value that fits. -/
theorem lazy_coins {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Coins α}, AllOut P c →
      ∀ (E : Common.PermutationEdges KeccakState) (r : α × Common.PermutationEdges KeccakState),
        r ∈ support ((simulateQ Common.lazyRandomPermutationOracles
          (Rpm.toOracleComp (Rpm.liftCoins c))).run E) → r.2 = E ∧ P r.1
  | .pure a, hc, E, r, hr => by
    have : Rpm.toOracleComp (Rpm.liftCoins (Rpm.Free.pure a : Rpm.Coins α)) = pure a := rfl
    rw [this] at hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨rfl, hc⟩
  | .query n k, hc, E, r, hr => by
    have : Rpm.toOracleComp (Rpm.liftCoins (Rpm.Free.query n k : Rpm.Coins α)) =
        liftM (Common.RandomPermutationOracles.query (.inl n)) >>= fun u ↦
          Rpm.toOracleComp (Rpm.liftCoins (k u)) := rfl
    rw [this] at hr
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨s, hs, hr⟩ := hr
    have hs2 : s.2 = E := by
      simp only [Common.lazyRandomPermutationOracles] at hs
      simp at hs
      obtain ⟨u, rfl⟩ := hs
      rfl
    rw [hs2] at hr
    exact lazy_coins (hc s.1) E r hr

open scoped ENNReal in
/-- **A common draw, three ways**: if every possible outcome of a first part leaves the first
computation's event at most the sum of the two others', the whole is. -/
theorem lazy_bind_le_add {α β γ δ : Type} (X : OracleComp Common.RandomPermutationOracles α)
    (f : α → OracleComp Common.RandomPermutationOracles β)
    (g : α → OracleComp Common.RandomPermutationOracles γ)
    (k : α → OracleComp Common.RandomPermutationOracles δ) (p : β → Prop) (q : γ → Prop)
    (r : δ → Prop) (E : Common.PermutationEdges KeccakState)
    (h : ∀ s ∈ support ((simulateQ Common.lazyRandomPermutationOracles X).run E),
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (f s.1)).run' s.2}[p y] ≤
        Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (g s.1)).run' s.2}[q y] +
          Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (k s.1)).run' s.2}[r y]) :
    Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (X >>= f)).run' E}[p y] ≤
      Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (X >>= g)).run' E}[q y] +
        Pr{let y ← (simulateQ Common.lazyRandomPermutationOracles (X >>= k)).run' E}[r y] := by
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  have := prEvent_bind_le_add_of_forall_le_of_support
    ((simulateQ Common.lazyRandomPermutationOracles X).run E) _ _ _ p q r h
  simpa only [StateT.run'_eq, bind_assoc, map_bind] using this

/-! ## Computations over the two calls -/

/-- A simulated Keccak call computation is forward only. -/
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

/-- The first component of an adversary then a verifier is the adversary and simulated verifier. -/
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
