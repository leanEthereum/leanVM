module

public import LeanVM.Pcs.Zk.Hybrids
public import LeanVM.Protocol.Compile.Rom.Encoding
public import Common.Prob
import Common.Keccak

/-!
# The freshness flag of the Merkle-lazy world

The Merkle-lazy world is read with one state, the simulator's and the two random oracles'
(`flatImpl`), and a flag beside it (`withFlag`) that a step of the simulated permutation raises
(`violation`) when

* a fresh forward answer has the capacity of an earlier input or answer, of its own input or of
  the initial state, or is an answer of `F` whose challenge is zero;
* a fresh inverse answer has the capacity of an earlier input or answer, of its own query or of
  the initial state.

`flag_le`: a computation of at most `N` calls of the permutation raises the flag with probability
at most `N (2^-192 + (2 N + 2) / 2^512)`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The run with one state -/

/-- The state of the Merkle-lazy world: the simulator's, and the cache of the two random
oracles. -/
abbrev RomState : Type := RomSim × RomCache

/-- **The Merkle-lazy game's oracles with one state**: `lazyImpl plainBase`, its two states
paired. -/
noncomputable def flatImpl : QueryImpl LSpec (StateT RomState ProbComp) := fun t ↦
  StateT.mk fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((lazyImpl plainBase t).run s.1).run s.2

/-- A run with one state is the run with the two states, paired. -/
theorem run_simulateQ_flatImpl {α : Type} (X : OracleComp LSpec α) (s : RomState) :
    (simulateQ flatImpl X).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$>
        ((simulateQ (lazyImpl plainBase) X).run s.1).run s.2 := by
  induction X using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind, flatImpl, StateT.run_mk, bind_map_left, ih]

/-- The first state: the simulator's, and no answer. -/
def romInit : RomState := (Common.SimState.init Common.KState.zero, ∅)

/-- **The Merkle-lazy world is the run with one state.** -/
theorem lazyWorld_eq_flat (late : Bool) (pick : Picker)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorld late pick distinguisher =
      (simulateQ flatImpl (lazyGame late pick distinguisher)).run' romInit := by
  simp only [lazyWorld, runRom, StateT.run'_eq, run_simulateQ_flatImpl, Functor.map_map, romInit,
    StateT.run_map]

/-! ## A flag beside the state -/

section Flag

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}

/-- **An implementation with a flag beside its state**, raised by a step from `s` to `s'` with
`viol s s'`, and never lowered. -/
def withFlag (impl : QueryImpl spec (StateT σ ProbComp)) (viol : σ → σ → Bool) :
    QueryImpl spec (StateT (σ × Bool) ProbComp) := fun t ↦
  StateT.mk fun s ↦ (fun r ↦ (r.1, (r.2, s.2 || viol s.1 r.2))) <$> (impl t).run s.1

/-- The flag changes no run. -/
theorem run_simulateQ_withFlag (impl : QueryImpl spec (StateT σ ProbComp)) (viol : σ → σ → Bool)
    (X : OracleComp spec α) (s : σ × Bool) :
    (fun r ↦ (r.1, r.2.1)) <$> (simulateQ (withFlag impl viol) X).run s =
      (simulateQ impl X).run s.1 := by
  induction X using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind, withFlag, StateT.run_mk, bind_map_left, ih]

end Flag

/-! ## The violations of a step -/

/-- A capacity is used by the edges: it is the initial state's, or that of an input or of an
answer. -/
def capUsed (edges : Common.PermutationEdges Common.KState) (cap : Common.KCap) : Bool :=
  decide (cap = Common.KState.zero.2) ||
    edges.any fun e ↦ decide (e.1.2 = cap) || decide (e.2.2 = cap)

/-- **A step of the simulated permutation violates freshness.** The step adds the edge `(x, y)`,
and either `F` answered it, and the capacity of `y` is used or that of `x`, or the challenge of
`y` is zero; or it extended a rooted path, and the capacity of `y` is used or that of `x`; or it
is an inverse answer, and the capacity of `x` is used or that of `y`. -/
def violation (s s' : RomState) : Bool :=
  match s'.1.edges with
  | (x, y) :: older =>
    decide (older = s.1.edges) &&
      (if (s.2 (.inr x)).isNone && decide (s'.2 (.inr x) = some y) then
        capUsed s.1.edges y.2 || decide (y.2 = x.2) || decide (challengeOf (KState.ofRpm y) = 0)
      else if s'.1.chains.length ≠ s.1.chains.length then
        capUsed s.1.edges y.2 || decide (y.2 = x.2)
      else capUsed s.1.edges x.2 || decide (x.2 = y.2))
  | [] => false

/-- **The cost of a call in calls of the permutation**: one for `π` and for `π⁻¹`. -/
def piCost : LSpec.Domain → Nat
  | .inl (.inr (.inr _)) => 1
  | _ => 0


/-! ## Uniform draws -/

section Uniform

variable {α β : Type}

/-- A union bound over a list of values. -/
theorem prEvent_mem_list_le (mx : ProbComp α) (f : α → β) (ε : ℝ≥0∞)
    (h : ∀ b, Pr{let x ← mx}[f x = b] ≤ ε) :
    ∀ l : List β, Pr{let x ← mx}[f x ∈ l] ≤ l.length * ε
  | [] => by simp
  | b :: l => by
    calc Pr{let x ← mx}[f x ∈ b :: l]
        = Pr{let x ← mx}[f x = b ∨ f x ∈ l] := by simp only [List.mem_cons]
      _ ≤ Pr{let x ← mx}[f x = b] + Pr{let x ← mx}[f x ∈ l] := prEvent_or_le _ _ _
      _ ≤ ε + l.length * ε := add_le_add (h b) (prEvent_mem_list_le mx f ε h l)
      _ = (b :: l).length * ε := by rw [List.length_cons]; push_cast; ring

/-- The second component of a uniform pair takes each value with probability `1 / |C|`. -/
theorem prEvent_uniform_snd_eq {A C : Type} [Fintype A] [Fintype C] [DecidableEq C] [Nonempty A]
    [SampleableType (A × C)] (k : C) :
    Pr{let u ← $ᵗ (A × C)}[u.2 = k] = (Fintype.card C : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  have hf : (Finset.univ.filter fun u : A × C ↦ u.2 = k) = Finset.univ ×ˢ {k} := by
    ext ⟨a, c⟩; simp [eq_comm]
  have hA : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hf, Finset.card_product, Finset.card_univ, Finset.card_singleton, mul_one,
    Fintype.card_prod, Nat.cast_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hA) (Or.inl (ENNReal.natCast_ne_top _)), mul_right_comm,
    ENNReal.inv_mul_cancel hA (ENNReal.natCast_ne_top _), one_mul]

end Uniform

/-- **A uniform capacity is rarely used**: by at most `2 |edges| + 2` values out of `2^512`. -/
theorem prEvent_capUsed_le {A : Type} [Fintype A] [Nonempty A]
    [SampleableType (A × Common.KCap)] (edges : Common.PermutationEdges Common.KState)
    (k : Common.KCap) :
    Pr{let u ← $ᵗ (A × Common.KCap)}[(capUsed edges u.2 || decide (u.2 = k)) = true] ≤
      ((2 * edges.length + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  let bad : List Common.KCap :=
    k :: Common.KState.zero.2 :: (edges.map (·.1.2) ++ edges.map (·.2.2))
  have hmono : Pr{let u ← $ᵗ (A × Common.KCap)}[(capUsed edges u.2 || decide (u.2 = k)) = true] ≤
      Pr{let u ← $ᵗ (A × Common.KCap)}[u.2 ∈ bad] := by
    refine prEvent_mono _ _ _ fun u hu ↦ ?_
    simp only [capUsed, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hu
    simp only [bad, List.mem_cons, List.mem_append, List.mem_map]
    rcases hu with (h | ⟨e, he, h | h⟩) | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e, he, h⟩))
    · exact Or.inl h
  refine hmono.trans ((prEvent_mem_list_le _ _ _ (fun b ↦ (prEvent_uniform_snd_eq b).le) bad).trans
    (le_of_eq ?_))
  have hlen : bad.length = 2 * edges.length + 2 := by
    simp only [bad, List.length_cons, List.length_append, List.length_map]; omega
  rw [hlen, Common.card_kCap, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]

/-- As many states on bytes as on lanes satisfy a predicate of the lanes. -/
theorem card_filter_ofRpm (p : KeccakState → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u : Common.KState ↦ p (KState.ofRpm u)).card =
      (Finset.univ.filter p).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (stateEquiv.symm.subtypeEquiv fun u ↦ by rw [stateEquiv_symm_apply])

/-- **A uniform state has a zero challenge with probability `2^-192`.** -/
theorem prEvent_challenge_zero :
    Pr{let u ← $ᵗ Common.KState}[challengeOf (KState.ofRpm u) = 0] = (2 : ℝ≥0∞)⁻¹ ^ 192 := by
  rw [SampleableType.prEvent_uniformSample]
  have h := Rom.sum_challengeOf_div fun c ↦ Rom.ind (c = 0)
  have h1 : (∑ c : E, Rom.ind (c = 0)) = 1 := by
    rw [Finset.sum_eq_single (0 : E) (fun b _ hb ↦ Rom.ind_of_not hb) (by simp)]
    exact Rom.ind_of rfl
  have h2 : (∑ u : KeccakState, Rom.ind (challengeOf u = 0)) =
      ((Finset.univ.filter fun v : KeccakState ↦ challengeOf v = 0).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun u _ ↦ by unfold Rom.ind; split_ifs <;> simp
  rw [h1, h2, E.card] at h
  rw [card_filter_ofRpm fun v ↦ challengeOf v = 0, Fintype.card_congr stateEquiv.symm, h,
    one_div, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow]

/-! ## The steps of the simulated permutation -/

/-- **`F` was asked at recorded inputs only.** -/
def FKeys (s : RomState) : Prop := ∀ x, s.2 (.inr x) ≠ none → x ∈ s.1.edges.map Prod.fst

/-- The simulator's step on a permutation query, against the two random oracles. -/
noncomputable abbrev simStep (q : Common.PermutationQuery Common.KState) (s : RomState) :
    ProbComp ((Common.KState × RomSim) × RomCache) :=
  (simulateQ HFS.romImpl
    ((Common.simulator2 (Msg := Bytes) Common.keccakPadding q).run s.1)).run s.2

/-- **The forms of a step of the simulator** on a query: an answer it holds; a fresh answer of
`F`, rooted or not; a fresh answer at the end of a padded path, its digest that of `H`; a fresh
inverse answer. -/
inductive StepForm (s : RomState) : Common.PermutationQuery Common.KState →
    ProbComp ((Common.KState × RomSim) × RomCache) → Prop
  | hit (x a : Common.KState) (h : Common.forwardLookup s.1.edges x = some a) :
      StepForm s (.forward x) (pure ((a, s.1), s.2))
  | hitInv (y a : Common.KState) : StepForm s (.inverse y) (pure ((a, s.1), s.2))
  | fresh (x : Common.KState)
      (chains : Common.KState → List (Common.KState × List Common.KBlock))
      (hy : Common.forwardLookup s.1.edges x = none) (hc : s.2 (.inr x) = none)
      (hch : ∀ u, chains u = s.1.chains ∨ ∃ path, chains u = (u, path) :: s.1.chains) :
      StepForm s (.forward x) (($ᵗ Common.KState) >>= fun u ↦
        pure ((u, ⟨(x, u) :: s.1.edges, chains u⟩), s.2.cacheQuery (.inr x) u))
  | hashed (x : Common.KState) (m : Bytes) (r : Common.KState) (β : List Common.KBlock)
      (hy : Common.forwardLookup s.1.edges x = none) (hc : s.2 (.inr x) = none)
      (hch : Common.chainOf s.1.chains x = some (r, β))
      (hm : Common.keccakPadding.unpad (β ++ [Common.blockTo r x]) = some m) :
      StepForm s (.forward x) (Common.roStep (hs := HFS) (.inl m) s.2 >>= fun w ↦
        ($ᵗ (Common.KRest × Common.KCap)) >>= fun ec ↦
          pure ((((w.1, ec.1), ec.2), ⟨(x, ((w.1, ec.1), ec.2)) :: s.1.edges,
            (((w.1, ec.1), ec.2), β ++ [Common.blockTo r x]) :: s.1.chains⟩), w.2))
  | inverse (y : Common.KState) (hy : Common.inverseLookup s.1.edges y = none) :
      StepForm s (.inverse y) (($ᵗ Common.KState) >>= fun x ↦
        pure ((x, ⟨(x, y) :: s.1.edges, s.1.chains⟩), s.2))

/-- A step of the simulator has one of the forms. -/
theorem simStep_form (q : Common.PermutationQuery Common.KState) (s : RomState) (hF : FKeys s) :
    StepForm s q (simStep q s) := by
  cases q with
  | inverse y =>
    simp only [simStep, Common.simulator2, StateT.run_mk]
    split
    · simp only [simulateQ_pure, StateT.run_pure]
      exact .hitInv y _
    · next hy =>
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_romImpl_liftM_run, simulateQ_pure,
        StateT.run_pure, bind_map_left]
      exact .inverse y hy
  | forward x =>
    simp only [simStep, Common.simulator2, StateT.run_mk]
    split
    · next a ha =>
      simp only [simulateQ_pure, StateT.run_pure]
      exact .hit x a ha
    · next hy =>
      have hc : s.2 (.inr x) = none := by
        by_contra h
        exact Common.fwdLookup_eq_none_iff.mp hy (hF x h)
      split
      · next r β hch =>
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
        rcases hm : Common.keccakPadding.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [Common.rootedAnswer2_run_none _ hm, Common.roStep_of_none hc]
          simp only [bind_assoc, pure_bind]
          exact .fresh x (fun u ↦ (u, β ++ [Common.blockTo r x]) :: s.1.chains) hy hc
            fun u ↦ Or.inr ⟨_, rfl⟩
        · rw [Common.rootedAnswer2_run_some _ hm]
          simp only [bind_assoc, pure_bind]
          exact .hashed x m r β hy hc hch hm
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          Common.fQuery_run]
        rw [Common.roStep_of_none hc]
        simp only [bind_assoc, pure_bind]
        exact .fresh x (fun _ ↦ s.1.chains) hy hc fun _ ↦ Or.inl rfl

/-- A step that keeps the edges violates nothing. -/
theorem violation_of_edges_eq {s s' : RomState} (h : s'.1.edges = s.1.edges) :
    violation s s' = false := by
  unfold violation
  split
  · next x y older heq =>
    have hne : older ≠ s.1.edges := fun e ↦ by
      have := congrArg List.length (heq.symm.trans h)
      rw [e] at this
      simp at this
    simp [hne]
  · rfl

/-- The violation of a fresh answer of `F`. -/
theorem violation_fresh {s : RomState} {x : Common.KState} (hc : s.2 (.inr x) = none)
    (chains : List (Common.KState × List Common.KBlock)) (u : Common.KState) :
    violation s (⟨(x, u) :: s.1.edges, chains⟩, s.2.cacheQuery (.inr x) u) =
      (capUsed s.1.edges u.2 || decide (u.2 = x.2) ||
        decide (challengeOf (KState.ofRpm u) = 0)) := by
  simp [violation, hc]

/-- The violation of a fresh answer at the end of a padded path. -/
theorem violation_hashed {s : RomState} {x : Common.KState} (hc : s.2 (.inr x) = none)
    {c : RomCache} (hcx : c (.inr x) = none) (path : List Common.KBlock) (y : Common.KState) :
    violation s (⟨(x, y) :: s.1.edges, (y, path) :: s.1.chains⟩, c) =
      (capUsed s.1.edges y.2 || decide (y.2 = x.2)) := by
  simp [violation, hc, hcx]

/-- The violation of a fresh inverse answer. -/
theorem violation_inverse (s : RomState) (x y : Common.KState) :
    violation s (⟨(x, y) :: s.1.edges, s.1.chains⟩, s.2) =
      (capUsed s.1.edges x.2 || decide (x.2 = y.2)) := by
  rcases h : s.2 (.inr x) with _ | u <;> simp [violation, h]

/-- **A step of the simulator rarely violates freshness.** -/
theorem prEvent_violation_simStep (q : Common.PermutationQuery Common.KState) (s : RomState)
    (hF : FKeys s) :
    Pr{let v ← simStep q s}[violation s (v.1.2, v.2) = true] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 192 + ((2 * s.1.edges.length + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
  have hform := simStep_form q s hF
  generalize simStep q s = step at hform
  cases hform with
  | hit x a h => simp [violation_of_edges_eq]
  | hitInv y a => simp [violation_of_edges_eq]
  | fresh x chains hy hc hch =>
    rw [bind_pure_comp, prEvent_map]
    simp only [violation_fresh hc, Bool.or_eq_true (_ || _), decide_eq_true_eq]
    rw [add_comm]
    exact (prEvent_or_le _ _ _).trans
      (add_le_add (prEvent_capUsed_le _ _) prEvent_challenge_zero.le)
  | hashed x m r β hy hc hch hm =>
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
    obtain ⟨-, -, hrest⟩ := Common.roStep_support _ _ hw
    have hwx : w.2 (.inr x) = none := by rw [hrest _ (by simp), hc]
    rw [bind_pure_comp, prEvent_map]
    simp only [violation_hashed hc hwx]
    exact (prEvent_capUsed_le _ _).trans le_add_self
  | inverse y hy =>
    rw [bind_pure_comp, prEvent_map]
    simp only [violation_inverse]
    exact (prEvent_capUsed_le _ _).trans le_add_self

/-- A step of the simulator keeps `FKeys` and adds at most one edge. -/
theorem simStep_support (q : Common.PermutationQuery Common.KState) (s : RomState)
    (hF : FKeys s) {v : (Common.KState × RomSim) × RomCache} (hv : v ∈ support (simStep q s)) :
    FKeys (v.1.2, v.2) ∧ v.1.2.edges.length ≤ s.1.edges.length + 1 := by
  have hform := simStep_form q s hF
  generalize simStep q s = step at hform hv
  cases hform with
  | hit x a h =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨hF, Nat.le_succ _⟩
  | hitInv y a =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨hF, Nat.le_succ _⟩
  | fresh x chains hy hc hch =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨u, -, rfl⟩ := hv
    refine ⟨fun x' hx' ↦ ?_, le_of_eq (List.length_cons)⟩
    by_cases hxx : x' = x
    · simp [hxx]
    · dsimp only at hx' ⊢
      rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hxx)] at hx'
      exact List.mem_map.mpr (by
        obtain ⟨e, he, hex⟩ := List.mem_map.mp (hF x' hx')
        exact ⟨e, List.mem_cons_of_mem _ he, hex⟩)
  | hashed x m r β hy hc hch hm =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨w, hw, ec, -, rfl⟩ := hv
    obtain ⟨-, -, hrest⟩ := Common.roStep_support _ _ hw
    refine ⟨fun x' hx' ↦ ?_, le_of_eq (List.length_cons)⟩
    rw [hrest _ (by simp)] at hx'
    obtain ⟨e, he, hex⟩ := List.mem_map.mp (hF x' hx')
    exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, hex⟩
  | inverse y hy =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨x, -, rfl⟩ := hv
    refine ⟨fun x' hx' ↦ ?_, le_of_eq (List.length_cons)⟩
    obtain ⟨e, he, hex⟩ := List.mem_map.mp (hF x' hx')
    exact List.mem_map.mpr ⟨e, List.mem_cons_of_mem _ he, hex⟩

/-! ## The steps of the game -/

/-- A call of the permutation, with one state, is the simulator's step on bytes. -/
theorem flatImpl_perm_run (q : Common.PermutationQuery KeccakState) (s : RomState) :
    (flatImpl (.inl (.inr (.inr q)))).run s =
      (fun v ↦ (KState.ofRpm v.1.1, (v.1.2, v.2))) <$> simStep (permQueryToRpm q) s := by
  simp [flatImpl, lazyImpl, plainBase, toRSpec, relP, Common.advImpl2, simStep]

/-- A call that is not of the permutation keeps the simulator's state and the answers of `F`. -/
theorem flatImpl_other (t : LSpec.Domain) (ht : piCost t = 0) (s : RomState)
    {r : LSpec.Range t × RomState} (hr : r ∈ support ((flatImpl t).run s)) :
    r.2.1 = s.1 ∧ ∀ x, r.2.2 (.inr x) = s.2 (.inr x) := by
  rcases t with (n | data | q) | (⟨data, digest⟩ | leaves)
  · simp [flatImpl, lazyImpl, plainBase, toRSpec, Common.advImpl2] at hr
    obtain ⟨a, b, hab, rfl⟩ := hr
    simp [unifFwdImpl] at hab
    obtain ⟨-, rfl⟩ := hab
    exact ⟨rfl, fun _ ↦ rfl⟩
  · simp [flatImpl, lazyImpl, plainBase, toRSpec, Common.advImpl2] at hr
    obtain ⟨a, b, hab, rfl⟩ := hr
    rcases h : s.2 (Sum.inl data) with _ | u
    · rw [h] at hab
      simp at hab
      obtain ⟨-, rfl⟩ := hab
      exact ⟨rfl, fun x ↦ QueryCache.cacheQuery_of_ne _ _ (by simp)⟩
    · rw [h] at hab
      simp at hab
      obtain ⟨-, rfl⟩ := hab
      exact ⟨rfl, fun _ ↦ rfl⟩
  · simp [piCost] at ht
  · simp [flatImpl, lazyImpl, plainBase] at hr
    subst hr
    exact ⟨rfl, fun x ↦ QueryCache.cacheQuery_of_ne _ _ (by simp)⟩
  · simp [flatImpl, lazyImpl, plainBase] at hr
    subst hr
    exact ⟨rfl, fun _ ↦ rfl⟩

/-- A call of the permutation costs one, and no other call costs. -/
theorem exists_perm_of_piCost_ne_zero {t : LSpec.Domain} (ht : piCost t ≠ 0) :
    ∃ q, t = .inl (.inr (.inr q)) := by
  rcases t with (n | data | q) | (⟨data, digest⟩ | leaves)
  · exact absurd rfl ht
  · exact absurd rfl ht
  · exact ⟨q, rfl⟩
  · exact absurd rfl ht
  · exact absurd rfl ht

/-- A step of the game keeps `FKeys` and adds at most its cost of edges. -/
theorem flatImpl_step (t : LSpec.Domain) (s : RomState) (hF : FKeys s)
    {r : LSpec.Range t × RomState} (hr : r ∈ support ((flatImpl t).run s)) :
    FKeys r.2 ∧ r.2.1.edges.length ≤ s.1.edges.length + piCost t := by
  by_cases ht : piCost t = 0
  · obtain ⟨h1, h2⟩ := flatImpl_other t ht s hr
    refine ⟨fun x hx ↦ ?_, by rw [h1]; omega⟩
    rw [h2] at hx
    rw [h1]
    exact hF x hx
  · obtain ⟨q, rfl⟩ := exists_perm_of_piCost_ne_zero ht
    rw [flatImpl_perm_run, support_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact simStep_support _ s hF hv

/-- **A step of the game rarely violates freshness.** -/
theorem prEvent_violation_flatImpl (t : LSpec.Domain) (s : RomState) (hF : FKeys s) :
    Pr{let r ← (flatImpl t).run s}[violation s r.2 = true] ≤
      piCost t * ((2 : ℝ≥0∞)⁻¹ ^ 192 + ((2 * s.1.edges.length + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512) := by
  by_cases ht : piCost t = 0
  · rw [prEvent_eq_zero_of_forall_mem_support]
    · exact zero_le
    · intro r hr
      rw [violation_of_edges_eq (by rw [(flatImpl_other t ht s hr).1])]
      exact Bool.false_ne_true
  · obtain ⟨q, rfl⟩ := exists_perm_of_piCost_ne_zero ht
    rw [flatImpl_perm_run, prEvent_map, show piCost (.inl (.inr (.inr q))) = 1 from rfl,
      Nat.cast_one, one_mul]
    exact prEvent_violation_simStep _ s hF

/-! ## The flag is rarely raised -/

/-- A step of the flagged game is a step of the game, the flag raised at a violation. -/
theorem mem_support_withFlag {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}
    {impl : QueryImpl spec (StateT σ ProbComp)} {viol : σ → σ → Bool} {t : ι} {s : σ × Bool}
    {z : spec.Range t × (σ × Bool)} (hz : z ∈ support ((withFlag impl viol t).run s)) :
    ∃ r ∈ support ((impl t).run s.1), z = (r.1, (r.2, s.2 || viol s.1 r.2)) := by
  simp only [withFlag, StateT.run_mk, support_map, Set.mem_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, rfl⟩

/-- **The flag's probability**: a computation of at most `N` calls of the permutation raises the
flag with probability at most `N (2^-192 + (2 N + 2) / 2^512)`. -/
theorem flag_le {α : Type} (X : OracleComp LSpec α) (N : Nat)
    (hX : Common.QueryCostAtMost X piCost N) :
    Pr{let z ← (simulateQ (withFlag flatImpl violation) X).run (romInit, false)}[z.2.2 = true] ≤
      N * ((2 : ℝ≥0∞)⁻¹ ^ 192 + (2 * N + 2 : ℕ) / 2 ^ 512) := by
  have h := Common.prEvent_run_bad_le (withFlag flatImpl violation) (fun s ↦ s.2 = true)
    (fun s ↦ FKeys s.1) piCost (fun s ↦ s.1.1.edges.length) N
    ((2 : ℝ≥0∞)⁻¹ ^ 192 + ((2 * N + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512)
    (fun t s hs z hz ↦ ?_) (fun t s hs z hz ↦ ?_) (fun t s hs hb hN ↦ ?_) X N hX
    (romInit, false) ?_ ?_
  · simpa using h
  · obtain ⟨r, hr, rfl⟩ := mem_support_withFlag hz
    exact (flatImpl_step t s.1 hs hr).1
  · obtain ⟨r, hr, rfl⟩ := mem_support_withFlag hz
    exact (flatImpl_step t s.1 hs hr).2
  · have hb' : s.2 = false := by simpa using hb
    have hlen : ((2 * s.1.1.edges.length + 2 : ℕ) : ℝ≥0∞) ≤ ((2 * N + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 * s.1.1.edges.length + 2 ≤ 2 * N + 2 := by omega
      exact_mod_cast this
    simp only [withFlag, StateT.run_mk, prEvent_map, hb', Bool.false_or]
    refine (prEvent_violation_flatImpl t s.1 hs).trans ?_
    gcongr
  · intro x hx
    simp [romInit] at hx
  · simp [romInit, Common.SimState.init]

end LeanPcs.Zk

end
