module

public import LeanVM.Pcs.Zk.Step.RunIdealOpening
public import LeanVM.Pcs.Zk.Step.RunIdealPlant
public import LeanVM.Pcs.Zk.Step.RunIdealSample
public import LeanVM.Protocol.Compile.Rom.Complete

/-!
# The driver against the ideal driver

`driverLeIdeal_fixed`: the comparison of the two drivers on any script (`DriverLeIdeal` of
`RunIdealOpening.lean`), for a driver whose sponge holds at most `rateScalars` waiting scalars.
Without that bound the comparison fails: `absorb` permutes only a queue of exactly `rateScalars`
scalars, and the duplex input reads the first sixteen lanes of the queue, so from a longer queue
every nonce of a search asks `π` at one input and the search fails as its first try does.

* **The states** (`Sz`): at most `M` edges, `M` answers of `F` and `M + 1` rooted states. Calls
  of `H` and programmed points keep them (`piFree_runS`, for a computation that never calls `π`).
* **A call of `π` at a new input that `F` answers** (`fresh_call`): the answer is a uniform state,
  and unless its capacity is that of the input, of an edge, of an answer of `F` or of a rooted
  state (`callErr M`), every input with its last nine lanes is new and answered by `F`, and so
  are the other new inputs of the capacity of the input (`CallPost`).
* **A duplexing against an average** (`duplex_le`): what follows a duplexing at such an input is
  at most as likely as the average, over the uniform answer, of a bound on what follows it.
* **A proof-of-work search** (`search_le`): by induction on the nonces left, each a duplexing at a
  new input; a nonce passes with probability `2^-bits`, its challenge uniform given that.
* **The moves** (`step_send`, `step_sample`, `step_grind`, `step_commit`, `step_query`,
  `step_rows`), each against the ideal driver's (`StepLe`), and the script by induction
  (`driver_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open LeanPcs.Prover
open LeanPcs.Zk.Calls (cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after a draw -/

/-- An event computed after a draw, of probability at most `ε` for each possible value of the
draw, has probability at most `ε`. -/
theorem prEvent_bind_le_of_support {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
    {ε : ℝ≥0∞} (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ ε) :
    Pr{let b ← mx >>= f}[b] ≤ ε := by
  have h' := prEvent_bind_le_of_forall_le_of_support mx f (fun b ↦ b) (ε := ε)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using h'

/-- An event computed after a draw has the probability it has after a draw of the same law. -/
theorem prEvent_bind_of_evalDistEq {α : Type} {mx my : ProbComp α} (h : mx =ᵈ my)
    (f : α → ProbComp Prop) : Pr{let b ← mx >>= f}[b] = Pr{let b ← my >>= f}[b] := by
  have e := (h.bind_left f).prEvent_eq fun b ↦ b
  simpa only [id_map'] using e

/-- **An event after a uniform value is the average of the event after each value.** -/
theorem prEvent_uniform_bind {U : Type} [Fintype U] [SampleableType U] (G : U → ProbComp Prop) :
    Pr{let b ← ($ᵗ U) >>= G}[b] = (∑ u, Pr{let b ← G u}[b]) / Fintype.card U := by
  rw [prEvent_bind_eq_tsum_prEvent, tsum_fintype, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [SampleableType.prEvent_uniformSample_eq_singleton]

/-- **An event after a uniform value against an average.** If the event after a value outside
`bad` has probability at most `a u + η`, the event after a uniform value has probability at most
the average of `a`, `η`, and the probability of `bad`. -/
theorem prEvent_uniform_bind_le {U : Type} [Fintype U] [Nonempty U] [SampleableType U]
    (K : U → ProbComp Prop) (a : U → ℝ≥0∞) (bad : U → Prop) {η : ℝ≥0∞}
    (h : ∀ u, ¬bad u → Pr{let b ← K u}[b] ≤ a u + η) :
    Pr{let b ← ($ᵗ U) >>= K}[b] ≤
      (∑ u, a u) / Fintype.card U + η + Pr{let u ← $ᵗ U}[bad u] := by
  have hc0 : (Fintype.card U : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hct : (Fintype.card U : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (prEvent_bind_le_sum ($ᵗ U) K (fun w u ↦ w = u ∧ ¬bad w) (fun u ↦ a u + η)
    (δ := (Fintype.card U : ℝ≥0∞)⁻¹) (ε := Pr{let u ← $ᵗ U}[bad u]) (fun u ↦ ?_) ?_
    fun w _ u hR ↦ ?_).trans (add_le_add (le_of_eq ?_) le_rfl)
  · exact (prEvent_mono _ _ _ fun w hw ↦ hw.1).trans
      (SampleableType.prEvent_uniformSample_eq_singleton u).le
  · refine prEvent_mono _ _ _ fun w hw ↦ ?_
    by_contra hb
    exact hw ⟨w, rfl, hb⟩
  · obtain ⟨rfl, hb⟩ := hR
    exact h w hb
  · rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul, ENNReal.div_eq_inv_mul]

/-! ## The error of the comparison -/

/-- The error of the comparison of the two drivers, in `ℝ≥0∞`. -/
noncomputable def herr (M r : Nat) : ℝ≥0∞ := ENNReal.ofReal (hybridErr M r)

/-- **The error of a call of `π`** from states of size `M`: the capacity of the answer is that of
the input, of an edge, of an answer of `F` or of a rooted state. -/
noncomputable def callErr (M : Nat) : ℝ≥0∞ := ((3 * M + 2 : ℕ) : ℝ≥0∞) / 2 ^ 512

theorem callErr_mono {M M' : Nat} (h : M ≤ M') : callErr M ≤ callErr M' :=
  ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _

/-- Two terms over two denominators and the same of a smaller budget, the denominators being
any. -/
theorem herr_step_real (D₁ D₂ a b x y r' r : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (h1 : a + x ≤ y)
    (h2 : b + r' ≤ r) : a / D₁ + b / D₂ + (x / D₁ + r' / D₂) ≤ y / D₁ + r / D₂ := by
  have e : a / D₁ + b / D₂ + (x / D₁ + r' / D₂) = (a + x) / D₁ + (b + r') / D₂ := by ring
  rw [e]
  exact add_le_add (div_le_div_of_nonneg_right h1 hD₁.le) (div_le_div_of_nonneg_right h2 hD₂.le)

/-- **Errors paid from the budget**: `a / 2^512` and `b / 2^320`, then the error from states of
size `M'` with a budget `r'`, are within the error from states of size `M` with a budget `r`. -/
theorem herr_step {a b M r M' r' : Nat}
    (h1 : a + r' * (3 * M' + 3 * r' + 4) ≤ r * (3 * M + 3 * r + 4)) (h2 : b + r' ≤ r) :
    (a : ℝ≥0∞) / 2 ^ 512 + (b : ℝ≥0∞) / 2 ^ 320 + herr M' r' ≤ herr M r := by
  have h0 : (0 : ℝ) ≤ hybridErr M' r' := by
    unfold hybridErr
    positivity
  rw [natCast_div_two_pow, natCast_div_two_pow, herr, herr,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) h0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1' : (a : ℝ) + (r' : ℝ) * (3 * M' + 3 * r' + 4) ≤ (r : ℝ) * (3 * M + 3 * r + 4) := by
    exact_mod_cast h1
  have h2' : (b : ℝ) + r' ≤ r := by exact_mod_cast h2
  unfold hybridErr
  exact herr_step_real _ _ _ _ _ _ _ _ (by positivity) (by positivity) h1' h2'

/-- The error grows with the size of the states and the budget together, and with the budget. -/
theorem herr_mono {M r M' r' : Nat} (h : M' + r' ≤ M + r) (hr : r' ≤ r) :
    herr M' r' ≤ herr M r := by
  have h' := herr_step (a := 0) (b := 0) (M := M) (r := r) (M' := M') (r' := r')
    (by rw [Nat.zero_add]; exact Nat.mul_le_mul hr (by omega)) (by omega)
  rwa [Nat.cast_zero, ENNReal.zero_div, ENNReal.zero_div, zero_add, zero_add] at h'

/-- **A call of `π` is paid from the budget.** -/
theorem herr_call {M r : Nat} (hr : 1 ≤ r) : herr (M + 1) (r - 1) + callErr M ≤ herr M r := by
  obtain ⟨t, rfl⟩ : ∃ t, r = t + 1 := ⟨r - 1, by omega⟩
  have h' := herr_step (a := 3 * M + 2) (b := 0) (M := M) (r := t + 1) (M' := M + 1) (r' := t)
    (Nat.le.intro (k := 3 * t + 5) (by ring)) (by omega)
  rw [Nat.cast_zero, ENNReal.zero_div, add_zero] at h'
  rw [Nat.add_sub_cancel, add_comm]
  exact h'

/-! ## The states -/

/-- **The states have size at most `M`, for the comparison**: the simulator holds at most `M`
edges and `M + 1` rooted states, and `F` at most `M` answers. -/
def Sz (M : Nat) (s : RomSim) (c : RomCache) : Prop :=
  s.edges.length ≤ M ∧
    (∃ L : List Common.SState, L.length ≤ M ∧ ∀ x : Common.SState, c (.inr x) ≠ none → x ∈ L) ∧
      s.chains.length ≤ M + 1

theorem Sz.mono {M M' : Nat} {s : RomSim} {c : RomCache} (h : Sz M s c) (hM : M ≤ M') :
    Sz M' s c :=
  ⟨h.1.trans hM, h.2.1.imp fun _ hL ↦ ⟨hL.1.trans hM, hL.2⟩, h.2.2.trans (by omega)⟩

/-- States of size `N`, the rooted states counted, are so for the comparison. -/
theorem sz_of_sized3 {N : Nat} {s : RomSim} {c : RomCache} (h : Sized3 N s c) : Sz N s c := by
  obtain ⟨⟨he, L, hL, hk⟩, hch⟩ := h
  refine ⟨he, ⟨L.filterMap fun t : HFS.Domain ↦ match t with
    | .inl _ => none
    | .inr x => some x, (List.length_filterMap_le _ _).trans hL, fun x hx ↦ ?_⟩, hch⟩
  exact List.mem_filterMap.mpr ⟨.inr x, hk _ hx, rfl⟩

/-- The answers of `F` of two caches are the same. -/
def SameF (c c' : RomCache) : Prop := ∀ x : Common.SState, c' (.inr x) = c (.inr x)

theorem Sz.sameF {M : Nat} {s : RomSim} {c c' : RomCache} (h : Sz M s c) (hc : SameF c c') :
    Sz M s c' :=
  ⟨h.1, h.2.1.imp fun _ hL ↦ ⟨hL.1, fun x hx ↦ hL.2 x (by rwa [← hc x])⟩, h.2.2⟩

theorem FreshF.sameF {s : RomSim} {c c' : RomCache} {x : Common.SState} (h : FreshF s c x)
    (hc : SameF c c') : FreshF s c' x :=
  ⟨h.1, h.2.1, by rw [hc x]; exact h.2.2⟩

theorem SpFresh.sameF {s : RomSim} {c c' : RomCache} {sp : Sponge} (h : SpFresh s c sp)
    (hc : SameF c c') : SpFresh s c' sp := by
  unfold SpFresh at h ⊢
  split at h
  · exact fun x hx ↦ (h x hx).sameF hc
  · exact fun x hx hg ↦ (h x hx hg).sameF hc

/-! ## Computations that never call `π` -/

/-- **The cost of a call in calls of `π`**: one for a call of `π` or `π⁻¹`, none for the
others. -/
def permCost : LSpec.Domain → Nat
  | .inl (.inr (.inr _)) => 1
  | _ => 0

/-- A call that is not of `π` keeps the simulator and the answers of `F`. -/
theorem piFree_query (t : LSpec.Domain) (ht : permCost t = 0) (s : RomSim) (c : RomCache) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c), w.1.2 = s ∧ SameF c w.2 := by
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨rfl, fun x ↦ (Common.roStep_support _ c hv).2.2 (.inr x) (fun h ↦ by cases h)⟩
  · exact absurd ht Nat.one_ne_zero
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, fun x ↦ QueryCache.cacheQuery_of_ne c _ (fun h ↦ by cases h)⟩
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, fun _ ↦ rfl⟩

/-- **A computation that never calls `π` keeps the simulator and the answers of `F`.** -/
theorem piFree_runS {α : Type} (X : OracleComp LSpec α)
    (hX : Common.QueryCostAtMost X permCost 0) :
    ∀ (s : RomSim) (c : RomCache), ∀ w ∈ support (runS X s c), w.1.2 = s ∧ SameF c w.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro s c w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨rfl, fun _ ↦ rfl⟩
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro s c w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    obtain ⟨h1, h2⟩ := piFree_query t (Nat.le_zero.mp hX.1) s c v hv
    obtain ⟨h3, h4⟩ := ih v.1.1 ((hX.2 v.1.1).mono (Nat.sub_le _ _)) v.1.2 v.2 w hw
    exact ⟨h3.trans h1, fun x ↦ (h4 x).trans (h2 x)⟩

/-- A call of `H` is no call of `π`. -/
theorem permCost_hash (data : Bytes) : Common.QueryCostAtMost (lazyOps.hash data) permCost 0 :=
  Common.isWeightBound_query (spec := LSpec) permCost (.inl (.inr (.inl data)))

/-- The nodes of a tree are hashed with no call of `π`. -/
theorem levelsH_permCost : ∀ (k : Nat) (level : Array Digest320),
    Common.QueryCostAtMost (Prover.levelsH lazyOps.hash k level) permCost 0
  | 0, _ => cost_pure _ _
  | k + 1, level => by
    refine cost_bind (a := 2 ^ k * 0) (b := 0) ?_ (fun _ ↦ cost_bind
      (levelsH_permCost k _) (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
    have h := Calls.arrayMapM_cost (w := permCost) (fun j ↦ hashPairH lazyOps.hash
      (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) 0 (Array.range (2 ^ k))
      fun j _ ↦ permCost_hash _
    rw [Array.size_range] at h
    exact h

/-- A tree is built with no call of `π`. -/
theorem buildTreeH_permCost (height : Nat) (word : Word) :
    Common.QueryCostAtMost (Prover.buildTreeH lazyOps.hash height word) permCost 0 := by
  refine cost_bind (a := 2 ^ height * 0) (b := 0) ?_ (fun _ ↦ cost_bind
    (levelsH_permCost _ _) (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := permCost) (fun i ↦ hashLeafH lazyOps.hash (word i)) 0
    (Array.range (2 ^ height)) fun i _ ↦ permCost_hash _
  rw [Array.size_range] at h
  exact h

/-- Programmed points are no calls of `π`. -/
theorem forM_permCost {α : Type} (f : α → OracleComp LSpec PUnit)
    (hf : ∀ a, Common.QueryCostAtMost (f a) permCost 0) :
    ∀ l : List α, Common.QueryCostAtMost (l.forM f) permCost 0
  | [] => by simp [Common.isWeightBound_pure]
  | a :: l => by
    exact cost_bind (hf a) (fun _ ↦ forM_permCost f hf l) le_rfl

/-- The tree of a matrix has the height asked. -/
theorem height_of_mem_support_buildTreeH (height : Nat) (word : Word) :
    ∀ tree ∈ support (Prover.buildTreeH lazyOps.hash height word), tree.height = height := by
  intro tree htree
  rw [buildTreeH_eq, support_map] at htree
  obtain ⟨levels, -, rfl⟩ := htree
  rfl

/-! ## A call of `π` at a new input -/

/-- **The capacity of a state is that of an input, of an edge, of an answer of `F` among those
of a list, or of a rooted state.** -/
def CapHit (s : RomSim) (L : List Common.SState) (x₀ y : Common.SState) : Prop :=
  y.2 = x₀.2 ∨ (∃ x ∈ s.edges.map Prod.fst, y.2 = x.2) ∨ (∃ x ∈ L, y.2 = x.2) ∨
    ∃ r ∈ s.chains, y.2 = r.1.2

/-- **A uniform state has such a capacity with probability at most `callErr M`.** -/
theorem prEvent_capHit_le {M : Nat} {s : RomSim} {L : List Common.SState}
    (he : s.edges.length ≤ M) (hL : L.length ≤ M) (hch : s.chains.length ≤ M + 1)
    (x₀ : Common.SState) :
    Pr{let y ← $ᵗ Common.SState}[CapHit s L x₀ y] ≤ callErr M := by
  have h1 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.SState)
    (s.edges.map Prod.fst) (fun (x : Common.SState) (y : Common.SState) ↦ y.2 = x.2)
    (ε := 1 / 2 ^ 512) fun x _ ↦ prEvent_cap_eq x.2
  have h2 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.SState) L
    (fun (x : Common.SState) (y : Common.SState) ↦ y.2 = x.2) (ε := 1 / 2 ^ 512)
    fun x _ ↦ prEvent_cap_eq x.2
  have h3 := Common.Interactive.prEvent_exists_mem_list_le ($ᵗ Common.SState) s.chains
    (fun (r : Common.SState × List Common.SBlock) (y : Common.SState) ↦ y.2 = r.1.2)
    (ε := 1 / 2 ^ 512) fun r _ ↦ prEvent_cap_eq r.1.2
  refine (prEvent_or_le _ _ _).trans ((add_le_add (prEvent_cap_eq x₀.2)
    ((prEvent_or_le _ _ _).trans (add_le_add h1
      ((prEvent_or_le _ _ _).trans (add_le_add h2 h3))))).trans ?_)
  have hn : 1 + (s.edges.map Prod.fst).length + L.length + s.chains.length ≤ 3 * M + 2 := by
    rw [List.length_map]
    omega
  calc (1 / 2 ^ 512 : ℝ≥0∞) + (((s.edges.map Prod.fst).length : ℝ≥0∞) * (1 / 2 ^ 512) +
        ((L.length : ℝ≥0∞) * (1 / 2 ^ 512) + (s.chains.length : ℝ≥0∞) * (1 / 2 ^ 512)))
      = ((1 + (s.edges.map Prod.fst).length + L.length + s.chains.length : ℕ) : ℝ≥0∞) *
          (1 / 2 ^ 512) := by
        push_cast
        ring
    _ ≤ ((3 * M + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 512) := mul_le_mul' (Nat.cast_le.mpr hn) le_rfl
    _ = callErr M := by rw [callErr, mul_one_div]

/-- **What a call of `π` at a new input leaves**, from states `s`, `c` of size `M` at the input
`x₀`, answered by `y`: states of size `M + 1`; every input with the last nine lanes of `y` is new
and answered by `F`; the other new inputs of the capacity of `x₀` are still so; and the simulator
answers `x₀` by `y` and the inputs it answered alike. -/
structure CallPost (M : Nat) (s : RomSim) (c : RomCache) (x₀ y : Common.SState) (s' : RomSim)
    (c' : RomCache) : Prop where
  sz : Sz (M + 1) s' c'
  freshAll : FreshAll s' c' (SState.ofRpm y)
  kept : ∀ x : Common.SState, x ≠ x₀ → x.2 = x₀.2 → FreshF s c x → FreshF s' c' x
  held : Common.forwardLookup s'.edges x₀ = some y
  ext : ∀ x' y', Common.forwardLookup s.edges x' = some y' →
    Common.forwardLookup s'.edges x' = some y'

/-- **A call of `π` at a new input that `F` answers**, from states of size `M`: the answer is a
uniform state, and but for a set of answers of probability at most `callErr M` the states after
the call are as `CallPost` says. -/
theorem fresh_call {M : Nat} {s : RomSim} {c : RomCache} {x₀ : Common.SState} (hs : Sz M s c)
    (hx : FreshF s c x₀) :
    ∃ (next : Common.SState → RomSim × RomCache) (bad : Common.SState → Prop),
      simStep (.forward x₀) s c =ᵈ
        (fun y ↦ ((y, (next y).1), (next y).2)) <$> ($ᵗ Common.SState) ∧
      Pr{let y ← $ᵗ Common.SState}[bad y] ≤ callErr M ∧
      ∀ y, ¬bad y → CallPost M s c x₀ y (next y).1 (next y).2 := by
  obtain ⟨he, ⟨L, hL, hk⟩, hch⟩ := hs
  obtain ⟨next, hdist, hnext⟩ := simStep_fresh hx.freshAt
  refine ⟨next, CapHit s L x₀, hdist, prEvent_capHit_le he hL hch x₀, fun y hy ↦ ?_⟩
  obtain ⟨hedges, hchains, hcache⟩ := hnext y
  have hy0 : y.2 ≠ x₀.2 := fun h ↦ hy (Or.inl h)
  have hyE : ∀ x ∈ s.edges.map Prod.fst, y.2 ≠ x.2 :=
    fun x hx h ↦ hy (Or.inr (Or.inl ⟨x, hx, h⟩))
  have hyL : ∀ x ∈ L, y.2 ≠ x.2 := fun x hx h ↦ hy (Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩)))
  have hyC : ∀ r ∈ s.chains, y.2 ≠ r.1.2 :=
    fun r hr h ↦ hy (Or.inr (Or.inr (Or.inr ⟨r, hr, h⟩)))
  have hcache' : ∀ x : Common.SState, x ≠ x₀ → (next y).2 (.inr x) = c (.inr x) :=
    fun x hne ↦ hcache _ (by rw [hx.2.1]; exact fun h ↦ hne (Sum.inr.inj h))
  refine ⟨⟨?_, ⟨x₀ :: L, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hedges, List.length_cons]
    omega
  · rw [List.length_cons]
    omega
  · intro x hne
    by_cases e : x = x₀
    · exact e ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hk x (by rwa [← hcache' x e]))
  · rcases hchains with h | ⟨path, h⟩
    · rw [h]
      omega
    · rw [h, List.length_cons]
      omega
  · intro x hlanes
    have hxy : x.2 = y.2 ∧ x.1.2[95] = y.1.2[95] := by
      have h := shake_toRpm_keep (SState.ofRpm x) (SState.ofRpm y) (Sample.keep_of_lanes hlanes)
      rwa [shake_toRpm_ofRpm, shake_toRpm_ofRpm] at h
    have hne : x ≠ x₀ := fun e ↦ hy0 (by rw [← hxy.1, e])
    have hnone : Common.forwardLookup s.edges x = none :=
      Common.fwdLookup_eq_none_iff.mpr fun hmem ↦ hyE x hmem hxy.1.symm
    refine ⟨by rw [hedges, forwardLookup_cons_of_ne (Ne.symm hne)]; exact hnone, ?_, ?_⟩
    · refine Sample.simKey_of_lastByte fun r hr hcap ↦ ?_
      rcases hchains with h | ⟨path, h⟩
      · rw [h] at hr
        exact absurd (hcap.trans hxy.1).symm (hyC r hr)
      · rw [h] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hxy.2.symm
        · exact absurd (hcap.trans hxy.1).symm (hyC r hr)
    · rw [hcache' x hne]
      by_contra hne'
      exact hyL x (hk x hne') hxy.1.symm
  · intro x hne hcap hfx
    have hch' : Common.chainOf (next y).1.chains x = Common.chainOf s.chains x := by
      rcases hchains with h | ⟨path, h⟩
      · rw [h]
      · rw [h]
        exact chainOf_cons_of_ne (by rw [hcap]; exact hy0)
    exact ⟨by rw [hedges, forwardLookup_cons_of_ne (Ne.symm hne)]; exact hfx.1,
      by rw [simKey_congr hch']; exact hfx.2.1, by rw [hcache' x hne]; exact hfx.2.2⟩
  · rw [hedges]
    exact forwardLookup_cons_self _ _ _
  · intro x' y' h
    rw [hedges]
    exact (forwardLookup_cons_new y hx.1).1 x' y' h

/-! ## A duplexing -/

/-- **A duplexing is the simulator's step at the duplex input.** -/
theorem runS_duplex (sp : Sponge) (s : RomSim) (c : RomCache) :
    runS (duplex lazyOps.perm sp) s c =
      (fun w ↦ (((⟨SState.ofRpm w.1.1, [], sp.ground⟩ : Sponge), w.1.2), w.2)) <$>
        simStep (.forward (SState.toRpm (duplexInput sp))) s c := by
  show runS (lazyOps.perm (duplexInput sp) >>= fun state ↦
    pure (⟨state, [], sp.ground⟩ : Sponge)) s c = _
  rw [runS_bind, runS_perm, bind_map_left]
  simp only [runS_pure, bind_pure_comp]

/-- **A duplexing at an input that the simulator answered** changes nothing. -/
theorem runS_duplex_hit (sp : Sponge) {s : RomSim} (c : RomCache) {y : Common.SState}
    (h : Common.forwardLookup s.edges (SState.toRpm (duplexInput sp)) = some y) :
    runS (duplex lazyOps.perm sp) s c =
      pure (((⟨SState.ofRpm y, [], sp.ground⟩ : Sponge), s), c) := by
  rw [runS_duplex, simStep_hit c h, map_pure]

/-- **A duplexing at a new input against an average.** From states of size `M` at which the
duplex input of the sponge is new and answered by `F`: if what follows the duplexing, from the
answer `u` and the states that the call leaves (`CallPost`), has probability at most `a u + η`,
then the duplexing and what follows have probability at most the average of `a` over the states,
`η`, and `callErr M`. -/
theorem duplex_le {M : Nat} {s : RomSim} {c : RomCache} {sp : Sponge} (hs : Sz M s c)
    (hx : FreshF s c (SState.toRpm (duplexInput sp)))
    (F : Sponge → RomSim → RomCache → ProbComp Prop) (a : KeccakState → ℝ≥0∞) (η : ℝ≥0∞)
    (h : ∀ (u : KeccakState) (s' : RomSim) (c' : RomCache),
      CallPost M s c (SState.toRpm (duplexInput sp)) (SState.toRpm u) s' c' →
        Pr{let b ← F ⟨u, [], sp.ground⟩ s' c'}[b] ≤ a u + η) :
    Pr{let b ← runS (duplex lazyOps.perm sp) s c >>= fun w ↦ F w.1.1 w.1.2 w.2}[b] ≤
      (∑ u, a u) / Fintype.card KeccakState + η + callErr M := by
  obtain ⟨next, bad, hdist, hbad, hpost⟩ := fresh_call hs hx
  rw [runS_duplex, bind_map_left, prEvent_bind_of_evalDistEq hdist, bind_map_left]
  refine (prEvent_uniform_bind_le _ (fun y ↦ a (SState.ofRpm y)) bad (η := η)
    fun y hy ↦ ?_).trans (add_le_add (add_le_add (le_of_eq ?_) le_rfl) hbad)
  · exact h (SState.ofRpm y) _ _ (by rw [shake_toRpm_ofRpm]; exact hpost y hy)
  · have hcard : Fintype.card Common.SState = Fintype.card KeccakState := by
      rw [Common.card_sState, Rom.card_kstate]
    have hsum : ∑ y : Common.SState, a (SState.ofRpm y) = ∑ u : KeccakState, a u :=
      Fintype.sum_equiv shakeStateEquiv.symm (fun y ↦ a (SState.ofRpm y)) a fun y ↦ rfl
    rw [hcard, hsum]

end LeanPcs.Zk

end
