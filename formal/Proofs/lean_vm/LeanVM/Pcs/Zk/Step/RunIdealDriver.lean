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
* **A proof-of-work search** (`search_le`, `grind_le`): by induction on the nonces left, each a
  duplexing at a new input; a nonce passes with probability `2^-bits`, its challenge uniform
  given that.
* **The moves** (`stepLe_send`, `stepLe_sample`, `stepLe_grind`, `stepLe_commit`,
  `stepLe_query`, `stepLe_rows`), each against the ideal driver's (`StepLe`), and the script by
  induction (`driver_le`).
* **The opening's case** (`opening_le_idealDriver_fixed`), the statement of
  `opening_le_idealDriver`.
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

/-! ## The sponge's next inputs -/

/-- What a call of `π` leaves, the answer in lanes: every input with its last nine lanes is new
and answered by `F`. -/
theorem CallPost.freshAll' {M : Nat} {s : RomSim} {c : RomCache} {x₀ : Common.SState}
    {u : KeccakState} {s' : RomSim} {c' : RomCache}
    (h : CallPost M s c x₀ (SState.toRpm u) s' c') : FreshAll s' c' u := by
  have h' := h.freshAll
  rwa [shake_ofRpm_toRpm] at h'

/-- The scalar in the first three lanes of an input is that of its first slot. -/
theorem headOf_eq_slotE (x : Common.SState) : headOf x = Rom.slotE (SState.ofRpm x) 0 := rfl

/-- The duplex input of a sponge holds the first waiting scalar in its first three lanes. -/
theorem headOf_duplexInput (st : KeccakState) (g : E) (t : Nat) (rest : List (E × Nat))
    (gr : Option E) : headOf (SState.toRpm (duplexInput ⟨st, (g, t) :: rest, gr⟩)) = g := by
  rw [headOf_eq_slotE, shake_ofRpm_toRpm, Rom.duplexInput_eq]
  show Rom.slotE (Rom.duplexOf (Rom.capOf st) ((g, t) :: rest)) 0 = g
  exact Rom.slotE_duplexOf (Rom.capOf st) ((g, t) :: rest) (i := 0) (Nat.succ_pos _)
    (by norm_num)

/-- **The duplex input of a sponge whose next inputs are new is new and answered by `F`.** -/
theorem SpFresh.freshF_duplexInput {s : RomSim} {c : RomCache} {sp : Sponge} (h : SpFresh s c sp) :
    FreshF s c (SState.toRpm (duplexInput sp)) := by
  have hl : ∀ i, 16 ≤ i → i < 25 →
      Keccak.lane (SState.ofRpm (SState.toRpm (duplexInput sp))) i = Keccak.lane sp.state i := by
    intro i hi hi'
    rw [shake_ofRpm_toRpm, lane_eq_getElem _ _ hi', lane_eq_getElem _ _ hi']
    exact Sample.duplexInput_keep sp ⟨i, hi'⟩ hi
  obtain ⟨st, pending, gr⟩ := sp
  cases pending with
  | nil => exact h _ hl
  | cons e rest =>
    obtain ⟨g, t⟩ := e
    exact h _ hl (headOf_duplexInput st g t rest gr)

/-- A scalar that joins the waiting ones keeps the next inputs new. -/
theorem SpFresh.append {s : RomSim} {c : RomCache} {sp : Sponge} (h : SpFresh s c sp)
    (e : E × Nat) : SpFresh s c { sp with pending := sp.pending ++ [e] } := by
  obtain ⟨st, pending, gr⟩ := sp
  obtain ⟨x, t⟩ := e
  cases pending with
  | nil => exact fun y hy _ ↦ h y hy
  | cons e' rest =>
    obtain ⟨g, t'⟩ := e'
    exact h

/-! ## A move against the ideal driver's -/

/-- The moves that the comparison admits of a program: its proofs of work are of at most
`Whir.queryGrindingBits` bits, each followed by a challenge. -/
abbrev MovesOk (p : VerifierProgram (List E)) : Prop :=
  LeanVM.Protocol.EndToEnd.Sound.Moves (· ≤ Whir.queryGrindingBits) True (fun _ ↦ True)
    (fun _ ↦ False) p

/-- **The states of the comparison of the two drivers**: the driver's state `d` and the oracles'
states `s`, `c`, of size `M`, with a state `d'` that agrees with `d` for the ideal driver; `d`
has not failed, its sponge holds at most `rateScalars` waiting scalars and its next duplex
inputs are new and answered by `F`, and it is within a budget of `r` calls. -/
structure HInv (M r : Nat) (d d' : LazyDriver (List E)) (s : RomSim) (c : RomCache) : Prop where
  agree : Agree d d'
  notFailed : d.failed = false
  pending : d.sponge.pending.length ≤ rateScalars
  sz : Sz M s c
  fresh : SpFresh s c d.sponge
  moves : d.stopped = true ∨ MovesOk d.program
  budget : DriverOk r d

/-- A move that stops the two drivers keeps the states of the comparison. -/
theorem HInv.stop_hear {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (h : HInv M r d d' s c) (q : Move Word) (a : q.Answer) :
    HInv M r (d.stop.hear q a) (d'.stop.hear q a) s c :=
  ⟨⟨h.agree.1, h.agree.2.1, rfl, congrArg (fun l : History ↦ l ++ [⟨q, a⟩]) h.agree.2.2.2.1,
    h.agree.2.2.2.2.1, h.agree.2.2.2.2.2⟩, h.notFailed, h.pending, h.sz, h.fresh, Or.inl rfl,
    Or.inl rfl⟩

/-- **What follows a move in the oracles is at most as likely as what follows it for the ideal
driver**, up to the error of the states it starts from. -/
def ContLe {α : Type} (F : α × LazyDriver (List E) → RomSim → RomCache → ProbComp Prop)
    (G : α × LazyDriver (List E) → ProbComp Prop) : Prop :=
  ∀ (a : α) (d₁ d₁' : LazyDriver (List E)) (s' : RomSim) (c' : RomCache) (M' r' : Nat),
    HInv M' r' d₁ d₁' s' c' →
      Pr{let b ← F (a, d₁) s' c'}[b] ≤ Pr{let b ← G (a, d₁')}[b] + herr M' r'

/-- **A computation in the oracles against a computation of the ideal driver**: whatever follows
them (`ContLe`), the first and what follows is at most as likely as the second and what follows,
up to `herr M r`. -/
def StepLe {α : Type} (M r : Nat) (X : OracleComp LSpec (α × LazyDriver (List E)))
    (Y : ProbComp (α × LazyDriver (List E))) (s : RomSim) (c : RomCache) : Prop :=
  ∀ F G, ContLe F G →
    Pr{let b ← runS X s c >>= fun w ↦ F w.1.1 w.1.2 w.2}[b] ≤ Pr{let b ← Y >>= G}[b] + herr M r

theorem StepLe.mono {α : Type} {M r M' r' : Nat} {X : OracleComp LSpec (α × LazyDriver (List E))}
    {Y : ProbComp (α × LazyDriver (List E))} {s : RomSim} {c : RomCache}
    (h : StepLe M' r' X Y s c) (hle : herr M' r' ≤ herr M r) : StepLe M r X Y s c :=
  fun F G hFG ↦ (h F G hFG).trans (add_le_add le_rfl hle)

/-- Two values in states of the comparison. -/
theorem stepLe_pure {α : Type} {M r M' r' : Nat} {a : α} {d₁ d₁' : LazyDriver (List E)}
    {s : RomSim} {c : RomCache} (hinv : HInv M' r' d₁ d₁' s c) (hle : herr M' r' ≤ herr M r) :
    StepLe M r (pure (a, d₁)) (pure (a, d₁')) s c := by
  intro F G hFG
  rw [runS_pure, pure_bind, pure_bind]
  exact (hFG a d₁ d₁' s c M' r' hinv).trans (add_le_add le_rfl hle)

/-- A move that stops the two drivers. -/
theorem stepLe_stop {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    {q : Move Word} {a : q.Answer} (hinv : HInv M r d d' s c)
    {X : OracleComp LSpec (q.Answer × LazyDriver (List E))}
    {Y : ProbComp (q.Answer × LazyDriver (List E))} (hX : X = pure (a, d.stop.hear q a))
    (hY : Y = pure (a, d'.stop.hear q a)) : StepLe M r X Y s c := by
  subst hX hY
  exact stepLe_pure (hinv.stop_hear q a) le_rfl

/-- **A computation that never calls `π`, then a computation**: the second from the same
simulator and a cache of the same answers of `F`. -/
theorem stepLe_bind_piFree {α β : Type} {M r : Nat} {X : OracleComp LSpec β}
    {f : β → OracleComp LSpec (α × LazyDriver (List E))} {Y : ProbComp (α × LazyDriver (List E))}
    {s : RomSim} {c : RomCache} (hX : Common.QueryCostAtMost X permCost 0)
    (hf : ∀ v ∈ support X, ∀ c', SameF c c' → StepLe M r (f v) Y s c') :
    StepLe M r (X >>= f) Y s c := by
  intro F G hFG
  rw [runS_bind, bind_assoc]
  refine prEvent_bind_le_of_support _ _ fun w hw ↦ ?_
  obtain ⟨h1, h2⟩ := piFree_runS X hX s c w hw
  rw [h1]
  exact hf w.1.1 (mem_support_of_runS X s c w hw) w.2 h2 F G hFG

/-- **A duplexing at a new input, then a computation, against a uniform challenge**: from the
answer `u` of the call, the computation against the ideal one at the challenge of `u`. -/
theorem stepLe_duplex {α : Type} {M r : Nat} {s : RomSim} {c : RomCache} {sp : Sponge}
    (hs : Sz M s c) (hx : FreshF s c (SState.toRpm (duplexInput sp))) (hr : 1 ≤ r)
    {f : Sponge → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : E → ProbComp (α × LazyDriver (List E))}
    (h : ∀ (u : KeccakState) (s' : RomSim) (c' : RomCache),
      CallPost M s c (SState.toRpm (duplexInput sp)) (SState.toRpm u) s' c' →
        StepLe (M + 1) (r - 1) (f ⟨u, [], sp.ground⟩) (Y (challengeOf u)) s' c') :
    StepLe M r (duplex lazyOps.perm sp >>= f) (($ᵗ E) >>= Y) s c := by
  intro F G hFG
  rw [runS_bind, bind_assoc, bind_assoc]
  refine (duplex_le hs hx (fun sp₁ s' c' ↦ runS (f sp₁) s' c' >>= fun w ↦ F w.1.1 w.1.2 w.2)
    (fun u ↦ Pr{let b ← Y (challengeOf u) >>= G}[b]) (herr (M + 1) (r - 1))
    fun u s' c' hpost ↦ h u s' c' hpost F G hFG).trans ?_
  rw [Rom.sum_challengeOf_div fun ch ↦ Pr{let b ← Y ch >>= G}[b], ← prEvent_uniform_bind,
    add_assoc]
  exact add_le_add le_rfl (herr_call hr)

/-- **A duplexing at a new input, then a computation, against a computation of the ideal
driver** that does not depend on the answer. -/
theorem stepLe_duplex_const {α : Type} {M r : Nat} {s : RomSim} {c : RomCache} {sp : Sponge}
    (hs : Sz M s c) (hx : FreshF s c (SState.toRpm (duplexInput sp))) (hr : 1 ≤ r)
    {f : Sponge → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : ProbComp (α × LazyDriver (List E))}
    (h : ∀ (u : KeccakState) (s' : RomSim) (c' : RomCache),
      CallPost M s c (SState.toRpm (duplexInput sp)) (SState.toRpm u) s' c' →
        StepLe (M + 1) (r - 1) (f ⟨u, [], sp.ground⟩) Y s' c') :
    StepLe M r (duplex lazyOps.perm sp >>= f) Y s c := by
  intro F G hFG
  have h' := stepLe_duplex hs hx hr (Y := fun _ ↦ Y) h F G hFG
  rwa [bind_assoc, OracleComp.prEvent_bind_const] at h'

/-- **A scalar absorbed, then a computation**: the queue of the waiting scalars is permuted if
it is full, at a new input; the sponge after it has new next inputs, at most `rateScalars`
scalars waiting, and the challenge that a proof of work left. -/
theorem stepLe_absorb {α : Type} {M r : Nat} {s : RomSim} {c : RomCache} {sp : Sponge}
    (hs : Sz M s c) (hfr : SpFresh s c sp) (hlen : sp.pending.length ≤ rateScalars) (hr : 1 ≤ r)
    (x : E) (tag : Nat) {f : Sponge → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : ProbComp (α × LazyDriver (List E))}
    (h : ∀ (sp₁ : Sponge) (s' : RomSim) (c' : RomCache), Sz (M + 1) s' c' → SpFresh s' c' sp₁ →
      sp₁.pending.length ≤ rateScalars → sp₁.ground = sp.ground →
        StepLe (M + 1) (r - 1) (f sp₁) Y s' c') :
    StepLe M r (absorb lazyOps.perm sp x tag >>= f) Y s c := by
  by_cases hfull : sp.pending.length = rateScalars
  · have e : absorb lazyOps.perm sp x tag = duplex lazyOps.perm sp >>= fun sponge ↦
        pure { sponge with pending := sponge.pending ++ [(x, tag)] } := by
      unfold absorb
      exact ite_eq_left hfull
    rw [e, bind_assoc]
    simp only [pure_bind]
    refine stepLe_duplex_const hs hfr.freshF_duplexInput hr fun u s' c' hpost ↦ ?_
    exact h _ s' c' hpost.sz (fun y hy _ ↦ hpost.freshAll' y hy) (Nat.le_of_ble_eq_true rfl) rfl
  · have e : absorb lazyOps.perm sp x tag =
        pure { sp with pending := sp.pending ++ [(x, tag)] } := by
      unfold absorb
      exact (ite_eq_right hfull).trans (pure_bind _ _)
    rw [e, pure_bind]
    refine (h _ s c (hs.mono (Nat.le_succ _)) (hfr.append (x, tag)) ?_ rfl).mono
      (herr_mono (by omega) (by omega))
    have h4 : rateScalars = 4 := rfl
    rw [h4] at hlen hfull ⊢
    show (sp.pending ++ [(x, tag)]).length ≤ 4
    rw [List.length_append, List.length_singleton]
    omega

/-! ## The ideal driver, a move at a time -/

section Ideal

variable {A : Type} (fallback : History → Nat × List Nat)

/-- An opening of a missing commitment stops the ideal driver. -/
theorem driveIdeal_query_none (i : Nat) (ps : List Nat) (k' : List (List K) → VerifierProgram A)
    (sp : Sponge) (trees : List (Tree × Nat)) (front back : Bytes) (heard : History)
    (failed : Bool) (h : trees[i]? = none) :
    (driveIdeal fallback .query).run
        ⟨.query i ps k', sp, trees, front, back, heard, false, false, failed⟩ =
      (pure (fallback heard, ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.query, fallback heard⟩], false, true, failed⟩) :
        ProbComp (Move.Answer (Move.query : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- An opening asked of the ideal driver at a program that opens: the positions named. -/
theorem driveIdeal_query_some (i : Nat) (ps : List Nat) (k' : List (List K) → VerifierProgram A)
    (sp : Sponge) (trees : List (Tree × Nat)) (front back : Bytes) (heard : History)
    (failed : Bool) (tree : Tree) (row : Nat) (h : trees[i]? = some (tree, row)) :
    (driveIdeal fallback .query).run
        ⟨.query i ps k', sp, trees, front, back, heard, false, false, failed⟩ =
      (pure ((i, ps.map (· % 2 ^ tree.height)), ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.query, (i, ps.map (· % 2 ^ tree.height))⟩], true, false, failed⟩) :
        ProbComp (Move.Answer (Move.query : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- The rows of an opening of a missing commitment stop the ideal driver. -/
theorem driveIdeal_rows_none (opened : List (List K)) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (failed : Bool) (h : trees[i]? = none) :
    (driveIdeal fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, failed⟩ =
      (pure ((), ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.rows opened, ()⟩], true, true, failed⟩) :
        ProbComp (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- The rows sent to the ideal driver at an awaited opening: the program goes on. -/
theorem driveIdeal_rows_some (opened : List (List K)) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (failed : Bool) (tr : Tree × Nat)
    (h : trees[i]? = some tr) :
    (driveIdeal fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, failed⟩ =
      (pure ((), ⟨k' opened, sp, trees, front, back,
          heard ++ [⟨.rows opened, ()⟩], false, false, failed⟩) :
        ProbComp (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  simp only [driveIdeal, StateT.run, h]
  rfl

/-- The rows of an opening of a missing commitment stop the driver. -/
theorem driveLazy_rows_none (fuel : Nat) (opened : List (List K)) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (h : trees[i]? = none) :
    (driveLazy lazyOps fuel fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, false⟩ =
      (pure ((), ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.rows opened, ()⟩], true, true, false⟩) :
        OracleComp LSpec (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  simp only [driveLazy, StateT.run, h]
  rfl

end Ideal

/-- **The trees of two states of equal heights**: an index names a tree of both or of none, and
the two have one height. -/
theorem getElem?_of_heights {trees trees' : List (Tree × Nat)}
    (ht : trees.map (·.1.height) = trees'.map (·.1.height)) (i : Nat) :
    (trees[i]? = none → trees'[i]? = none) ∧
      ∀ tr, trees[i]? = some tr → ∃ tr', trees'[i]? = some tr' ∧ tr'.1.height = tr.1.height := by
  have h : (trees[i]?).map (·.1.height) = (trees'[i]?).map (·.1.height) := by
    rw [← List.getElem?_map, ← List.getElem?_map, ht]
  constructor
  · intro hn
    rw [hn] at h
    cases h' : trees'[i]? with
    | none => rfl
    | some tr' =>
      rw [h'] at h
      simp at h
  · intro tr hs
    rw [hs] at h
    cases h' : trees'[i]? with
    | none =>
      rw [h'] at h
      simp at h
    | some tr' =>
      rw [h'] at h
      exact ⟨tr', rfl, (Option.some.inj h).symm⟩

/-! ## The moves that call `π` at most twice -/

section Moves

variable (fb : History → Nat × List Nat)

/-- **A scalar sent**: absorbed by the driver, read by the ideal driver. -/
theorem stepLe_send (x : E) {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb (.send x)).run d)
      ((driveIdeal fb (.send x)).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', sp', trees', front', back', heard', awaiting', stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | true => cases program <;> exact stepLe_stop hinv rfl rfl
    | false =>
      cases program with
      | read k =>
        have hmv : ∀ y, MovesOk (k y) := Or.resolve_left hinv.moves Bool.false_ne_true
        have hbd : 1 ≤ r ∧ ∀ y, Calls.PCost lazyCosts (fun _ ↦ True) (k y) (r - 1) :=
          Or.resolve_left hinv.budget Bool.false_ne_true
        rw [driveLazy_send]
        show StepLe M r _ (pure ((), LazyDriver.hear
          ⟨k x, sp', trees', front', back', heard, false, false, failed'⟩ (.send x) ())) s c
        exact stepLe_absorb hinv.sz hinv.fresh hinv.pending hbd.1 x dsObserve
          fun sp₁ s' c' hsz hfr hlen hgr ↦ stepLe_pure
            ⟨⟨rfl, rfl, rfl, rfl, hgr.trans hg, ht⟩, rfl, hlen, hsz, hfr, Or.inr (hmv x),
              Or.inr (hbd.2 x)⟩ le_rfl
      | _ => exact stepLe_stop hinv rfl rfl

/-- **A challenge asked**: squeezed by the driver, drawn by the ideal driver, or for both the
challenge that a proof of work left. -/
theorem stepLe_sample {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb .sample).run d)
      ((driveIdeal fb .sample).run d') s c := by
  obtain ⟨program, ⟨state, pending, ground⟩, trees, front, back, heard, awaiting, stopped,
    failed⟩ := d
  obtain ⟨program', ⟨state', pending', ground'⟩, trees', front', back', heard', awaiting',
    stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf hg
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | true => cases program <;> exact stepLe_stop hinv rfl rfl
    | false =>
      cases program with
      | sample k =>
        have hmv : ∀ y, MovesOk (k y) := Or.resolve_left hinv.moves Bool.false_ne_true
        have hbd : 1 ≤ r ∧ ∀ y, Calls.PCost lazyCosts (fun _ ↦ True) (k y) (r - 1) :=
          Or.resolve_left hinv.budget Bool.false_ne_true
        rw [driveLazy_sample]
        cases ground with
        | some c₀ =>
          show StepLe M r (pure (c₀, LazyDriver.hear
              ⟨k c₀, ⟨state, pending, none⟩, trees, front, back, heard, false, false, false⟩
              .sample c₀))
            (pure (c₀, LazyDriver.hear
              ⟨k c₀, ⟨state', pending', none⟩, trees', front', back', heard, false, false,
                failed'⟩ .sample c₀)) s c
          exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, rfl, ht⟩, rfl, hinv.pending, hinv.sz,
            hinv.fresh, Or.inr (hmv c₀), Or.inr (hbd.2 c₀)⟩ (herr_mono (by omega) (by omega))
        | none =>
          simp only [squeeze, bind_assoc, pure_bind]
          show StepLe M r _ (($ᵗ E) >>= fun ch ↦ pure (ch, LazyDriver.hear
            ⟨k ch, ⟨state', pending', none⟩, trees', front', back', heard, false, false,
              failed'⟩ .sample ch)) s c
          exact stepLe_duplex hinv.sz hinv.fresh.freshF_duplexInput hbd.1 fun u s' c' hpost ↦
            stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, rfl, ht⟩, rfl, Nat.zero_le _, hpost.sz,
              hpost.freshAll', Or.inr (hmv _), Or.inr (hbd.2 _)⟩ le_rfl
      | _ => exact stepLe_stop hinv rfl rfl

/-- **A matrix committed**: its tree built and its root absorbed by the driver, its height kept
by the ideal driver. -/
theorem stepLe_commit (word : Word) {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim}
    {c : RomCache} (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb (.commit word)).run d)
      ((driveIdeal fb (.commit word)).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', sp', trees', front', back', heard', awaiting', stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | true => cases program <;> exact stepLe_stop hinv rfl rfl
    | false =>
      cases program with
      | commit height width row k =>
        have hmv : True ∧ MovesOk k := Or.resolve_left hinv.moves Bool.false_ne_true
        have hbd : height ≤ lazyCosts.height ∧ row ≤ width ∧ width ≤ lazyCosts.width ∧
            lazyCosts.commit height ≤ r ∧
              Calls.PCost lazyCosts (fun _ ↦ True) k (r - lazyCosts.commit height) :=
          Or.resolve_left hinv.budget Bool.false_ne_true
        have hc2 : 2 ≤ lazyCosts.commit height := by
          show 2 ≤ 2 ^ height * 2 + 2
          omega
        have hcr := hbd.2.2.2.1
        rw [driveLazy_commit]
        show StepLe M r _ (pure ((), LazyDriver.hear
          ⟨k, sp', trees' ++ [((⟨height, word, #[]⟩ : Tree), row)], front', back', heard, false,
            false, failed'⟩ (.commit word) ())) s c
        refine stepLe_bind_piFree (buildTreeH_permCost height word) fun tree htree c₁ hc₁ ↦ ?_
        have hth := height_of_mem_support_buildTreeH height word tree htree
        have hheights : (trees ++ [(tree, row)]).map (·.1.height) =
            (trees' ++ [((⟨height, word, #[]⟩ : Tree), row)]).map (·.1.height) := by
          rw [List.map_append, List.map_append, ht]
          exact congrArg (fun h ↦ trees'.map (·.1.height) ++ [h]) hth
        refine stepLe_absorb (hinv.sz.sameF hc₁) (hinv.fresh.sameF hc₁) hinv.pending
          (by omega) _ _ fun sp₀ s₁ c₂ hsz₁ hfr₁ hlen₁ hgr₁ ↦ ?_
        refine stepLe_absorb hsz₁ hfr₁ hlen₁ (by omega) _ _
          fun sp₁ s₂ c₃ hsz₂ hfr₂ hlen₂ hgr₂ ↦ ?_
        exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, (hgr₂.trans hgr₁).trans hg, hheights⟩, rfl,
          hlen₂, hsz₂, hfr₂, Or.inr hmv.2,
          Or.inr (hbd.2.2.2.2.mono (fun _ h ↦ h) (by omega))⟩ le_rfl
      | _ => exact stepLe_stop hinv rfl rfl

/-- **An opening asked**: the positions named, by both drivers alike. -/
theorem stepLe_query {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb .query).run d)
      ((driveIdeal fb .query).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', sp', trees', front', back', heard', awaiting', stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | true => cases program <;> exact stepLe_stop hinv rfl rfl
    | false =>
      cases program with
      | query i ps k =>
        cases htr : trees[i]? with
        | none =>
          rw [driveLazy_query_none _ _ i ps k sp trees front back heard htr,
            driveIdeal_query_none fb i ps k sp' trees' front' back' heard failed'
              ((getElem?_of_heights ht i).1 htr)]
          exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz,
            hinv.fresh, Or.inl rfl, Or.inl rfl⟩ le_rfl
        | some tr =>
          obtain ⟨tree, row⟩ := tr
          obtain ⟨⟨tree', row'⟩, htr', hh'⟩ := (getElem?_of_heights ht i).2 (tree, row) htr
          have hh'' : tree'.height = tree.height := hh'
          rw [driveLazy_query_some _ _ i ps k sp trees front back heard tree row htr,
            driveIdeal_query_some fb i ps k sp' trees' front' back' heard failed' tree' row'
              htr', hh'']
          exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz,
            hinv.fresh, hinv.moves, hinv.budget⟩ le_rfl
      | _ => exact stepLe_stop hinv rfl rfl

/-- **The rows of an opening sent**: the leaves programmed by the driver, the program going on
for both. -/
theorem stepLe_rows (opened : List (List K)) {M r : Nat} {d d' : LazyDriver (List E)}
    {s : RomSim} {c : RomCache} (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb (.rows opened)).run d)
      ((driveIdeal fb (.rows opened)).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', sp', trees', front', back', heard', awaiting', stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | false => cases program <;> exact stepLe_stop hinv rfl rfl
    | true =>
      cases program with
      | query i ps k =>
        have hmv : ∀ y, MovesOk (k y) := Or.resolve_left hinv.moves Bool.false_ne_true
        have hbd : lazyCosts.query ps.length ≤ r ∧ ∀ y, Calls.PCost lazyCosts (fun _ ↦ True)
            (k y) (r - lazyCosts.query ps.length) :=
          Or.resolve_left hinv.budget Bool.false_ne_true
        cases htr : trees[i]? with
        | none =>
          rw [driveLazy_rows_none fb _ opened i ps k sp trees front back heard htr,
            driveIdeal_rows_none fb opened i ps k sp' trees' front' back' heard failed'
              ((getElem?_of_heights ht i).1 htr)]
          exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz,
            hinv.fresh, Or.inl rfl, Or.inl rfl⟩ le_rfl
        | some tr =>
          obtain ⟨tree, row⟩ := tr
          obtain ⟨tr', htr', -⟩ := (getElem?_of_heights ht i).2 (tree, row) htr
          rw [driveLazy_rows _ _ opened i ps k sp trees front back heard tree row htr,
            driveIdeal_rows_some fb opened i ps k sp' trees' front' back' heard failed' tr' htr']
          refine stepLe_bind_piFree ?_ fun _ _ c₁ hc₁ ↦ stepLe_pure
            ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz.sameF hc₁,
              hinv.fresh.sameF hc₁, Or.inr (hmv opened),
              Or.inr ((hbd.2 opened).mono (fun _ h ↦ h) (Nat.sub_le _ _))⟩ le_rfl
          split
          · exact forM_permCost _ (fun p ↦
              Common.isWeightBound_query (spec := LSpec) permCost (.inr (.inl _))) _
          · exact cost_pure _ _
      | _ => exact stepLe_stop hinv rfl rfl

end Moves

/-! ## A proof-of-work search -/

/-- The input of `π` for the nonce `n`, absorbed after the waiting scalars `pend` from the
state `base`. -/
def nonceIn (base : KeccakState) (pend : List (E × Nat)) (g : Option E) (n : Nat) :
    Common.SState :=
  SState.toRpm (duplexInput ⟨base, pend ++ [(LeanVM.Prover.nonceOf n, dsPowNonce)], g⟩)

/-- A scalar absorbed after fewer than `rateScalars` waiting ones is in its slot of the duplex
input. -/
theorem slotE_append (cap : Fin 9 → UInt64) (pend : List (E × Nat))
    (hpend : pend.length < rateScalars) (x : E) (tag : Nat) :
    Rom.slotE (Rom.duplexOf cap (pend ++ [(x, tag)])) pend.length = x := by
  rw [Rom.slotE_duplexOf cap (pend ++ [(x, tag)]) (i := pend.length)
    (by rw [List.length_append, List.length_singleton]; omega) hpend]
  simp

/-- **The inputs of distinct nonces are distinct.** -/
theorem nonceIn_inj {base : KeccakState} {pend : List (E × Nat)} {g : Option E}
    (hpend : pend.length < rateScalars) {n n' : Nat} (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64)
    (h : nonceIn base pend g n = nonceIn base pend g n') : n = n' := by
  unfold nonceIn at h
  have h1 := shakeStateEquiv.injective h
  rw [Rom.duplexInput_eq, Rom.duplexInput_eq] at h1
  have h2 := congrArg (fun t ↦ Rom.slotE t pend.length) h1
  have e : ∀ m, Rom.slotE (Rom.duplexOf (Rom.capOf base)
      (pend ++ [(LeanVM.Prover.nonceOf m, dsPowNonce)])) pend.length = LeanVM.Prover.nonceOf m :=
    fun m ↦ slotE_append _ _ hpend _ _
  exact Rom.nonceOf_inj hn hn' ((e n).symm.trans (h2.trans (e n')))

/-- The inputs of the nonces have one capacity. -/
theorem nonceIn_cap (base : KeccakState) (pend : List (E × Nat)) (g : Option E) (n n' : Nat) :
    (nonceIn base pend g n).2 = (nonceIn base pend g n').2 := by
  unfold nonceIn
  refine (shake_toRpm_keep
    (duplexInput ⟨base, pend ++ [(LeanVM.Prover.nonceOf n, dsPowNonce)], g⟩)
    (duplexInput ⟨base, pend ++ [(LeanVM.Prover.nonceOf n', dsPowNonce)], g⟩) fun i hi ↦ ?_).1
  rw [Sample.duplexInput_keep _ i hi, Sample.duplexInput_keep _ i hi]

/-- **A scalar is absorbed with no new call**, into the queue `pend` on the state `base`: the
queue of the sponge is not full, and they are its own; or it is full, the simulator answers its
duplex input by `base`, and the queue starts again. -/
def Quiet (s : RomSim) (sp : Sponge) (base : KeccakState) (pend : List (E × Nat)) : Prop :=
  (sp.pending.length ≠ rateScalars ∧ base = sp.state ∧ pend = sp.pending) ∨
    (sp.pending.length = rateScalars ∧
      Common.forwardLookup s.edges (SState.toRpm (duplexInput sp)) = some (SState.toRpm base) ∧
        pend = [])

theorem Quiet.ext {s s' : RomSim} {sp : Sponge} {base : KeccakState} {pend : List (E × Nat)}
    (h : Quiet s sp base pend)
    (hext : ∀ x y, Common.forwardLookup s.edges x = some y →
      Common.forwardLookup s'.edges x = some y) : Quiet s' sp base pend :=
  h.imp id fun h ↦ ⟨h.1, hext _ _ h.2.1, h.2.2⟩

/-- A scalar absorbed with no new call joins the queue. -/
theorem runS_absorb_quiet {s : RomSim} {sp : Sponge} {base : KeccakState}
    {pend : List (E × Nat)} (h : Quiet s sp base pend) (x : E) (tag : Nat) (c : RomCache) :
    runS (absorb lazyOps.perm sp x tag) s c =
      pure (((⟨base, pend ++ [(x, tag)], sp.ground⟩ : Sponge), s), c) := by
  rcases h with ⟨hlen, rfl, rfl⟩ | ⟨hlen, hy, rfl⟩
  · have e : absorb lazyOps.perm sp x tag =
        pure { sp with pending := sp.pending ++ [(x, tag)] } := by
      unfold absorb
      exact (ite_eq_right hlen).trans (pure_bind _ _)
    rw [e, runS_pure]
  · have e : absorb lazyOps.perm sp x tag = duplex lazyOps.perm sp >>= fun sponge ↦
        pure { sponge with pending := sponge.pending ++ [(x, tag)] } := by
      unfold absorb
      exact ite_eq_left hlen
    rw [e, runS_bind, runS_duplex_hit sp c hy, pure_bind, runS_pure, shake_ofRpm_toRpm]

/-- **A nonce absorbed with no new call for its scalar** is a duplexing at its input. -/
theorem runS_absorbNonce_quiet {s : RomSim} {sp : Sponge} {base : KeccakState}
    {pend : List (E × Nat)} (h : Quiet s sp base pend) (x : E) (c : RomCache) :
    runS (absorbNonce lazyOps.perm sp x) s c =
      runS (duplex lazyOps.perm ⟨base, pend ++ [(x, dsPowNonce)], sp.ground⟩ >>= fun sp₂ ↦
        pure (Keccak.lane sp₂.state 3,
          ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge))) s c := by
  have e : absorbNonce lazyOps.perm sp x = absorb lazyOps.perm sp x dsPowNonce >>= fun sp₁ ↦
      duplex lazyOps.perm sp₁ >>= fun sp₂ ↦ pure (Keccak.lane sp₂.state 3,
        ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge)) := rfl
  rw [e, runS_bind, runS_absorb_quiet h, pure_bind]

/-- **A nonce whose input the simulator answered** is absorbed with no new call: the sponge is
on the answer, with the challenge of the answer left for the next squeeze. -/
theorem runS_absorbNonce_hit {s : RomSim} {sp : Sponge} {base : KeccakState}
    {pend : List (E × Nat)} (h : Quiet s sp base pend) (x : E) (c : RomCache) {u : KeccakState}
    (hy : Common.forwardLookup s.edges
      (SState.toRpm (duplexInput ⟨base, pend ++ [(x, dsPowNonce)], sp.ground⟩)) =
        some (SState.toRpm u)) :
    runS (absorbNonce lazyOps.perm sp x) s c =
      pure (((Keccak.lane u 3, (⟨u, [], some (challengeOf u)⟩ : Sponge)), s), c) := by
  rw [runS_absorbNonce_quiet h, runS_bind, runS_duplex_hit _ c hy, pure_bind, runS_pure,
    shake_ofRpm_toRpm]

/-- **A nonce absorbed by a sponge whose queue is full**: the queue is permuted, and the nonce is
absorbed again from the states that the call leaves. -/
theorem runS_absorbNonce_full {sp : Sponge} (hfull : sp.pending.length = rateScalars) (x : E)
    (s : RomSim) (c : RomCache) :
    runS (absorbNonce lazyOps.perm sp x) s c =
      runS (duplex lazyOps.perm sp) s c >>= fun w ↦
        runS (absorbNonce lazyOps.perm sp x) w.1.2 w.2 := by
  have e : absorbNonce lazyOps.perm sp x = duplex lazyOps.perm sp >>= fun sp₀ ↦
      duplex lazyOps.perm ⟨sp₀.state, sp₀.pending ++ [(x, dsPowNonce)], sp₀.ground⟩ >>=
        fun sp₂ ↦ pure (Keccak.lane sp₂.state 3,
          ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge)) := by
    have e1 : absorbNonce lazyOps.perm sp x = absorb lazyOps.perm sp x dsPowNonce >>= fun sp₁ ↦
        duplex lazyOps.perm sp₁ >>= fun sp₂ ↦ pure (Keccak.lane sp₂.state 3,
          ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge)) := rfl
    have e2 : absorb lazyOps.perm sp x dsPowNonce = duplex lazyOps.perm sp >>= fun sponge ↦
        pure { sponge with pending := sponge.pending ++ [(x, dsPowNonce)] } := by
      unfold absorb
      exact ite_eq_left hfull
    rw [e1, e2, bind_assoc]
    simp only [pure_bind]
  conv_lhs => rw [e, runS_bind]
  refine bind_congr_of_forall_mem_support _ fun w hw ↦ ?_
  rw [runS_duplex, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have hq : Quiet v.1.2 sp (SState.ofRpm v.1.1) [] :=
    Or.inr ⟨hfull, by rw [shake_toRpm_ofRpm]; exact (simStep_forward_support hv).2, rfl⟩
  exact (runS_absorbNonce_quiet hq x v.2).symm

/-- A step of the nonce search. -/
theorem searchM_succ (bits : Nat) (sp : Sponge) (n count : Nat) :
    LeanVM.Prover.searchM lazyOps.perm bits sp n (count + 1) =
      absorbNonce lazyOps.perm sp (LeanVM.Prover.nonceOf n) >>= fun r ↦
        if powOk bits r.1 then pure (some (LeanVM.Prover.nonceOf n))
        else LeanVM.Prover.searchM lazyOps.perm bits sp (n + 1) count := by
  rw [LeanVM.Prover.searchM]

/-- **A search from a sponge whose queue is full**: the queue is permuted, and the search runs
from the states that the call leaves. -/
theorem runS_searchM_full {sp : Sponge} (hfull : sp.pending.length = rateScalars)
    (bits n count : Nat) (s : RomSim) (c : RomCache) :
    runS (LeanVM.Prover.searchM lazyOps.perm bits sp n (count + 1)) s c =
      runS (duplex lazyOps.perm sp) s c >>= fun w ↦
        runS (LeanVM.Prover.searchM lazyOps.perm bits sp n (count + 1)) w.1.2 w.2 := by
  simp only [searchM_succ, runS_bind]
  rw [runS_absorbNonce_full hfull, bind_assoc]

/-- A nonce passes or fails. -/
theorem missProb_add (bits : Nat) : (2⁻¹ : ℝ≥0∞) ^ bits + Rom.missProb bits = 1 := by
  unfold Rom.missProb
  exact add_tsub_cancel_of_le (pow_le_one' (ENNReal.inv_le_one.mpr one_le_two) _)

theorem missProb_le_one (bits : Nat) : Rom.missProb bits ≤ 1 := tsub_le_self

/-- **A search of `proverFuel` nonces for a proof of work of at most `Whir.queryGrindingBits`
bits finds none with probability at most `2^-320`.** -/
theorem missProb_fuel_le {bits : Nat} (h : bits ≤ Whir.queryGrindingBits) :
    Rom.missProb bits ^ proverFuel ≤ 1 / 2 ^ 320 := by
  have h17 : bits ≤ 17 := h
  have hm : Rom.missProb bits ≤ Rom.missProb 17 := by
    unfold Rom.missProb
    exact tsub_le_tsub_left
      (pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.mpr one_le_two) h17) 1
  have hf : proverFuel = 2 ^ 17 * 4 * 64 := by norm_num [proverFuel]
  have e5 : 5 * 64 = 320 := by norm_num
  rw [hf]
  refine (pow_le_pow_left₀ bot_le hm _).trans ((Rom.missProb_pow_four_le 17 64).trans
    (le_of_eq ?_))
  rw [e5, one_div, ENNReal.inv_pow]

/-- **The average over a uniform state of the challenge's value where the proof of work passes
and of a constant where it fails.** -/
theorem avg_pass_miss (bits : Nat) (hbits : bits ≤ 64) (g : E → ℝ≥0∞) (v : ℝ≥0∞) :
    (∑ u : KeccakState, if powOk bits (Keccak.lane u 3) = true then g (challengeOf u) else v) /
        Fintype.card KeccakState =
      2⁻¹ ^ bits * ((∑ ch : E, g ch) / Fintype.card E) + Rom.missProb bits * v := by
  have h1 := Rom.sum_powOk_mul_challengeOf_div bits g
  rw [Rom.sum_powOk_lane_div_eq hbits] at h1
  have h2 : (∑ u : KeccakState, Rom.ind (powOk bits (Keccak.lane u 3) = false)) /
      Fintype.card KeccakState = Rom.missProb bits := Rom.avg_missProb_eq hbits
  have e : ∀ u : KeccakState,
      (if powOk bits (Keccak.lane u 3) = true then g (challengeOf u) else v) =
        Rom.ind (powOk bits (Keccak.lane u 3) = true) * g (challengeOf u) +
          Rom.ind (powOk bits (Keccak.lane u 3) = false) * v := by
    intro u
    cases powOk bits (Keccak.lane u 3) <;> simp [Rom.ind]
  rw [Finset.sum_congr rfl fun u _ ↦ e u, Finset.sum_add_distrib, ENNReal.add_div, h1,
    ← Finset.sum_mul, ENNReal.mul_div_right_comm, h2]

/-- The terms of a nonce and of the nonces after it are within those of them all. -/
theorem search_arith (p q P B ε cT : ℝ≥0∞) (hpq : p + q = 1) (hq : q ≤ 1) (k : ℕ) :
    p * P + q * (P + (k * cT + B)) + ε + cT ≤ P + ε + ((k + 1 : ℕ) : ℝ≥0∞) * cT + q * B := by
  have e : p * P + q * (P + (k * cT + B)) = (p + q) * P + q * (k * cT) + q * B := by ring
  rw [e, hpq, one_mul]
  have h1 : q * ((k : ℝ≥0∞) * cT) ≤ k * cT := mul_le_of_le_one_left' hq
  calc P + q * (k * cT) + q * B + ε + cT ≤ P + k * cT + q * B + ε + cT :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl h1) le_rfl) le_rfl) le_rfl
    _ = P + ε + ((k + 1 : ℕ) : ℝ≥0∞) * cT + q * B := by
        push_cast
        ring

/-- **A nonce search against a uniform challenge.** From states of size `M` at which a nonce is
absorbed with no new call for its scalar (`Quiet`) and the inputs of the `count` nonces from `n`
are new and answered by `F`: if what follows a found nonce `m`, from states of size at most `T`
in which the simulator answers its input by `u`, has probability at most that of `Gi` at the
challenge of `u`, plus `ε`, then the search and what follows have probability at most that of
`Gi` at a uniform challenge, plus `ε`, `callErr T` a nonce, and the probability that every nonce
fails. -/
theorem search_le (bits : Nat) (hbits : bits ≤ 64) (sp : Sponge) (base : KeccakState)
    (pend : List (E × Nat)) (hpend : pend.length < rateScalars)
    (Kr : Option E → RomSim → RomCache → ProbComp Prop) (Gi : E → ProbComp Prop) (ε : ℝ≥0∞)
    (T : Nat) :
    ∀ (count n M : Nat) (s : RomSim) (c : RomCache), n + count ≤ 2 ^ 64 → M + count ≤ T →
      Sz M s c → Quiet s sp base pend →
      (∀ m, n ≤ m → m < n + count → FreshF s c (nonceIn base pend sp.ground m)) →
      (∀ (m : Nat) (u : KeccakState) (s' : RomSim) (c' : RomCache), n ≤ m → m < n + count →
        Sz T s' c' → Quiet s' sp base pend →
        Common.forwardLookup s'.edges (nonceIn base pend sp.ground m) = some (SState.toRpm u) →
        FreshAll s' c' u →
        Pr{let b ← Kr (some (LeanVM.Prover.nonceOf m)) s' c'}[b] ≤
          Pr{let b ← Gi (challengeOf u)}[b] + ε) →
      Pr{let b ← runS (LeanVM.Prover.searchM lazyOps.perm bits sp n count) s c >>=
          fun w ↦ Kr w.1.1 w.1.2 w.2}[b] ≤
        Pr{let b ← ($ᵗ E) >>= Gi}[b] + ε + count * callErr T + Rom.missProb bits ^ count := by
  intro count
  induction count with
  | zero =>
    intro n M s c _ _ _ _ _ _
    have e : LeanVM.Prover.searchM lazyOps.perm bits sp n 0 = pure none := rfl
    rw [e, runS_pure, pure_bind, pow_zero]
    exact (prEvent_le_one _).trans le_add_self
  | succ count ih =>
    intro n M s c hn hM hs hq hfr hpass
    have hx : FreshF s c (SState.toRpm (duplexInput
        ⟨base, pend ++ [(LeanVM.Prover.nonceOf n, dsPowNonce)], sp.ground⟩)) :=
      hfr n le_rfl (by omega)
    rw [searchM_succ, runS_bind, runS_absorbNonce_quiet hq, runS_bind]
    simp only [bind_assoc, runS_pure, pure_bind]
    refine (duplex_le hs hx
      (fun sp₂ s' c' ↦ runS (if powOk bits (Keccak.lane sp₂.state 3) = true then
          pure (some (LeanVM.Prover.nonceOf n))
        else LeanVM.Prover.searchM lazyOps.perm bits sp (n + 1) count) s' c' >>=
          fun w ↦ Kr w.1.1 w.1.2 w.2)
      (fun u ↦ if powOk bits (Keccak.lane u 3) = true then Pr{let b ← Gi (challengeOf u)}[b]
        else Pr{let b ← ($ᵗ E) >>= Gi}[b] +
          (count * callErr T + Rom.missProb bits ^ count)) ε
      fun u s' c' hpost ↦ ?_).trans ?_
    · dsimp only
      by_cases hp : powOk bits (Keccak.lane u 3) = true
      · simp only [hp, ↓reduceIte]
        rw [runS_pure, pure_bind]
        exact hpass n u s' c' le_rfl (by omega) (hpost.sz.mono (by omega)) (hq.ext hpost.ext)
          hpost.held hpost.freshAll'
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        refine (ih (n + 1) (M + 1) s' c' (by omega) (by omega) hpost.sz (hq.ext hpost.ext)
          (fun m hm hm' ↦ ?_)
          (fun m u' s'' c'' hm hm' ↦ hpass m u' s'' c'' (by omega) (by omega))).trans
          (le_of_eq (by ring))
        refine hpost.kept _ (fun e ↦ ?_) (nonceIn_cap _ _ _ _ _) (hfr m (by omega) (by omega))
        have := nonceIn_inj hpend (by omega) (by omega) e
        omega
    · have havg := avg_pass_miss bits hbits (fun ch ↦ Pr{let b ← Gi ch}[b])
        (Pr{let b ← ($ᵗ E) >>= Gi}[b] + (count * callErr T + Rom.missProb bits ^ count))
      rw [← prEvent_uniform_bind Gi] at havg
      refine (add_le_add (add_le_add (le_of_eq havg) le_rfl)
        (callErr_mono (by omega : M ≤ T))).trans ?_
      rw [pow_succ']
      exact search_arith _ _ _ _ _ _ (missProb_add bits) (missProb_le_one bits) count

/-- **A proof-of-work search of a sponge whose next inputs are new, against a uniform
challenge.** From states of size `M`: if what follows a found nonce, from states of size at most
`M + 1 + fuel` in which the nonce is absorbed again with no new call and leaves the sponge on a
state `u` with new next inputs, has probability at most that of `Gi` at the challenge of `u`,
plus `ε`, then the search and what follows have probability at most that of `Gi` at a uniform
challenge, plus `ε`, the calls of the search, and the probability that every nonce fails. -/
theorem grind_le (bits : Nat) (hbits : bits ≤ 64) (fuel : Nat) (hfuel1 : 1 ≤ fuel)
    (hfuel : fuel ≤ 2 ^ 64) {M : Nat} {s : RomSim} {c : RomCache} {sp : Sponge} (hs : Sz M s c)
    (hfr : SpFresh s c sp) (hlen : sp.pending.length ≤ rateScalars)
    (Kr : Option E → RomSim → RomCache → ProbComp Prop) (Gi : E → ProbComp Prop) (ε : ℝ≥0∞)
    (hpass : ∀ (x : E) (u : KeccakState) (s' : RomSim) (c' : RomCache),
      Sz (M + 1 + fuel) s' c' → FreshAll s' c' u →
      runS (absorbNonce lazyOps.perm sp x) s' c' =
        pure (((Keccak.lane u 3, (⟨u, [], some (challengeOf u)⟩ : Sponge)), s'), c') →
      Pr{let b ← Kr (some x) s' c'}[b] ≤ Pr{let b ← Gi (challengeOf u)}[b] + ε) :
    Pr{let b ← runS (LeanVM.Prover.findNonceM lazyOps.perm bits sp fuel) s c >>=
        fun w ↦ Kr w.1.1 w.1.2 w.2}[b] ≤
      Pr{let b ← ($ᵗ E) >>= Gi}[b] + ε + fuel * callErr (M + 1 + fuel) +
        Rom.missProb bits ^ fuel + callErr M := by
  show Pr{let b ← runS (LeanVM.Prover.searchM lazyOps.perm bits sp 0 fuel) s c >>=
    fun w ↦ Kr w.1.1 w.1.2 w.2}[b] ≤ _
  by_cases hfull : sp.pending.length = rateScalars
  · obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rw [runS_searchM_full hfull, bind_assoc]
    refine (duplex_le hs hfr.freshF_duplexInput
      (fun _ s' c' ↦ runS (LeanVM.Prover.searchM lazyOps.perm bits sp 0 (f' + 1)) s' c' >>=
        fun w ↦ Kr w.1.1 w.1.2 w.2) (fun _ ↦ 0)
      (Pr{let b ← ($ᵗ E) >>= Gi}[b] + ε + ((f' + 1 : ℕ) : ℝ≥0∞) * callErr (M + 1 + (f' + 1)) +
        Rom.missProb bits ^ (f' + 1)) fun u s' c' hpost ↦ ?_).trans ?_
    · rw [zero_add]
      exact search_le bits hbits sp u [] (Nat.le_of_ble_eq_true rfl) Kr Gi ε (M + 1 + (f' + 1))
        (f' + 1) 0 (M + 1) s' c' (by omega) (by omega) hpost.sz
        (Or.inr ⟨hfull, hpost.held, rfl⟩)
        (fun m _ _ ↦ SpFresh.freshF_duplexInput
          (sp := ⟨u, [] ++ [(LeanVM.Prover.nonceOf m, dsPowNonce)], sp.ground⟩)
          fun y hy _ ↦ hpost.freshAll' y hy)
        fun m u' s'' c'' _ _ hsz hq hl hfa ↦
          hpass _ u' s'' c'' hsz hfa (runS_absorbNonce_hit hq _ c'' hl)
    · rw [Finset.sum_const_zero, ENNReal.zero_div, zero_add]
  · have hlt : sp.pending.length < rateScalars := lt_of_le_of_ne hlen hfull
    exact (search_le bits hbits sp sp.state sp.pending hlt Kr Gi ε (M + 1 + fuel) fuel 0 M s c
      (by omega) (by omega) hs (Or.inl ⟨hfull, rfl, rfl⟩)
      (fun m _ _ ↦ (hfr.append (LeanVM.Prover.nonceOf m, dsPowNonce)).freshF_duplexInput)
      fun m u' s'' c'' _ _ hsz hq hl hfa ↦
        hpass _ u' s'' c'' hsz hfa (runS_absorbNonce_hit hq _ c'' hl)).trans le_self_add

/-- **A search of `proverFuel` nonces is paid from the budget**: its calls, the probability that
it finds no nonce, and the error after it. -/
theorem herr_grind {bits : Nat} (hb : bits ≤ Whir.queryGrindingBits) {M r : Nat}
    (hr : 2 * proverFuel + 2 ≤ r) :
    herr (M + 1 + proverFuel) (r - (2 * proverFuel + 2)) +
        (proverFuel * callErr (M + 1 + proverFuel) +
          (Rom.missProb bits ^ proverFuel + callErr M)) ≤ herr M r := by
  have hm := missProb_fuel_le hb
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + (2 * proverFuel + 2) := ⟨r - (2 * proverFuel + 2), by omega⟩
  rw [Nat.add_sub_cancel]
  have h' := herr_step
    (a := 3 * M + 2 + proverFuel * (3 * (M + 1 + proverFuel) + 2)) (b := 1) (M := M)
    (r := r' + (2 * proverFuel + 2)) (M' := M + 1 + proverFuel) (r' := r')
    (Nat.le.intro (k := r' * (3 * proverFuel + 3) + (2 * proverFuel + 2) * (3 * r') +
      3 * proverFuel * M + 9 * proverFuel * proverFuel + 27 * proverFuel + 3 * M + 18)
      (by ring)) (by omega)
  have ecall : (proverFuel : ℝ≥0∞) * callErr (M + 1 + proverFuel) + callErr M =
      ((3 * M + 2 + proverFuel * (3 * (M + 1 + proverFuel) + 2) : ℕ) : ℝ≥0∞) / 2 ^ 512 := by
    rw [callErr, callErr, ← mul_div_assoc, ← ENNReal.add_div]
    exact congrArg (· / (2 : ℝ≥0∞) ^ 512) (by push_cast; ring)
  calc herr (M + 1 + proverFuel) r' + (proverFuel * callErr (M + 1 + proverFuel) +
        (Rom.missProb bits ^ proverFuel + callErr M))
      = (proverFuel * callErr (M + 1 + proverFuel) + callErr M) +
          Rom.missProb bits ^ proverFuel + herr (M + 1 + proverFuel) r' := by ring
    _ ≤ ((3 * M + 2 + proverFuel * (3 * (M + 1 + proverFuel) + 2) : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          ((1 : ℕ) : ℝ≥0∞) / 2 ^ 320 + herr (M + 1 + proverFuel) r' := by
        rw [ecall, Nat.cast_one]
        exact add_le_add (add_le_add le_rfl hm) le_rfl
    _ ≤ herr M (r' + (2 * proverFuel + 2)) := h'

/-- A computation whose run is a value, then a computation. -/
theorem stepLe_bind_of_run {α β : Type} {M r : Nat} {X : OracleComp LSpec β} {v : β}
    {f : β → OracleComp LSpec (α × LazyDriver (List E))} {Y : ProbComp (α × LazyDriver (List E))}
    {s : RomSim} {c : RomCache} (hX : runS X s c = pure ((v, s), c))
    (h : StepLe M r (f v) Y s c) : StepLe M r (X >>= f) Y s c := by
  intro F G hFG
  rw [runS_bind, hX, pure_bind]
  exact h F G hFG

/-- **A proof-of-work search, then a computation, against a uniform challenge**: from a found
nonce, absorbed again with no new call to a state `u`, the computation against the ideal one at
the challenge of `u`. A search that finds no nonce is paid by the error. -/
theorem stepLe_search {α : Type} (bits : Nat) (hb : bits ≤ Whir.queryGrindingBits) {M r : Nat}
    {s : RomSim} {c : RomCache} {sp : Sponge} (hs : Sz M s c) (hfr : SpFresh s c sp)
    (hlen : sp.pending.length ≤ rateScalars) (hr : 2 * proverFuel + 2 ≤ r)
    {f : Option E → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : E → ProbComp (α × LazyDriver (List E))}
    (h : ∀ (x : E) (u : KeccakState) (s' : RomSim) (c' : RomCache),
      Sz (M + 1 + proverFuel) s' c' → FreshAll s' c' u →
      runS (absorbNonce lazyOps.perm sp x) s' c' =
        pure (((Keccak.lane u 3, (⟨u, [], some (challengeOf u)⟩ : Sponge)), s'), c') →
      StepLe (M + 1 + proverFuel) (r - (2 * proverFuel + 2)) (f (some x)) (Y (challengeOf u))
        s' c') :
    StepLe M r (LeanVM.Prover.findNonceM lazyOps.perm bits sp proverFuel >>= f)
      (($ᵗ E) >>= Y) s c := by
  intro F G hFG
  rw [runS_bind, bind_assoc, bind_assoc]
  refine (grind_le bits (hb.trans (by decide)) proverFuel (by norm_num [proverFuel])
    (by norm_num [proverFuel]) hs hfr hlen
    (fun o s' c' ↦ runS (f o) s' c' >>= fun w ↦ F w.1.1 w.1.2 w.2) (fun ch ↦ Y ch >>= G)
    (herr (M + 1 + proverFuel) (r - (2 * proverFuel + 2)))
    fun x u s' c' hsz hfa hrun ↦ h x u s' c' hsz hfa hrun F G hFG).trans ?_
  rw [add_assoc, add_assoc, add_assoc]
  exact add_le_add le_rfl (herr_grind hb hr)

/-! ## The script -/

section Script

variable (fb : History → Nat × List Nat)

/-- **A proof of work asked**: a nonce searched by the driver, a challenge drawn and left by the
ideal driver. -/
theorem stepLe_grind {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb .grind).run d)
      ((driveIdeal fb .grind).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', ⟨state', pending', ground'⟩, trees', front', back', heard', awaiting',
    stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | true => cases program <;> exact stepLe_stop hinv rfl rfl
    | false =>
      cases program with
      | grind bits k =>
        obtain ⟨hb17, -, hmk⟩ := Or.resolve_left hinv.moves Bool.false_ne_true
        have hbd : 2 * proverFuel + 2 ≤ r ∧
            Calls.PCost lazyCosts (fun _ ↦ True) k (r - (2 * proverFuel + 2)) :=
          Or.resolve_left hinv.budget Bool.false_ne_true
        rw [driveLazy_grind]
        show StepLe M r _ (($ᵗ E) >>= fun ch ↦ pure ((), LazyDriver.hear
          ⟨k, ⟨state', pending', some ch⟩, trees', front', back', heard, false, false, failed'⟩
          .grind ())) s c
        refine stepLe_search bits hb17 hinv.sz hinv.fresh hinv.pending hbd.1
          fun x u s' c' hsz hfa hrun ↦ ?_
        exact stepLe_bind_of_run hrun (stepLe_pure
          ⟨⟨rfl, rfl, rfl, rfl, rfl, ht⟩, rfl, Nat.zero_le _, hsz, hfa, Or.inr hmk,
            Or.inr hbd.2⟩ le_rfl)
      | _ => exact stepLe_stop hinv rfl rfl

/-- **A move of the script**, by the driver in the oracles against the ideal driver. -/
theorem stepLe_move (q : Move Word) {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim}
    {c : RomCache} (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps proverFuel fb q).run d) ((driveIdeal fb q).run d') s c := by
  cases q with
  | send x => exact stepLe_send fb x hinv
  | sample => exact stepLe_sample fb hinv
  | grind => exact stepLe_grind fb hinv
  | commit word => exact stepLe_commit fb word hinv
  | query => exact stepLe_query fb hinv
  | rows opened => exact stepLe_rows fb opened hinv

end Script

/-- **The driver against the ideal driver, on any script**, from states of the comparison
(`HInv`): an event of the history of the script's moves, or a failed proof of work, is at most
as likely in the driver's run in the oracles as the event in the ideal driver's run, plus the
error of the states. -/
theorem driver_le : ∀ (c : Rpm.Free (Move Word) Move.Answer Unit) (M r : Nat)
    (d d' : LazyDriver (List E)) (s : RomSim) (cch : RomCache) (Ev : History → Prop),
    HInv M r d d' s cch →
    Pr{let w ← runS ((c.interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run d) s cch}[
        Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← (c.interp (driveIdeal fun _ ↦ (0, []))).run d'}[Ev w.2.heard] + herr M r := by
  intro c
  induction c with
  | pure a =>
    intro M r d d' s cch Ev hinv
    rw [Rpm.Free.interp_pure, StateT.run_pure, runS_pure, Rpm.Free.interp_pure, StateT.run_pure,
      map_pure, map_pure]
    refine le_add_right (le_of_eq (congrArg (fun p : Prop ↦ prEvent (pure p : ProbComp Prop))
      (propext ?_)))
    show (Ev d.heard ∨ d.failed = true) ↔ Ev d'.heard
    rw [hinv.notFailed, hinv.agree.2.2.2.1]
    simp
  | query q k ih =>
    intro M r d d' s cch Ev hinv
    rw [Rpm.Free.interp_query, StateT.run_bind, runS_bind, map_bind, Rpm.Free.interp_query,
      StateT.run_bind, map_bind]
    exact stepLe_move (fun _ ↦ (0, [])) q hinv
      (fun x s' c' ↦ (fun w ↦ Ev w.1.1.2.heard ∨ w.1.1.2.failed = true) <$>
        runS (((k x.1).interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run x.2) s' c')
      (fun z ↦ (fun w ↦ Ev w.2.heard) <$> ((k z.1).interp (driveIdeal fun _ ↦ (0, []))).run z.2)
      fun a d₁ d₁' s' c' M' r' h ↦ ih a M' r' d₁ d₁' s' c' Ev h

/-- **The driver against the ideal driver, on any script** (`DriverLeIdeal`), for a driver whose
sponge holds at most `rateScalars` waiting scalars. The bound on the waiting scalars is needed:
a scalar absorbed by a longer queue is in no lane of the duplex input, so every nonce of a search
would ask `π` at one input, and the search would fail as its first nonce does. -/
theorem driverLeIdeal_fixed :
    ∀ (N b : Nat) (c : Rpm.Free (Move Word) Move.Answer Unit) (d d' : LazyDriver (List E))
      (s : RomSim) (cch : RomCache) (Ev : History → Prop),
      Agree d d' → d.failed = false → d.sponge.pending.length ≤ rateScalars →
      Sized3 N s cch → SpFresh s cch d.sponge →
      (d.stopped = true ∨ LeanVM.Protocol.EndToEnd.Sound.Moves (· ≤ Whir.queryGrindingBits) True
        (fun _ ↦ True) (fun _ ↦ False) d.program) →
      DriverOk b d →
      Pr{let w ← runS ((c.interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run d) s cch}[
          Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
        Pr{let w ← (c.interp (driveIdeal fun _ ↦ (0, []))).run d'}[Ev w.2.heard] +
          ENNReal.ofReal (hybridErr N b) :=
  fun N b c d d' s cch Ev hag hf hp hs hfr hm hb ↦
    driver_le c N b d d' s cch Ev ⟨hag, hf, hp, sz_of_sized3 hs, hfr, hm, hb⟩

/-! ## The opening -/

/-- **The opening's run against the ideal driver's**, from the comparison of the two drivers on
any script (`driverLeIdeal_fixed`): the statement of `opening_le_idealDriver`. After the batching
challenge `ε`, from states of size `N` at which the opening of a table starts fresh, an event of
the history of the script's moves, or a failed proof of work, is at most as likely in the
driver's run in the oracles as the event in the ideal driver's run from the same state, plus
`openErr N` and the term of the proofs of work. -/
theorem opening_le_idealDriver_fixed {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N : Nat} (s : RomSim) (cch : RomCache)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2) choice.logInvRate
      (Zk.point p).toList z table = .query .sample rest)
    (hs : Sized3 N s cch)
    (hfresh : FreshStartAt s cch state
      ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0))
    (Ev : History → Prop) :
    Pr{let w ← runS (((rest ε).interp (driveLazy lazyOps proverFuel fun _ ↦ (0, []))).run
          (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
            state)) s cch}[Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
          (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
            state)}[Ev w.2.heard] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  obtain ⟨first, rest', hl, hfold, -⟩ := ladder_zkValid hvalid
  have hl' : zkLevels choice.n choice.logInvRate = first :: rest' := by
    simp only [zkLevels, hl, Option.getD_some]
  -- the levels' proofs of work and budget
  have hq : ∀ level ∈ first :: rest',
      level.whir.queries ≠ 0 ∧ level.foldGrindingBits ≤ Whir.queryGrindingBits := by
    obtain ⟨f2, r2, hl2, -, -, -, hq2⟩ := LeanPcs.Complete.exists_ladder hvalid.1
    have e : some (first :: rest') = some (f2 :: r2) := hl.symm.trans hl2
    injection e with e
    rw [e]
    exact hq2
  have hcr : Calls.Crude (first :: rest') := by
    obtain ⟨f3, r3, hl3, hcr3⟩ := Calls.ladder_crude hvalid.1
    have e : some (first :: rest') = some (f3 :: r3) := hl.symm.trans hl3
    injection e with e
    rw [e]
    exact hcr3
  have hn : choice.n + 2 ≤ 32 := by
    have := hvalid.1.2.1
    unfold LeanPcs.maxVariables at this
    exact this
  have hM := LeanPcs.Complete.moves_verifyWhir (B := Whir.queryGrindingBits) le_rfl
    (first :: rest') hq (choice.n + 2) (Zk.point p).toList v z commitment.oodValue
  have hC : Calls.PCost lazyCosts (fun _ ↦ True)
      (verifyWhir (first :: rest') (choice.n + 2) (Zk.point p).toList v z commitment.oodValue)
      (lazyCosts.sample + (first :: rest').length * Calls.levelCost lazyCosts) := by
    refine Calls.verifyWhir_cost (c := lazyCosts) ?_ (fun _ _ _ ↦ le_rfl) le_rfl
      (first :: rest') _ _ _ _ _ hn (fun l hm ↦ ⟨(hcr.2 l hm).1, (hcr.2 l hm).2.1⟩)
      (fun l hm ↦ ?_)
    · intro a b hab
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by norm_num) hab)) 2
    · have := (hcr.2 l (List.mem_of_mem_tail hm)).2.2
      show _ ≤ 54
      omega
  -- the script and the program after the batching challenge: a scalar sent, a scalar read
  obtain ⟨k, hk⟩ := tableMoves_eq_sample_send (logInvRate := choice.logInvRate) first rest' hfold
    (Zk.point p).toList z table
  rw [hl', hk] at hrest
  injection hrest with _ hrest'
  obtain ⟨kV, k', hV, hR, hshape⟩ : ∃ (kV k' : E → VerifierProgram (List E)),
      verifyWhir (first :: rest') (choice.n + 2) (Zk.point p).toList v z commitment.oodValue =
        .sample kV ∧ kV ε = .read k' ∧
      sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε state =
        ⟨.read k', ⟨state, [], none⟩,
          [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
            (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
          [], [], [⟨.sample, ε⟩], false, false, false⟩ := by
    unfold openDriver
    rw [hl']
    obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
    obtain rfl : fold = Whir.initialFold := hfold
    exact ⟨_, _, rfl, rfl, rfl⟩
  rw [hV] at hM hC
  have hM2 : LeanVM.Protocol.EndToEnd.Sound.Moves (· ≤ Whir.queryGrindingBits) True
      (fun _ ↦ True) (fun _ ↦ False) (kV ε) := hM ε
  have hC2 := hC.2 ε
  rw [hR] at hM2 hC2
  have hM3 := hM2 ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)
  have hC3 := hC2.2 ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)
  have hbudget : lazyCosts.sample + (first :: rest').length * Calls.levelCost lazyCosts -
      lazyCosts.sample - lazyCosts.read ≤ 2 ^ 81 := by
    have h7 := Nat.mul_le_mul_right (Calls.levelCost lazyCosts) hcr.1
    have hb := lazyProve_budget
    omega
  -- the first move of the two drivers, and the comparison from the state after it
  rw [← hrest', hshape]
  beta_reduce
  rw [interp_send_run, driveLazy_send_first, pure_bind, interp_send_run, driveIdeal_send_first,
    pure_bind]
  have h := driverLeIdeal_fixed N (2 ^ 81) (k ε ())
    (LazyDriver.hear ⟨k' ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0),
      ⟨state, [((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0, dsObserve)],
        none⟩,
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
      [] ++ ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0).toBytes, [],
      [⟨.sample, ε⟩], false, false, false⟩
      (.send ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)) ())
    (LazyDriver.hear ⟨k' ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0),
      ⟨state, [], none⟩,
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
      [], [], [⟨.sample, ε⟩], false, false, false⟩
      (.send ((prodRound (level0Fold ε (Zk.point p).toList z table [])).headD 0)) ())
    s cch Ev ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (Nat.le_of_ble_eq_true rfl) hs hfresh
    (Or.inr hM3)
    (Or.inr (hC3.mono (fun _ h ↦ h) hbudget))
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add (le_of_eq rfl) ?_
  rw [← ENNReal.ofReal_add (by unfold openErr; positivity) (by unfold grindError; positivity)]
  exact ENNReal.ofReal_le_ofReal (hybridErr_le N)

end LeanPcs.Zk

end
