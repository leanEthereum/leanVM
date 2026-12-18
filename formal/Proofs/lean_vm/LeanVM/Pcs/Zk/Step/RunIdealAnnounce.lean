module

public import LeanVM.Pcs.Zk.Step.RunIdealSteps
public import LeanVM.Pcs.Zk.Step.LazyOracle

/-!
# The run against the ideal opening: the announcement

The step S2 of `run_le_ideal` (`announce_step_proved`): from states that hold the out-of-domain
point of the planted root, `announce` computes that point again and starts the opening from a seed
that the simulator holds, but for a coincidence of a fresh answer.

* `gameEnv_run`: a step of the environment is a run of the oracles (`runS`).
* `chains_runS`, `sized3_runS`: a computation of cost at most `Q` adds at most `Q` rooted states,
  so it takes states of size `N`, the rooted states counted, to states of size `N + Q`.
* `HeldAt`, `prEvent_not_heldAt_le`: the forward calls that the simulator answers at the inputs of
  a list stay, but for an inverse answer that is one of the inputs, one input among all the states
  at each call.
* `runS_oodPoint_of_pointAt`: from states that hold the out-of-domain point of a root, the point
  is computed again alike, and nothing changes.
* `seedAt_claimSeed`, `mem_support_runS_openStep`: the seed of a claim is the answer to a
  seed-like edge.
* `announce_cost`: the cost of `announce`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

namespace Announce

/-! ## The step as a run of the oracles -/

/-- **A step of the environment is a run of the oracles**: the move on the game's own state, run
from the simulator's state and the cache. -/
theorem gameEnv_run (choice : ZeroKnowledgeChoice) (q : GMove choice.n) (st : GState choice.n) :
    (gameEnv plainBase choice q).run st =
      (fun r ↦ (r.1.1.1, (r.1.1.2, (r.1.2, r.2)))) <$>
        runS ((gameMove choice q).run st.1) st.2.1 st.2.2 := by
  rw [gameEnv, inRomS_run, inRom_run, Functor.map_map]

/-- The run of the oracles is the real run. -/
theorem runS_eq_runR {α : Type} (X : OracleComp LSpec α) (s : RomSim) (c : RomCache) :
    runS X s c = runR X s c := rfl

/-! ## The rooted states -/

/-- **A step of the simulator adds at most one rooted state.** -/
theorem chains_simStep (q : Common.PermutationQuery Common.SState) (s : RomSim) (c : RomCache)
    {w : (Common.SState × RomSim) × RomCache} (hw : w ∈ support (simStep q s c)) :
    w.1.2.chains.length ≤ s.chains.length + 1 := by
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup s.edges y with _ | x
    · rw [simStep_inverse_new c hy] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact Nat.le_succ _
    · rw [simStep_inverse_hit c hy] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact Nat.le_succ _
  | forward x =>
    rcases hx : Common.forwardLookup s.edges x with _ | y
    · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
      · rw [simStep_of_chain_none c hx hch] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, -, rfl⟩ := hw
        exact Nat.le_succ _
      · rcases hm : Common.shakePadding.unpad (β ++ [Common.blockTo r x]) with _ | m
        · rw [simStep_of_unpad_none c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, -, rfl⟩ := hw
          exact (List.length_cons).le
        · rw [simStep_of_unpad_some c hx hch hm] at hw
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
          obtain ⟨v, -, ec, -, rfl⟩ := hw
          exact (List.length_cons).le
    · rw [simStep_hit c hx] at hw
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact Nat.le_succ _

/-- **A call adds at most its cost to the rooted states.** -/
theorem chains_query (t : LSpec.Domain) (s : RomSim) (c : RomCache) :
    ∀ w ∈ support (runS (liftM (LSpec.query t)) s c),
      w.1.2.chains.length ≤ s.chains.length + callCost t := by
  intro w hw
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact Nat.le_add_right _ _
  · rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact Nat.le_add_right _ _
  · rw [runS_permQuery] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact chains_simStep _ s c hv
  · rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  · rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _

/-- **A computation of cost at most `Q` adds at most `Q` rooted states.** -/
theorem chains_runS {α : Type} (X : OracleComp LSpec α) {Q : Nat} {s : RomSim} {c : RomCache}
    (hX : Common.QueryCostAtMost X callCost Q) :
    ∀ w ∈ support (runS X s c), w.1.2.chains.length ≤ s.chains.length + Q := by
  induction X using OracleComp.inductionOn generalizing Q s c with
  | pure a =>
    intro w hw
    rw [runS_pure] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro w hw
    rw [runS_bind] at hw
    simp only [mem_support_bind_iff] at hw
    obtain ⟨v, hv, hw⟩ := hw
    have h1 := chains_query t s c v hv
    have h2 := ih v.1.1 (hX.2 v.1.1) w hw
    have h3 := hX.1
    omega

/-- **A computation of cost at most `Q` takes states of size `N`, the rooted states counted, to
states of size `N + Q`.** -/
theorem sized3_runS {α : Type} (X : OracleComp LSpec α) {Q N : Nat} {s : RomSim} {c : RomCache}
    (hX : Common.QueryCostAtMost X callCost Q) (h : Sized3 N s c) :
    ∀ w ∈ support (runS X s c), Sized3 (N + Q) w.1.2 w.2 := fun w hw ↦
  ⟨sized_of_mem_support_runS X hX h.1 w hw, by
    have h1 := chains_runS X hX w hw
    have h2 := h.2
    omega⟩

/-! ## The forward calls at the inputs of a list -/

/-- **The forward calls at the inputs of a list stay**: every forward call at an input of `xs`
that the edges of `s` answer, the edges of `s'` answer alike. -/
def HeldAt (xs : List Common.SState) (s s' : RomSim) : Prop :=
  ∀ x ∈ xs, ∀ y, Common.forwardLookup s.edges x = some y →
    Common.forwardLookup s'.edges x = some y

theorem HeldAt.refl (xs : List Common.SState) (s : RomSim) : HeldAt xs s s := fun _ _ _ h ↦ h

theorem HeldAt.trans {xs : List Common.SState} {s₁ s₂ s₃ : RomSim} (h₁ : HeldAt xs s₁ s₂)
    (h₂ : HeldAt xs s₂ s₃) : HeldAt xs s₁ s₃ := fun x hx y h ↦ h₂ x hx y (h₁ x hx y h)

theorem HeldAt.of_edgesLe {xs : List Common.SState} {s s' : RomSim} (h : EdgesLe s s') :
    HeldAt xs s s' := fun x _ y hy ↦ h x y hy

/-- A uniform state is one of the states of a list with probability at most the length of the
list over the number of states. -/
theorem prEvent_mem_le (xs : List Common.SState) :
    Pr{let x ← $ᵗ Common.SState}[x ∈ xs] ≤
      (xs.length : ℝ≥0∞) / (Fintype.card Common.SState : ℝ≥0∞) :=
  (prEvent_mono _ _ _ fun _ hx ↦ List.mem_iff_get.mp hx).trans
    (SampleableType.prEvent_uniformSample_exists_eq_le xs.get)

/-- **A call loses a forward call at an input of a list** with probability at most the length of
the list over the number of states, at an inverse call only. -/
theorem prEvent_not_heldAt_query (xs : List Common.SState) (t : LSpec.Domain) (s : RomSim)
    (c : RomCache) :
    Pr{let w ← runS (liftM (LSpec.query t)) s c}[¬HeldAt xs s w.1.2] ≤
      (callCost t : ℝ≥0∞) * ((xs.length : ℝ≥0∞) / (Fintype.card Common.SState : ℝ≥0∞)) := by
  have hzero : ∀ {γ : Type} (mx : ProbComp ((γ × RomSim) × RomCache)) (b : ℝ≥0∞),
      (∀ w ∈ support mx, HeldAt xs s w.1.2) → Pr{let w ← mx}[¬HeldAt xs s w.1.2] ≤ b :=
    fun mx b h ↦ (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ↦
      not_not.mpr (h w hw)).le.trans zero_le
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · refine hzero _ _ fun w hw ↦ ?_
    rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    exact HeldAt.refl _ _
  · refine hzero _ _ fun w hw ↦ ?_
    rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, -, rfl⟩ := hw
    exact HeldAt.refl _ _
  · cases q with
    | forward x =>
      refine hzero _ _ fun w hw ↦ ?_
      have hw' : w ∈ support (runR (lazyOps.perm x) s c) := hw
      exact HeldAt.of_edgesLe (mem_support_runR_perm hw').1
    | inverse y =>
      rw [runS_permQuery, prEvent_map]
      show Pr{let w ← simStep (.inverse (SState.toRpm y)) s c}[¬HeldAt xs s w.1.2] ≤
        ((1 : ℕ) : ℝ≥0∞) * _
      rw [Nat.cast_one, one_mul]
      rcases hy : Common.inverseLookup s.edges (SState.toRpm y) with _ | x
      · rw [simStep_inverse_new c hy, bind_pure_comp, prEvent_map]
        refine (prEvent_mono _ _ _ fun x hx ↦ ?_).trans (prEvent_mem_le xs)
        by_contra hmem
        refine hx fun x' hx' y' hy' ↦ ?_
        rw [forwardLookup_cons_of_ne (x' := x') (by rintro rfl; exact hmem hx')]
        exact hy'
      · refine hzero _ _ fun w hw ↦ ?_
        rw [simStep_inverse_hit c hy] at hw
        simp only [support_pure, Set.mem_singleton_iff] at hw
        subst hw
        exact HeldAt.refl _ _
  · refine hzero _ _ fun w hw ↦ ?_
    rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact HeldAt.refl _ _
  · refine hzero _ _ fun w hw ↦ ?_
    rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact HeldAt.refl _ _

/-- **A computation of cost at most `Q` loses a forward call at an input of a list** with
probability at most `Q` times the length of the list over the number of states. -/
theorem prEvent_not_heldAt_le {α : Type} (xs : List Common.SState) (X : OracleComp LSpec α)
    {Q : Nat} {s : RomSim} {c : RomCache} (hX : Common.QueryCostAtMost X callCost Q) :
    Pr{let w ← runS X s c}[¬HeldAt xs s w.1.2] ≤
      (Q : ℝ≥0∞) * ((xs.length : ℝ≥0∞) / (Fintype.card Common.SState : ℝ≥0∞)) := by
  induction X using OracleComp.inductionOn generalizing Q s c with
  | pure a =>
    rw [runS_pure]
    refine (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw ↦ ?_).le.trans zero_le
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact not_not.mpr (HeldAt.refl _ _)
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    rw [runS_bind]
    refine (prEvent_bind_le_prEvent_add _ _ (fun v ↦ ¬HeldAt xs s v.1.2) _
      (ε := ((Q - callCost t : ℕ) : ℝ≥0∞) *
        ((xs.length : ℝ≥0∞) / (Fintype.card Common.SState : ℝ≥0∞))) fun v hv ↦ ?_).trans ?_
    · exact (prEvent_mono _ _ _ fun w hw h ↦ hw ((not_not.mp hv).trans h)).trans
        (ih v.1.1 (hX.2 v.1.1))
    · refine (add_le_add (prEvent_not_heldAt_query xs t s c) le_rfl).trans (le_of_eq ?_)
      rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hX.1]

/-- The bound of `prEvent_not_heldAt_le` for at most `32` inputs, in closed form. -/
theorem heldErr_le {Q k : Nat} (hk : k ≤ 32) :
    (Q : ℝ≥0∞) * ((k : ℝ≥0∞) / (Fintype.card Common.SState : ℝ≥0∞)) ≤
      ENNReal.ofReal ((Q : ℝ) * 32 / 2 ^ 600) := by
  rw [Common.card_sState, mul_div_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, Nat.cast_pow,
    Nat.cast_ofNat]
  exact mul_le_mul' le_rfl (ENNReal.div_le_div (by exact_mod_cast hk)
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))

/-! ## The point computed again -/

/-- The coordinates of a list at its indices are the list. -/
theorem map_range_getD (z : List E) : ((List.range z.length).map fun b ↦ z.getD b 0) = z := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

/-- **Inputs that are edges are answered again by the same states**, and nothing changes: the
calls of the coordinates of a list of indices give the coordinates that the edges hold. -/
theorem runS_coords_held (shape : Shape) (root : Digest320) (z : List E) (s : RomSim)
    (c : RomCache) :
    ∀ bs : List Nat,
      (∀ b ∈ bs, ∃ y, Common.forwardLookup s.edges (oodState shape root b) = some y ∧
        oodCoord (SState.ofRpm y) = z.getD b 0) →
      runS (bs.mapM fun b ↦ oodCoord <$> lazyOps.perm (oodInput shape root b)) s c =
        pure ((bs.map fun b ↦ z.getD b 0, s), c)
  | [], _ => by rw [List.mapM_nil, runS_pure, List.map_nil]
  | b :: bs, h => by
    obtain ⟨y, hy, hk⟩ := h b List.mem_cons_self
    have hy' : Common.forwardLookup s.edges (SState.toRpm (oodInput shape root b)) = some y := hy
    have ih := runS_coords_held shape root z s c bs fun b' hb' ↦
      h b' (List.mem_cons_of_mem _ hb')
    rw [List.mapM_cons, runS_bind, runS_map, runS_perm, simStep_hit c hy']
    simp only [map_pure, pure_bind, bind_pure_comp, runS_map, ih, List.map_cons, hk]

/-- **From states that hold the out-of-domain point of a root, the point is computed again
alike**, and nothing changes. -/
theorem runS_oodPoint_of_pointAt {n r : Nat} {s : RomSim} {root : Digest320} {z : List E}
    (h : PointAt n r s root z) (c : RomCache) :
    runS (oodPointWith lazyOps.perm ⟨n + 2, r⟩ root) s c = pure ((z, s), c) := by
  rw [oodPointWith_eq, runS_coords_held ⟨n + 2, r⟩ root z s c _ fun b hb ↦
    h.2 b (List.mem_range.mp hb)]
  have e : ((List.range (n + 2)).map fun b ↦ z.getD b 0) = z := by
    rw [← h.1]
    exact map_range_getD z
  exact congrArg (fun l ↦ (pure ((l, s), c) : ProbComp _)) e

/-- The out-of-domain point that the simulator holds stays where its forward calls stay. -/
theorem pointAt_of_heldAt {n r : Nat} {s s' : RomSim} {root : Digest320} {z : List E}
    (h : PointAt n r s root z)
    (hheld : HeldAt ((List.range (n + 2)).map (oodState ⟨n + 2, r⟩ root)) s s') :
    PointAt n r s' root z :=
  ⟨h.1, fun b hb ↦ by
    obtain ⟨y, hy, hk⟩ := h.2 b hb
    exact ⟨y, hheld _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩) y hy, hk⟩⟩

/-! ## The seed -/

/-- The seed input of an opening is seed-like. -/
theorem seedLike_seedInput (iv : Digest256) (a : UInt64) :
    SeedLike (SState.toRpm (seedInput iv #v[a, 0, 0, 0])) := by
  intro i h5 h25
  rw [shake_ofRpm_toRpm, lane_eq_getElem _ _ h25, seedInput, Vector.getElem_ofFn]
  by_cases h8 : i < 8
  · obtain rfl | rfl | rfl : i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · simp only [show ¬i < 4 by omega, h8, ↓reduceDIte]

/-- **The seed of a claim is held by the simulator** once it is computed. -/
theorem seedAt_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (s : RomSim) (c : RomCache) :
    ∀ w ∈ support (runS (claimSeedWith lazyOps.perm shape commitment claim) s c),
      SeedAt w.1.2 w.1.1 := by
  intro w hw
  rw [claimSeedWith, runS_bind, mem_support_bind_iff] at hw
  obtain ⟨v, -, hw⟩ := hw
  have hw' : w ∈ support (runR (lazyOps.perm (seedInput
      #v[v.1.1[0], v.1.1[1], v.1.1[2], v.1.1[3]] #v[v.1.1[4], 0, 0, 0])) v.1.2 v.2) := hw
  obtain ⟨-, -, y, hy, hwy⟩ := mem_support_runR_perm hw'
  exact ⟨_, seedLike_seedInput _ _, by rw [hwy, shake_toRpm_ofRpm]; exact hy⟩

/-- **The start of an opening from states that hold the out-of-domain point of the root**: the
point is computed again alike, and the simulator holds the seed. -/
theorem mem_support_runS_openStep {n r : Nat} {commitment : Commitment} {p : Vector E n}
    {value : E} {s : RomSim} {c : RomCache} {z : List E}
    (hz : PointAt n r s commitment.root z) :
    ∀ w ∈ support (runS (openStep n r commitment p value) s c),
      w.1.1.1 = z ∧ SeedAt w.1.2 w.1.1.2 := by
  intro w hw
  rw [openStep, runS_bind, runS_oodPoint_of_pointAt hz, pure_bind, runS_bind,
    mem_support_bind_iff] at hw
  obtain ⟨u, hu, hw⟩ := hw
  rw [runS_pure, support_pure, Set.mem_singleton_iff] at hw
  subst hw
  exact ⟨rfl, seedAt_claimSeed _ _ _ _ _ u hu⟩

/-! ## The cost -/

/-- **The costs of the Merkle-lazy game's oracles in entries of the states**: a call of the tree
hash costs one, at most the blocks of its message, and a call of `π` one. -/
theorem hashCost_callCost : Calls.HashCost callCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) callCost
    (.inl (.inr (.inl data)))).mono (by simp [callCost, Calls.blocks])
  perm x := Common.isWeightBound_query (spec := LSpec) callCost
    (.inl (.inr (.inr (.forward x))))

/-- **The start of an opening costs at most `openCost`**, on a table of at most `2^32` words. -/
theorem openStep_cost {n r : Nat} (hn : n + 2 ≤ 32) (commitment : Commitment) (p : Vector E n)
    (value : E) :
    Common.QueryCostAtMost (openStep n r commitment p value) callCost openCost := by
  unfold openStep
  refine ((Calls.oodPointWith_cost hashCost_callCost ⟨n + 2, r⟩ commitment.root).bind
    fun oodPoint ↦ (Calls.claimSeedWith_cost hashCost_callCost ⟨n + 2, r⟩ commitment
      ⟨Zk.point p, value⟩).bind (b := 0) fun seed ↦ Common.isWeightBound_pure _ _ _).mono ?_
  have h10 : openCost = 1024 := by norm_num [openCost]
  simp only [Calls.blocks, h10]
  omega

/-- **The cost of `announce`**: the distinguisher's calls and `openCost`. -/
theorem announce_cost {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂)
    (o : E) (g : GameState choice.n) :
    Common.QueryCostAtMost ((gameMove choice (.announce o)).run g) callCost (Q₂ + openCost) := by
  have hn : choice.n + 2 ≤ 32 := hvalid.1.2.1
  rw [gameMove_announce_run]
  refine (hcalls _).bind fun pd ↦ ?_
  split
  · exact (openStep_cost hn _ _ _).bind (b := 0) fun w ↦ Common.isWeightBound_pure _ _ _
  · exact Common.isWeightBound_pure _ _ _

end Announce

open Announce

/-! ## The announcement -/

/-- **The announcement.** From states of size `N` with the invariant of the simulator that hold
the point `z` of the planted root, for a distinguisher that chooses its point in at most `Q₂`
calls, `announce` leaves what `AnnouncePost` says but with probability `announceErr N Q₂`. -/
theorem announce_step_proved {choice : ZeroKnowledgeChoice}
    (hvalid : ZkValid choice.n choice.logInvRate) {N Q₂ : Nat} (st : GState choice.n)
    (z : List E) (o : E) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.lift (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let w ← (gameEnv plainBase choice (.announce o)).run st}[
        ¬AnnouncePost choice N Q₂ st z o w] ≤ ENNReal.ofReal (announceErr N Q₂) := by
  have hn : choice.n + 2 ≤ 32 := hvalid.1.2.1
  have hcost := announce_cost hvalid hcalls o st.1
  have hsz := sized3_runS _ hcost hs
  have hsim := simInv_kept _ hcost hs hinv
  rw [gameEnv_run, prEvent_map]
  rw [gameMove_announce_run, runS_bind] at hsz hsim ⊢
  refine (prEvent_mono _ _ (fun r ↦ ¬SimInv r.1.2 r.2 ∨ (SimInv r.1.2 r.2 ∧
      ¬AnnouncePost choice N Q₂ st z o (r.1.1.1, (r.1.1.2, (r.1.2, r.2))))) fun r h ↦ ?_).trans
    ((prEvent_or_le _ _ _).trans ?_)
  · by_cases hi : SimInv r.1.2 r.2
    exacts [Or.inr ⟨hi, h⟩, Or.inl hi]
  rw [announceErr, add_comm (_ / _), ENNReal.ofReal_add (by unfold invErr; positivity)
    (by positivity)]
  refine add_le_add hsim ?_
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun v ↦ ¬HeldAt ((List.range (choice.n + 2)).map
      (oodState ⟨choice.n + 2, choice.logInvRate⟩
        (plantedRoot choice.n choice.logInvRate st.1.levels))) st.2.1 v.1.2) _ (ε := 0)
    fun v hv hheld ↦ ?_).trans ?_
  · refine (prEvent_eq_zero_of_forall_mem_support _ _ fun r hr ↦ ?_).le
    rintro ⟨hinv', hpost⟩
    have hsize : Sized3 (N + Q₂ + openCost) r.1.2 r.2 := by
      rw [Nat.add_assoc]
      exact hsz r ((mem_support_bind_iff _ _ _).mpr ⟨v, hv, hr⟩)
    cases hh : Zk.hides v.1.1.1
    · simp only [hh, Bool.false_eq_true, ↓reduceIte, runS_pure, support_pure,
        Set.mem_singleton_iff] at hr
      subst hr
      exact hpost ⟨hsize, hinv', rfl⟩
    · simp only [hh, ↓reduceIte] at hr
      rw [runS_bind, mem_support_bind_iff] at hr
      obtain ⟨u, hu, hr⟩ := hr
      rw [runS_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      obtain ⟨rfl, hseed⟩ := mem_support_runS_openStep
        (commitment := ⟨plantedRoot choice.n choice.logInvRate st.1.levels, o⟩)
        (pointAt_of_heldAt hz (not_not.mp hheld)) u hu
      exact hpost ⟨hsize, hinv', rfl, hh, rfl, u.1.1.2, rfl, hseed⟩
  · rw [add_zero]
    exact (prEvent_not_heldAt_le _ _ (hcalls _)).trans (heldErr_le (by
      rw [List.length_map, List.length_range]
      exact hn))

end LeanPcs.Zk

end
