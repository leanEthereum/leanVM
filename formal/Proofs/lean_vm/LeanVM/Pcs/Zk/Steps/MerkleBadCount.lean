module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The queries of `H` of the Merkle-lazy game

The cost of a query of the Merkle-lazy game in queries of `H`: one for a call of the Merkle hash
and for a call of `π` or `π⁻¹`, none for a coin, a programmed point or a record.

* `lazyGame_hashCost`: the game makes at most `Q + 2^34` such queries. The honest side's are
  counted as the real prover's are (`LeanVM.Pcs.Calls`), a call of `H` one query: the planted
  trees (`plantFirst_cost`, `plantLevels_cost`), the out-of-domain points and the seed, the
  verifier's run, and the script's moves run by the driver (`interp_cost`, by induction on the
  moves, the verifier's program left as the budget), each at most as the real prover's.
* `hashedCount_le_of_cost`: a computation within a cost appends at most that many queries of `H` to
  the log of the logged run, from every state.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec

/-- The cost of a query of the Merkle-lazy game in queries of `H`: one for a call of the Merkle
hash and for a call of `π` or `π⁻¹`, none for a coin, a programmed point or a record. -/
def hashCost : LSpec.Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

/-- The number of queries of `H` in a log. -/
def hashedCount (log : List LazyEvent) : Nat :=
  (log.filter fun event ↦ match event with | .hashed _ => true | _ => false).length

/-- The cost of a query of the two random oracles in queries of `H`. -/
def hfCost : LeanVM.RpmVcv.HFSpec.Domain → Nat
  | .inr (.inl _) => 1
  | _ => 0

/-- Counting queries of `H` is additive. -/
theorem hashedCount_append (a b : List LazyEvent) :
    hashedCount (a ++ b) = hashedCount a + hashedCount b := by
  simp [hashedCount, List.filter_append]

/-- A query of the two random oracles appends `hfCost` queries of `H`. -/
theorem hashedCount_hashedEvent (t : LeanVM.RpmVcv.HFSpec.Domain) :
    hashedCount (hashedEvent t) = hfCost t := by
  rcases t with n | m | x <;> simp [hashedEvent, hfCost, hashedCount]

/-- **The logged random oracles append at most the computation's queries of `H`**. -/
theorem hashedCount_oracle {α : Type} (X : OracleComp LeanVM.RpmVcv.HFSpec α) (n : Nat)
    (hX : Common.QueryCostAtMost X hfCost n) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support ((simulateQ loggedBase.oracle X).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + n := by
  induction X using OracleComp.inductionOn generalizing n s with
  | pure a => intro z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have h1 : p.2.2 = s.2 ++ hashedEvent t := by
      simp only [loggedBase, StateT.run_mk, support_map, Set.mem_image] at hp
      obtain ⟨r, -, rfl⟩ := hp
      rfl
    have := ih p.1 (n - hfCost t) (hX.2 p.1) p.2 z hz
    rw [h1, hashedCount_append, hashedCount_hashedEvent] at this
    omega

/-- The cost of a query of the adversary on bytes in queries of `H`: a call of `H`, `π` or
`π⁻¹` one, a coin none. -/
def advCost : LeanVM.RpmVcv.RSpec.Domain → Nat
  | .inl _ => 0
  | _ => 1

/-- A query of `ZSpec` read on bytes costs its `hashCost`. -/
theorem cost_toRSpec_adv (t : ZSpec.Domain) :
    Common.QueryCostAtMost (toRSpec t) advCost (hashCost (.inl t)) := by
  rcases t with n | data | q
  · exact Common.isWeightBound_query (spec := LeanVM.RpmVcv.RSpec) _ (.inl n)
  · exact Common.isWeightBound_map _
      (Common.isWeightBound_query (spec := LeanVM.RpmVcv.RSpec) _ (.inr (.inl data)))
  · exact Common.isWeightBound_map _ (Common.isWeightBound_query
      (spec := LeanVM.RpmVcv.RSpec) _ (.inr (.inr (permQueryToRpm q))))

/-- The simulator's rooted answer makes at most one query of `H`. -/
theorem cost_rootedAnswer2 (β : List (Common.DigestBytes × Common.KRest))
    (x : Common.KState) :
    Common.QueryCostAtMost (Common.rootedAnswer2 Common.keccakPadding β x) hfCost 1 := by
  unfold Common.rootedAnswer2
  split
  · exact LeanPcs.Calls.cost_bind (a := 1) (b := 0)
      (Common.isWeightBound_query (spec := LeanVM.RpmVcv.HFSpec) hfCost (.inr (.inl _)))
      (fun d ↦ LeanPcs.Calls.cost_bind (a := 0) (b := 0)
        (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
        (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl) le_rfl
  · exact (Common.isWeightBound_query (spec := LeanVM.RpmVcv.HFSpec) hfCost (.inr (.inr x))).mono
      (Nat.zero_le _)

/-- The simulator makes at most one query of `H` for each call. -/
theorem cost_simulator2 (q : Common.PermutationQuery Common.KState) (σ : RomSim) :
    Common.QueryCostAtMost ((Common.simulator2 Common.keccakPadding q).run σ) hfCost 1 := by
  rcases q with x | y
  · simp only [Common.simulator2, StateT.run_mk]
    split
    · exact Common.isWeightBound_pure _ _ _
    · split
      · exact LeanPcs.Calls.cost_bind (a := 1) (b := 0) (cost_rootedAnswer2 _ _)
          (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
      · exact LeanPcs.Calls.cost_bind (a := 0) (b := 0)
          (Common.isWeightBound_query (spec := LeanVM.RpmVcv.HFSpec) hfCost (.inr (.inr x)))
          (fun _ ↦ Common.isWeightBound_pure _ _ _) (Nat.zero_le _)
  · simp only [Common.simulator2, StateT.run_mk]
    split
    · exact Common.isWeightBound_pure _ _ _
    · exact LeanPcs.Calls.cost_bind (a := 0) (b := 0)
        (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
        (fun _ ↦ Common.isWeightBound_pure _ _ _) (Nat.zero_le _)

/-- The adversary's oracles make at most one query of `H` for each query. -/
theorem cost_advImpl2 (t : LeanVM.RpmVcv.RSpec.Domain) (σ : RomSim) :
    Common.QueryCostAtMost ((Common.advImpl2 Common.keccakPadding t).run σ) hfCost
      (advCost t) := by
  rcases t with n | m | q
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact LeanPcs.Calls.cost_bind (a := 0) (b := 0)
      (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
      (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact LeanPcs.Calls.cost_bind (a := 1) (b := 0)
      (Common.isWeightBound_query (spec := LeanVM.RpmVcv.HFSpec) hfCost (.inr (.inl _)))
      (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
  · exact cost_simulator2 q σ

/-- A query of the Merkle-lazy game appends at most its `hashCost` queries of `H`. -/
theorem hashedCount_step (t : LSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((lazyImpl loggedBase t).run σ).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + hashCost t := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · intro z hz
    have hc : Common.QueryCostAtMost ((simulateQ (Common.advImpl2 Common.keccakPadding)
        (toRSpec t)).run σ) hfCost (hashCost (.inl t)) :=
      Common.isWeightBound_run_simulateQ _ _ _ cost_advImpl2 (cost_toRSpec_adv t) σ
    exact hashedCount_oracle _ _ hc s z hz
  · intro z hz
    simp only [lazyImpl, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [hashCost, hashedCount]
  · intro z hz
    simp only [lazyImpl, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [hashCost, hashedCount]

/-- **A computation within a cost appends at most that many queries of `H` to the log** of the
logged run, from every state. -/
theorem hashedCount_le_of_cost {α : Type} (X : OracleComp LSpec α) (n : Nat)
    (hX : Common.QueryCostAtMost X hashCost n) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((simulateQ (lazyImpl loggedBase) X).run σ).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + n := by
  induction X using OracleComp.inductionOn generalizing n σ s with
  | pure a => intro z hz; simp at hz; subst hz; simp
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hX
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have h1 := hashedCount_step t σ s p hp
    have := ih p.1.1 (n - hashCost t) (hX.2 p.1.1) p.1.2 p.2 z hz
    omega

/-! ## The costs of the honest side -/

/-- **The costs of the Merkle-lazy game's oracles**: a call of the Merkle hash costs one query,
at most the blocks of its message, and a call of `π` one. -/
theorem hashCost_lazyOps : LeanPcs.Calls.HashCost hashCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) hashCost (.inl (.inr (.inl data)))).mono
    (by simp [hashCost, LeanPcs.Calls.blocks])
  perm x := Common.isWeightBound_query (spec := LSpec) hashCost (.inl (.inr (.inr (.forward x))))

/-- **A phase of the distinguisher, then a continuation**: the phase's budget `B` and what it
leaves for the continuation, with `E` more. -/
theorem liftL_bind_cost {α β : Type} (c : Rpm.Comp α) (B E : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp LSpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) hashCost (r + E)) :
    Common.QueryCostAtMost (lazyOps.lift c >>= f) hashCost (B + E) := by
  induction c generalizing B with
  | pure a => simpa [lazyOps] using hf a B hc
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : lazyOps.lift (Rpm.Free.query q k) >>= f =
        askL q >>= fun r ↦ lazyOps.lift (k r) >>= f := by
      simp only [lazyOps, Rpm.Free.interp_query, bind_assoc]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askL]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [hashCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- The last phase of the distinguisher. -/
theorem liftL_cost {α : Type} (c : Rpm.Comp α) (B : Nat)
    (hc : c.QueryCostAtMost Rpm.permutationCallCost B) :
    Common.QueryCostAtMost (lazyOps.lift c) hashCost B := by
  induction c generalizing B with
  | pure a => trivial
  | query q k ih =>
    obtain ⟨hq, hk⟩ := hc
    have e : lazyOps.lift (Rpm.Free.query q k) = askL q >>= fun r ↦ lazyOps.lift (k r) := by
      simp only [lazyOps, Rpm.Free.interp_query]
    rw [e]
    rcases q with n | x | y <;>
    · simp only [askL]
      rw [Common.isWeightBound_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u _ (hk u)).mono ?_⟩ <;>
        simp only [hashCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- **Coins cost nothing.** -/
theorem liftL_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c)) hashCost 0 := by
  induction c with
  | pure a => trivial
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun i ↦ ih i⟩

/-- A planted tree of `2^height` leaves costs at most `2^height` queries of `H`. -/
theorem plantLevels_cost (height : Nat) :
    Common.QueryCostAtMost (plantLevels lazyOps height) hashCost (2 ^ height) := by
  unfold plantLevels
  refine LeanPcs.Calls.cost_bind (a := 2 ^ height * 0) (b := 2 ^ height) ?_
    (fun leaves ↦ LeanPcs.Calls.cost_bind (LeanPcs.Calls.levelsWithHash_cost hashCost_lazyOps _ _)
      (fun _ ↦ LeanPcs.Calls.cost_pure _ 0) le_rfl) (by omega)
  have h := LeanPcs.Calls.arrayMapM_cost (w := hashCost) (fun _ ↦ lazyOps.lift
    (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height)) fun _ _ ↦ liftL_liftCoins_cost _
  rw [Array.size_range] at h
  exact h

/-- The levels of the lazy tree of level `0` cost at most `2^logDomain` queries of `H`. -/
theorem plantFirst_cost (shape : Shape) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    Common.QueryCostAtMost (plantFirst lazyOps shape) hashCost (2 ^ first.logDomain) := by
  unfold plantFirst
  rw [hl]
  exact plantLevels_cost _

/-! ## The driver's moves -/

section Driver

open LeanPcs.Calls (Costs PCost)

variable {A : Type} (c : Costs)

/-- **The driver is within its budget**: it is stopped, or its program is within `b`. -/
def DriverOk (b : Nat) (d : LazyDriver A) : Prop :=
  d.stopped = true ∨ PCost c (fun _ ↦ True) d.program b

/-- More budget, still within. -/
theorem DriverOk.mono {b b' : Nat} {d : LazyDriver A} (h : DriverOk c b d) (hb : b ≤ b') :
    DriverOk c b' d :=
  h.imp_right fun h ↦ h.mono (fun _ h ↦ h) hb

/-- **A move costs at most `s` of `b` and leaves a driver within `b - s`.** -/
def StepOk {α : Type} (b s : Nat) (x : OracleComp LSpec (α × LazyDriver A)) : Prop :=
  s ≤ b ∧ Common.QueryCostAtMost x hashCost s ∧ ∀ z ∈ support x, DriverOk c (b - s) z.2

variable {c}

/-- A move that costs nothing. -/
theorem StepOk.pure {α : Type} {b : Nat} (a : α) {d : LazyDriver A} (h : DriverOk c b d) :
    StepOk c b 0 (Pure.pure (a, d) : OracleComp LSpec (α × LazyDriver A)) :=
  ⟨Nat.zero_le _, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa using h⟩

/-- A move that stops the driver. -/
theorem StepOk.stop {α : Type} {b : Nat} (a : α) (d : LazyDriver A) (q : Move Unit)
    (r : q.Answer) :
    StepOk c b 0 (Pure.pure (a, d.stop.hear q r) : OracleComp LSpec (α × LazyDriver A)) :=
  StepOk.pure a (Or.inl rfl)

/-- A step, then a step. -/
theorem StepOk.bind {α β : Type} {b s₁ s₂ : Nat} {x : OracleComp LSpec α}
    {f : α → OracleComp LSpec (β × LazyDriver A)} (hx : Common.QueryCostAtMost x hashCost s₁)
    (hs : s₁ + s₂ ≤ b) (hf : ∀ v, StepOk c (b - s₁) s₂ (f v)) :
    StepOk c b (s₁ + s₂) (x >>= f) := by
  refine ⟨hs, LeanPcs.Calls.cost_bind_of_support hx fun v _ ↦ (hf v).2.1, fun z hz ↦ ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨v, -, hz⟩ := hz
  have := (hf v).2.2 z hz
  rwa [Nat.sub_sub] at this

/-- Weaken the budget a step is judged in. -/
theorem StepOk.mono_b {α : Type} {b b' s : Nat} {x : OracleComp LSpec (α × LazyDriver A)}
    (h : StepOk c b s x) (hb : b ≤ b') : StepOk c b' s x :=
  ⟨h.1.trans hb, h.2.1, fun z hz ↦ (h.2.2 z hz).mono c (by omega)⟩

/-- The costs a driver's budget is spent at: a read or a sample at least one call, a grind at
least `2 fuel + 2`, a commitment of `2^h` leaves at least `2^h + 2`. -/
structure CostsFit (c : Costs) (fuel : Nat) : Prop where
  read : 1 ≤ c.read
  sample : 1 ≤ c.sample
  grind : 2 * fuel + 2 ≤ c.grind
  commit : ∀ h, 2 ^ h + 2 ≤ c.commit h
  query : ∀ p, c.query p = 0

variable (fuel : Nat) (fallback : History → Nat × List Nat)

/-- A step of a stopped driver, or one that spends within its budget. -/
theorem StepOk.pure_stopped {α : Type} {b s : Nat} (hs : s ≤ b) (a : α) {d : LazyDriver A}
    (h : d.stopped = true) :
    StepOk c b s (Pure.pure (a, d) : OracleComp LSpec (α × LazyDriver A)) :=
  ⟨hs, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl h⟩

/-- A computation of cost nothing, from a list. -/
theorem forM_cost_zero {α : Type} (f : α → OracleComp LSpec PUnit)
    (hf : ∀ a, Common.QueryCostAtMost (f a) hashCost 0) :
    ∀ l : List α, Common.QueryCostAtMost (l.forM f) hashCost 0
  | [] => by simp [Common.isWeightBound_pure]
  | a :: l => by
    exact LeanPcs.Calls.cost_bind (hf a) (fun _ ↦ forM_cost_zero f hf l) le_rfl

/-- A send is a read of the program: one call. -/
theorem step_send (hfit : CostsFit c fuel) (x : E) (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback (.send x)).run d) := by
  have := hfit.read
  simp only [driveLazy, StateT.run]
  split
  · next k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      exact ⟨1 + 0, StepOk.bind (LeanPcs.Calls.absorb_cost hashCost_lazyOps _ _ _) (by omega)
        fun sponge ↦ StepOk.pure _ (Or.inr ((h2 x).mono (fun _ h ↦ h) (by omega)))⟩
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A sample is one squeeze. -/
theorem step_sample (hfit : CostsFit c fuel) (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback .sample).run d) := by
  have := hfit.sample
  simp only [driveLazy, StateT.run]
  split
  · next k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      exact ⟨1 + 0, StepOk.bind (LeanPcs.Calls.squeeze_cost hashCost_lazyOps _) (by omega)
        fun ⟨challenge, sponge⟩ ↦
          StepOk.pure _ (Or.inr ((h2 challenge).mono (fun _ h ↦ h) (by omega)))⟩
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A grind is a search of `fuel` nonces and the nonce's absorption. -/
theorem step_grind (hfit : CostsFit c fuel) (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback .grind).run d) := by
  have := hfit.grind
  simp only [driveLazy, StateT.run]
  split
  · next bits k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      refine ⟨2 * fuel + 2, StepOk.bind (s₂ := 2)
        (LeanPcs.Calls.findNonceM_cost hashCost_lazyOps _ _ _) (by omega) fun v ↦ ?_⟩
      rcases v with _ | n
      · exact StepOk.pure_stopped (by omega) _ rfl
      · exact StepOk.bind (s₂ := 0) (LeanPcs.Calls.absorbNonce_cost hashCost_lazyOps _ _)
          (by omega) fun ⟨_, sponge⟩ ↦
            StepOk.pure _ (Or.inr (h2.mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A commitment plants the tree and absorbs its root. -/
theorem step_commit (hfit : CostsFit c fuel) (word : Word) (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback (.commit word)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next height width row k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨-, -, -, h1, h2⟩ := hd
      have := hfit.commit height
      refine ⟨0 + (2 ^ height + (1 + (1 + 0))), StepOk.bind (Common.isWeightBound_query
        (spec := LSpec) hashCost (.inr (.inr _))) (by omega) fun _ ↦ ?_⟩
      refine StepOk.bind (plantLevels_cost height) (by omega) fun levels ↦ ?_
      refine StepOk.bind (LeanPcs.Calls.absorb_cost hashCost_lazyOps _ _ _) (by omega) fun _ ↦ ?_
      refine StepOk.bind (LeanPcs.Calls.absorb_cost hashCost_lazyOps _ _ _) (by omega) fun _ ↦ ?_
      exact StepOk.pure _ (Or.inr (h2.mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A query asks for an opening and costs nothing. -/
theorem step_query (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback .query).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next i ps complete k heqs heqa heqp =>
    split
    · exact ⟨0, StepOk.stop _ _ _ _⟩
    · refine ⟨0, StepOk.pure _ ?_⟩
      rcases hd with hd | hd
      · rw [heqs] at hd; exact absurd hd (by simp)
      · exact Or.inr hd
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- The rows of an opening program their leaves and cost nothing. -/
theorem step_rows (hfit : CostsFit c fuel) (opened : List (List K)) (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback (.rows opened)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next i ps complete k heqs heqa heqp =>
    split
    · exact ⟨0, StepOk.stop _ _ _ _⟩
    · rcases hd with hd | hd
      · rw [heqs] at hd; exact absurd hd (by simp)
      · rw [heqp] at hd
        obtain ⟨-, -, h2⟩ := hd
        have hq := hfit.query ps.length
        refine ⟨0 + 0, StepOk.bind (forM_cost_zero _ (fun ⟨x, leaf⟩ ↦
          Common.isWeightBound_query (spec := LSpec) hashCost (.inr (.inl _))) _) (by omega)
          fun _ ↦ ?_⟩
        exact StepOk.pure _ (Or.inr ((h2 opened).mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- **A step of the driver within the budget** of its program. -/
theorem step (hfit : CostsFit c fuel) (q : Move Word) (d : LazyDriver A) (b : Nat)
    (hd : DriverOk c b d) :
    ∃ s, StepOk c b s ((driveLazy lazyOps fuel fallback q).run d) := by
  cases q with
  | send x => exact step_send fuel fallback hfit x d b hd
  | sample => exact step_sample fuel fallback hfit d b hd
  | grind => exact step_grind fuel fallback hfit d b hd
  | commit word => exact step_commit fuel fallback hfit word d b hd
  | query => exact step_query fuel fallback d b hd
  | rows opened => exact step_rows fuel fallback hfit opened d b hd

/-- **The script's moves, run by the driver, cost at most the budget of the program**. -/
theorem interp_cost (hfit : CostsFit c fuel) {β : Type} :
    ∀ (X : Rpm.Free (Move Word) Move.Answer β) (d : LazyDriver A) (b : Nat), DriverOk c b d →
      Common.QueryCostAtMost ((X.interp (driveLazy lazyOps fuel fallback)).run d) hashCost b
  | .pure a, d, b, _ => by simp [Common.isWeightBound_pure]
  | .query q k, d, b, hd => by
    obtain ⟨s, hs, hx, hz⟩ := step fuel fallback hfit q d b hd
    rw [Rpm.Free.interp_query, StateT.run_bind]
    refine (LeanPcs.Calls.cost_bind_of_support (b := b - s) hx fun z hz' ↦
      interp_cost hfit (k z.1) z.2 (b - s) (hz z hz')).mono ?_
    omega

end Driver

/-- The prover's costs fit the driver. -/
theorem costsFit_proverCosts (L height width : Nat) :
    CostsFit (LeanPcs.Calls.proverCosts proverFuel L height width) proverFuel where
  read := le_rfl
  sample := le_rfl
  grind := le_rfl
  commit h := by
    simp only [LeanPcs.Calls.proverCosts]
    have := Nat.le_mul_of_pos_right (2 ^ h) (show 0 < LeanPcs.Calls.blocks (8 * L) + 1 by omega)
    omega
  query _ := rfl

/-- **The Merkle-lazy opening costs at most `proveCalls`** on levels it fits. -/
theorem lazyProve_cost {shape : Shape} (commitment : Commitment) (claim : PcsClaim shape.n)
    (firstLevels : Array (Array Digest256)) (early : Option (LaneRandomness K))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) {height width L : Nat}
    (hf : LeanPcs.Calls.Fits shape levels height width L) :
    Common.QueryCostAtMost (lazyProve lazyOps shape commitment claim firstLevels early usedWords)
      hashCost (LeanPcs.Calls.proveCalls shape levels proverFuel height width L) := by
  unfold lazyProve
  refine LeanPcs.Calls.cost_bind (a := 0) (b := LeanPcs.Calls.proveCalls shape levels proverFuel
    height width L) ?_ (fun earlyCoins ↦ ?_) (by omega)
  · rcases early with _ | randomness
    · exact Common.isWeightBound_pure _ _ _
    · simp only [Option.mapM]
      exact Common.isWeightBound_map _ (LeanPcs.Calls.cost_bind (a := 0) (b := 0)
        (liftL_liftCoins_cost _) (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl)
  · rw [hl]
    split
    · next levels' first rest hl' =>
      obtain rfl := Option.some.inj hl'
      unfold LeanPcs.Calls.proveCalls
      refine LeanPcs.Calls.cost_bind (LeanPcs.Calls.oodPointsWith_cost hashCost_lazyOps _ _)
        (fun _ ↦ ?_) (b := LeanPcs.Calls.blocks (106 + 24 * shape.n) + 1 +
          LeanPcs.Calls.whirCost (LeanPcs.Calls.proverCosts proverFuel L height width)
            (first :: rest) +
          LeanPcs.Calls.whirCost (LeanPcs.Calls.verifierCosts height width) (first :: rest))
        (by omega)
      refine LeanPcs.Calls.cost_bind (LeanPcs.Calls.claimSeedWith_cost hashCost_lazyOps _ _ _)
        (fun _ ↦ ?_) (b := LeanPcs.Calls.whirCost
          (LeanPcs.Calls.proverCosts proverFuel L height width) (first :: rest) +
            LeanPcs.Calls.whirCost (LeanPcs.Calls.verifierCosts height width) (first :: rest))
        (by omega)
      rcases earlyCoins with _ | drawn <;> dsimp only <;>
        refine LeanPcs.Calls.cost_bind (a := 0) (b := LeanPcs.Calls.whirCost
          (LeanPcs.Calls.proverCosts proverFuel L height width) (first :: rest) +
            LeanPcs.Calls.whirCost (LeanPcs.Calls.verifierCosts height width) (first :: rest))
          ?_ (fun _ ↦ ?_) (Nat.zero_add _).le
      all_goals try first
        | exact liftL_liftCoins_cost _
        | exact LeanPcs.Calls.cost_pure _ 0
      all_goals
        refine LeanPcs.Calls.cost_bind (a := 0) (b := LeanPcs.Calls.whirCost
            (LeanPcs.Calls.proverCosts proverFuel L height width) (first :: rest) +
              LeanPcs.Calls.whirCost (LeanPcs.Calls.verifierCosts height width) (first :: rest))
          (Common.isWeightBound_query (spec := LSpec) hashCost (.inr (.inr _)))
          (fun _ ↦ ?_) (Nat.zero_add _).le
        refine LeanPcs.Calls.cost_bind (interp_cost proverFuel _
          (costsFit_proverCosts L height width) _ _ _
          (Or.inr (LeanPcs.Calls.verifyWhir_proverCost hf proverFuel _)))
          (fun r ↦ ?_) (Nat.le_refl _)
        split
        · exact Common.isWeightBound_pure _ _ _
        · refine LeanPcs.Calls.cost_bind (b := 0) (LeanPcs.Calls.pcsRunWithHash_cost
            hashCost_lazyOps height width _ _ _ (LeanPcs.Calls.verifyWhir_verifierCost hf _) ?_)
            (fun r ↦ by split <;> exact Common.isWeightBound_pure _ _ _) (by omega)
          intro r hr
          obtain rfl := List.mem_singleton.1 hr
          exact ⟨hf.height _ (by simp), le_rfl, hf.first⟩
    · exact Common.isWeightBound_pure _ _ _


/-- **The opening at a valid shape** makes at most `2^33` queries of `H`. -/
theorem lazyProve_le {shape : Shape} (h : shape.Valid) (commitment : Commitment)
    (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (early : Option (LaneRandomness K))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) :
    Common.QueryCostAtMost (lazyProve lazyOps shape commitment claim firstLevels early usedWords)
      hashCost (2 ^ 33) := by
  obtain ⟨levels, hl, -⟩ := ladder_facts h
  exact (lazyProve_cost commitment claim firstLevels early usedWords hl
    (LeanPcs.Calls.fits h hl)).mono (LeanPcs.Calls.calls_le h hl).2.1

/-- The commitment's calls bound the lazy tree of level `0` and the out-of-domain points. -/
theorem plant_ood_le {shape : Shape} (h : shape.Valid) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    2 ^ first.logDomain + 2 * shape.n ≤ 2 ^ 33 := by
  have h1 := (LeanPcs.Calls.calls_le h hl).1
  simp only [LeanPcs.Calls.commitCalls, hl] at h1
  have := Nat.le_mul_of_pos_right (2 ^ first.logDomain)
    (show 0 < LeanPcs.Calls.blocks (8 * 2 ^ first.fold) + 1 by omega)
  omega

/-- **The Merkle-lazy game's calls**: the distinguisher's `Q` and the honest side's, at most
`2^34`. -/
theorem lazyGame_hashCost (late : Bool) (pick : Picker)
    (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat) (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (lazyGame late pick distinguisher) hashCost (Q + 2 ^ 34) := by
  unfold lazyGame lazyWorldWith
  refine liftL_bind_cost distinguisher Q (2 ^ 34) _ hD _ fun choice rest hrest ↦ ?_
  split
  · next hvalid =>
    obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
    obtain ⟨first, rest', rfl⟩ : ∃ first rest', levels = first :: rest' := by
      rcases levels with _ | ⟨f, r⟩
      · have := hfacts.three_le_length
        simp at this
      · exact ⟨f, r, rfl⟩
    have hle := plant_ood_le hvalid hl
    cases late <;> dsimp only <;> simp only [Bool.false_eq_true, ↓reduceIte]
    all_goals
      refine LeanPcs.Calls.cost_bind (a := 0) (b := rest + 2 ^ 34) ?_ (fun early ↦ ?_)
        (Nat.zero_add _).le
      · first
          | exact Common.isWeightBound_pure _ _ _
          | exact Common.isWeightBound_map _ (liftL_liftCoins_cost _)
      refine LeanPcs.Calls.cost_bind (a := 2 ^ first.logDomain)
        (b := 2 * choice.shape.n + (rest + 2 ^ 33)) (plantFirst_cost choice.shape hl)
        (fun firstLevels ↦ ?_) (by omega)
      refine LeanPcs.Calls.cost_bind (a := 2 * choice.shape.n) (b := rest + 2 ^ 33)
        (LeanPcs.Calls.oodPointsWith_cost hashCost_lazyOps _ _) (fun oodPoints ↦ ?_) (by omega)
      refine liftL_bind_cost _ rest (2 ^ 33) _ (hrest _) _ fun ⟨point, decide⟩ left hleft ↦ ?_
      dsimp only
      refine LeanPcs.Calls.cost_bind (a := 2 ^ 33) (b := left) (lazyProve_le hvalid _ _ _ _ _)
        (fun ⟨proof, view⟩ ↦ ?_) (by omega)
      dsimp only
      refine LeanPcs.Calls.cost_bind (a := left) (b := 0) (liftL_cost _ _ (hleft proof))
        (fun _ ↦ Common.isWeightBound_pure _ _ _) (by omega)
  · exact Common.isWeightBound_pure _ _ _

end LeanPcs.Zk

end
