module

public import LeanVM.Pcs.Zk.Step.M1Defs
public import LeanVM.Pcs.Zk.Calls

/-!
# The queries of `H` of the logged Merkle-lazy world

`hashed_le_proved`: the logged world makes at most `Q + 2^82` queries of `H`.

* `askCost`: the cost of a call of the game's oracles in queries of `H`: one for a call of the tree
  hash, of `π` and of `π⁻¹`, none for a coin, a programmed point and the record of a planted
  tree. The indifferentiability simulator asks `H` at most once for each call of `π` or `π⁻¹`.
* `hashedCount_le_of_cost`: a computation within a cost appends at most that many queries of `H`
  to the log of the logged run, from every state.
* `lazyCommit_cost`, `lazyProve_cost`: the Merkle-lazy commitment and opening cost at most `2^81`
  each, as the honest prover's (`Calls.lean`), the planted tree and the programmed points costing
  no more.
* `lazyGame_cost`: the game costs at most `Q + 2^82`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceBelow grindTries)
open LeanPcs.Prover
open LeanPcs.Zk.Calls (HashCost Costs PCost blocks cost_bind cost_pure cost_bind_of_support)
open OracleComp OracleSpec

/-! ## The queries of `H` in a log -/

/-- **The cost of a call of the Merkle-lazy game in queries of `H`**: one for a call of the tree
hash, of `π` and of `π⁻¹`, none for a coin, a programmed point and the record of a planted
tree. -/
def askCost : LSpec.Domain → Nat
  | .inl (.inr _) => 1
  | _ => 0

/-- The number of queries of `H` in a log. -/
def hashedCount (log : List LazyEvent) : Nat :=
  (log.filter fun event ↦ match event with | .hashed _ => true | _ => false).length

/-- The queries of `H` of a log are counted by `hashedCount`. -/
theorem hashedOf_length (log : List LazyEvent) : (hashedOf log).length = hashedCount log := by
  induction log with
  | nil => rfl
  | cons e t ih =>
    cases e <;> simp_all [hashedOf, hashedCount]

/-- The cost of a query of the two random oracles in queries of `H`. -/
def hfCost : HFSpec.Domain → Nat
  | .inr (.inl _) => 1
  | _ => 0

/-- Counting queries of `H` is additive. -/
theorem hashedCount_append (a b : List LazyEvent) :
    hashedCount (a ++ b) = hashedCount a + hashedCount b := by
  simp [hashedCount, List.filter_append]

/-- A query of the two random oracles appends `hfCost` queries of `H`. -/
theorem hashedCount_hashedEvent (t : HFSpec.Domain) :
    hashedCount (hashedEvent t) = hfCost t := by
  rcases t with n | m | x <;> simp [hashedEvent, hfCost, hashedCount]

/-- **The logged random oracles append at most the computation's queries of `H`.** -/
theorem hashedCount_oracle {α : Type} (X : OracleComp HFSpec α) (n : Nat)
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

/-- The cost of a query of the adversary on bytes in queries of `H`: a call of `H`, `π` or `π⁻¹`
one, a coin none. -/
def advCost : RSpec.Domain → Nat
  | .inl _ => 0
  | _ => 1

/-- A query of `ZSpec` read on bytes costs its `askCost`. -/
theorem cost_toRSpec_adv (t : ZSpec.Domain) :
    Common.QueryCostAtMost (toRSpec t) advCost (askCost (.inl t)) := by
  rcases t with n | data | q
  · exact Common.isWeightBound_query (spec := RSpec) _ (.inl n)
  · exact Common.isWeightBound_map _
      (Common.isWeightBound_query (spec := RSpec) _ (.inr (.inl (hKey data))))
  · exact Common.isWeightBound_map _ (Common.isWeightBound_query
      (spec := RSpec) _ (.inr (.inr (RpmVcv.mapQ state320Equiv q))))

/-- The simulator's rooted answer makes at most one query of `H`. -/
theorem cost_rootedAnswer2 (β : List (Common.DigestBytes320 × Common.KRest320))
    (x : Common.KState320) :
    Common.QueryCostAtMost (Common.rootedAnswer2 Common.padding320 β x) hfCost 1 := by
  unfold Common.rootedAnswer2
  split
  · exact cost_bind (a := 1) (b := 0)
      (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inl _)))
      (fun d ↦ cost_bind (a := 0) (b := 0)
        (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
        (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl) le_rfl
  · exact (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inr x))).mono
      (Nat.zero_le _)

/-- The simulator makes at most one query of `H` for each call. -/
theorem cost_simulator2 (q : Common.PermutationQuery Common.KState320) (σ : RomSim) :
    Common.QueryCostAtMost ((Common.simulator2 (Msg := Bytes) Common.padding320 q).run σ)
      hfCost 1 := by
  rcases q with x | y
  · simp only [Common.simulator2, StateT.run_mk]
    split
    · exact Common.isWeightBound_pure _ _ _
    · split
      · exact cost_bind (a := 1) (b := 0) (cost_rootedAnswer2 _ _)
          (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
      · exact cost_bind (a := 0) (b := 0)
          (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inr x)))
          (fun _ ↦ Common.isWeightBound_pure _ _ _) (Nat.zero_le _)
  · simp only [Common.simulator2, StateT.run_mk]
    split
    · exact Common.isWeightBound_pure _ _ _
    · exact cost_bind (a := 0) (b := 0)
        (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
        (fun _ ↦ Common.isWeightBound_pure _ _ _) (Nat.zero_le _)

/-- The adversary's oracles make at most one query of `H` for each query. -/
theorem cost_advImpl2 (t : RSpec.Domain) (σ : RomSim) :
    Common.QueryCostAtMost ((Common.advImpl2 (Msg := Bytes) Common.padding320 t).run σ) hfCost
      (advCost t) := by
  rcases t with n | m | q
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact cost_bind (a := 0) (b := 0)
      (Common.isWeightBound_liftM_probComp hfCost (fun _ ↦ rfl) _)
      (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
  · simp only [Common.advImpl2, StateT.run_monadLift, monadLift_self]
    exact cost_bind (a := 1) (b := 0)
      (Common.isWeightBound_query (spec := HFSpec) hfCost (.inr (.inl _)))
      (fun _ ↦ Common.isWeightBound_pure _ _ _) le_rfl
  · exact cost_simulator2 q σ

/-- A query of the Merkle-lazy game appends at most its `askCost` queries of `H`. -/
theorem hashedCount_step (t : LSpec.Domain) (σ : RomSim) (s : RomCache × List LazyEvent) :
    ∀ z ∈ support (((lazyImpl loggedBase t).run σ).run s),
      hashedCount z.2.2 ≤ hashedCount s.2 + askCost t := by
  rcases t with t | ⟨data, digest⟩ | leaves
  · intro z hz
    have hc : Common.QueryCostAtMost ((simulateQ (Common.advImpl2 (Msg := Bytes)
        Common.padding320) (toRSpec t)).run σ) hfCost (askCost (.inl t)) :=
      Common.isWeightBound_run_simulateQ _ _ _ cost_advImpl2 (cost_toRSpec_adv t) σ
    exact hashedCount_oracle _ _ hc s z hz
  · intro z hz
    simp only [lazyImpl, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [askCost, hashedCount]
  · intro z hz
    simp only [lazyImpl, loggedBase, StateT.run_lift] at hz
    simp only [modify, modifyGet, MonadStateOf.modifyGet, StateT.run_bind] at hz
    simp only [StateT.modifyGet, StateT.run, pure_bind] at hz
    change z ∈ support (pure _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp [askCost, hashedCount]

/-- **A computation within a cost appends at most that many queries of `H` to the log** of the
logged run, from every state. -/
theorem hashedCount_le_of_cost {α : Type} (X : OracleComp LSpec α) (n : Nat)
    (hX : Common.QueryCostAtMost X askCost n) (σ : RomSim) (s : RomCache × List LazyEvent) :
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
    have := ih p.1.1 (n - askCost t) (hX.2 p.1.1) p.1.2 p.2 z hz
    omega

/-! ## The costs of the game's oracles -/

/-- **The costs of the Merkle-lazy game's oracles**: a call of the tree hash costs one query of
`H`, at most the blocks of its message, and a call of `π` one. -/
theorem hashCost_lazyOps : HashCost askCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) askCost (.inl (.inr (.inl data)))).mono
    (by simp [askCost, blocks])
  perm x := Common.isWeightBound_query (spec := LSpec) askCost (.inl (.inr (.inr (.forward x))))

/-- **A phase of the distinguisher, then a continuation**: the phase's budget `B` and what it
leaves for the continuation, with `E` more. -/
theorem liftL_bind_cost {α β : Type} (c : Rpm.Comp α) (B E : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp LSpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) askCost (r + E)) :
    Common.QueryCostAtMost (lazyOps.lift c >>= f) askCost (B + E) := by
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
        simp only [askCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- The last phase of the distinguisher. -/
theorem liftL_cost {α : Type} (c : Rpm.Comp α) (B : Nat)
    (hc : c.QueryCostAtMost Rpm.permutationCallCost B) :
    Common.QueryCostAtMost (lazyOps.lift c) askCost B := by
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
        simp only [askCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- **Coins cost nothing.** -/
theorem liftL_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c)) askCost 0 := by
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

/-- **Coins, then a continuation**: the coins cost nothing, and the continuation runs on a
possible draw. -/
theorem liftL_liftCoins_bind_cost {α β : Type} (c : Rpm.Coins α) (f : α → OracleComp LSpec β)
    (E : Nat) (hf : ∀ a ∈ support c.toProbComp, Common.QueryCostAtMost (f a) askCost E) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c) >>= f) askCost E := by
  induction c with
  | pure a => simpa [lazyOps, Rpm.liftCoins] using hf a (by simp)
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) >>= f =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦
          lazyOps.lift (Rpm.liftCoins (k i)) >>= f := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL, bind_assoc]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    refine ⟨Nat.zero_le _, fun i ↦ ?_⟩
    refine ih i fun a ha ↦ hf a ?_
    simp only [Rpm.Coins.toProbComp_query, mem_support_bind_iff]
    exact ⟨i, by simp, ha⟩

/-- **A Merkle tree of `2^height` leaves** costs at most `2 · 2^height` queries of `H`, whatever
the leaves' lengths: a call of the tree hash is one query. -/
theorem buildTreeH_cost (height : Nat) (word : Word) :
    Common.QueryCostAtMost (Prover.buildTreeH lazyOps.hash height word) askCost
      (2 ^ height * 2) := by
  refine cost_bind (a := 2 ^ height * 1) (b := 2 ^ height) ?_ (fun _ ↦ cost_bind
    (Calls.levelsH_cost hashCost_lazyOps _ _) (fun _ ↦ cost_pure _ 0) le_rfl)
    (by rw [Nat.mul_one, Nat.mul_two])
  have h := Calls.arrayMapM_cost (w := askCost) (fun i ↦ hashLeafH lazyOps.hash (word i)) 1
    (Array.range (2 ^ height)) fun i _ ↦
      Common.isWeightBound_query (spec := LSpec) askCost (.inl (.inr (.inl _)))
  rw [Array.size_range] at h
  exact h

/-- A planted tree of `2^height` leaves costs at most `2^height` queries of `H`. -/
theorem plantLevels_cost (height : Nat) :
    Common.QueryCostAtMost (plantLevels lazyOps height) askCost (2 ^ height) := by
  unfold plantLevels
  refine cost_bind (a := 2 ^ height * 0) (b := 2 ^ height) ?_
    (fun leaves ↦ cost_bind (Calls.levelsH_cost hashCost_lazyOps _ _)
      (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := askCost) (fun _ ↦ lazyOps.lift
    (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height)) fun _ _ ↦ liftL_liftCoins_cost _
  rw [Array.size_range] at h
  exact h

/-! ## The commitment -/

/-- **The Merkle-lazy commitment** on `k` masks costs at most `k (2^54 + 64)` queries of `H`. -/
theorem lazyCommit_cost {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : ZkValid n logInvRate) :
    ∀ masks : List (Vector K (2 ^ (n + 2))),
      Common.QueryCostAtMost (lazyCommit lazyOps pick logInvRate masks) askCost
        (masks.length * (2 ^ 54 + 64))
  | [] => by
    unfold lazyCommit
    exact cost_pure _ _
  | masks :: rest => by
    unfold lazyCommit
    rw [List.length_cons, Nat.succ_mul]
    split
    · exact cost_pure _ _
    · obtain ⟨first, rest', hl, hcr⟩ := Calls.ladder_crude hv.1
      have hl' : ladder (n + 2) logInvRate = some (first :: rest') := hl
      have hh : levelHeight (n + 2) first.whir ≤ 54 := Calls.levelHeight_le hv.1 hcr
      have hn : n + 2 ≤ 32 := by
        have := hv.1.2.1
        unfold LeanPcs.maxVariables at this
        exact this
      have hp : 2 ^ levelHeight (n + 2) first.whir ≤ 2 ^ 54 :=
        Nat.pow_le_pow_right (by norm_num) hh
      simp only [hl']
      refine cost_bind (a := 0) (b := 2 ^ 54 + 32 + 32 + rest.length * (2 ^ 54 + 64))
        (Common.isWeightBound_query (spec := LSpec) askCost (.inr (.inr _)))
        (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := 2 ^ 54) (b := 32 + 32 + rest.length * (2 ^ 54 + 64))
        ((plantLevels_cost _).mono hp) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := 32) (b := 32 + rest.length * (2 ^ 54 + 64))
        ((Calls.oodPointWith_cost hashCost_lazyOps _ _).mono hn) (fun _ ↦ ?_) (by omega)
      refine cost_bind (a := 32) (b := rest.length * (2 ^ 54 + 64))
        ((Calls.oodPointWith_cost hashCost_lazyOps _ _).mono hn) (fun _ ↦ ?_) (by omega)
      split
      · exact cost_pure _ _
      · exact (lazyCommit_cost pick logInvRate hv rest).mono (by omega)

/-! ## The opening -/

/-- **The costs the driver's budget is spent at**: a read, a sample, a grind of `grindTries`
nonces, and a commitment of `2^h` leaves, each hash a query; an opening nothing. -/
def lazyCosts : Costs where
  read := 1
  sample := 1
  grind := 2 * grindTries + 2
  commit h := 2 ^ h * 2 + 2
  query _ := 0
  height := 54
  width := 192

section Driver

variable {A : Type}

/-- **The driver is within its budget**: it is stopped, or its program is within `b`. -/
def DriverOk (b : Nat) (d : LazyDriver A) : Prop :=
  d.stopped = true ∨ PCost lazyCosts (fun _ ↦ True) d.program b

/-- More budget, still within. -/
theorem DriverOk.mono {b b' : Nat} {d : LazyDriver A} (h : DriverOk b d) (hb : b ≤ b') :
    DriverOk b' d :=
  h.imp_right fun h ↦ h.mono (fun _ h ↦ h) hb

/-- **A move costs at most `s` of `b` and leaves a driver within `b - s`.** -/
def StepOk {α : Type} (b s : Nat) (x : OracleComp LSpec (α × LazyDriver A)) : Prop :=
  s ≤ b ∧ Common.QueryCostAtMost x askCost s ∧ ∀ z ∈ support x, DriverOk (b - s) z.2

/-- A move that costs nothing. -/
theorem StepOk.pure {α : Type} {b : Nat} (a : α) {d : LazyDriver A} (h : DriverOk b d) :
    StepOk b 0 (Pure.pure (a, d) : OracleComp LSpec (α × LazyDriver A)) :=
  ⟨Nat.zero_le _, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simpa using h⟩

/-- A move that stops the driver. -/
theorem StepOk.stop {α : Type} {b : Nat} (a : α) (d : LazyDriver A) (q : Move Word)
    (r : q.Answer) :
    StepOk b 0 (Pure.pure (a, d.stop.hear q r) : OracleComp LSpec (α × LazyDriver A)) :=
  StepOk.pure a (Or.inl rfl)

/-- A step, then a step. -/
theorem StepOk.bind {α β : Type} {b s₁ s₂ : Nat} {x : OracleComp LSpec α}
    {f : α → OracleComp LSpec (β × LazyDriver A)} (hx : Common.QueryCostAtMost x askCost s₁)
    (hs : s₁ + s₂ ≤ b) (hf : ∀ v, StepOk (b - s₁) s₂ (f v)) :
    StepOk b (s₁ + s₂) (x >>= f) := by
  refine ⟨hs, cost_bind_of_support hx fun v _ ↦ (hf v).2.1, fun z hz ↦ ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨v, -, hz⟩ := hz
  have := (hf v).2.2 z hz
  rwa [Nat.sub_sub] at this

/-- A step of a stopped driver, or one that spends within its budget. -/
theorem StepOk.pure_stopped {α : Type} {b s : Nat} (hs : s ≤ b) (a : α) {d : LazyDriver A}
    (h : d.stopped = true) :
    StepOk b s (Pure.pure (a, d) : OracleComp LSpec (α × LazyDriver A)) :=
  ⟨hs, trivial, fun z hz ↦ by
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact Or.inl h⟩

/-- A computation of cost nothing, from a list. -/
theorem forM_cost_zero {α : Type} (f : α → OracleComp LSpec PUnit)
    (hf : ∀ a, Common.QueryCostAtMost (f a) askCost 0) :
    ∀ l : List α, Common.QueryCostAtMost (l.forM f) askCost 0
  | [] => by simp [Common.isWeightBound_pure]
  | a :: l => by
    exact cost_bind (hf a) (fun _ ↦ forM_cost_zero f hf l) le_rfl

variable (fallback : History → Nat × List Nat)

/-- A send is a read of the program: one call. -/
theorem step_send (x : E) (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback (.send x)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      exact ⟨1 + 0, StepOk.bind (Calls.absorb_cost hashCost_lazyOps _ _ _) (by
        simp only [lazyCosts] at h1; omega)
        fun sponge ↦ StepOk.pure _ (Or.inr ((h2 x).mono (fun _ h ↦ h) (by
          simp only [lazyCosts] at h1 ⊢; omega)))⟩
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A sample is one squeeze. -/
theorem step_sample (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback .sample).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      exact ⟨1 + 0, StepOk.bind (Calls.squeeze_cost hashCost_lazyOps _) (by
        simp only [lazyCosts] at h1; omega)
        fun ⟨challenge, sponge⟩ ↦
          StepOk.pure _ (Or.inr ((h2 challenge).mono (fun _ h ↦ h) (by
            simp only [lazyCosts] at h1 ⊢; omega)))⟩
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A grind is a search of `grindTries` nonces and the nonce's absorption. -/
theorem step_grind (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback .grind).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next bits k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨h1, h2⟩ := hd
      simp only [lazyCosts] at h1 h2
      refine ⟨2 * grindTries + 2, StepOk.bind (s₂ := 2)
        (Calls.findNonceBelow_cost hashCost_lazyOps _ _ _) (by omega) fun v ↦ ?_⟩
      rcases v with _ | n
      · exact StepOk.pure_stopped (by omega) _ rfl
      · exact StepOk.bind (s₂ := 0) (Calls.absorbNonce_cost hashCost_lazyOps _ _)
          (by omega) fun ⟨_, sponge⟩ ↦
            StepOk.pure _ (Or.inr (h2.mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A commitment builds the tree and absorbs its root. -/
theorem step_commit (word : Word) (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback (.commit word)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next height width row k heqs heqa heqp =>
    rcases hd with hd | hd
    · rw [heqs] at hd; exact absurd hd (by simp)
    · rw [heqp] at hd
      obtain ⟨-, -, -, h1, h2⟩ := hd
      simp only [lazyCosts] at h1 h2
      refine ⟨2 ^ height * 2 + (1 + (1 + 0)), StepOk.bind (buildTreeH_cost height word)
        (by omega) fun tree ↦ ?_⟩
      refine StepOk.bind (Calls.absorb_cost hashCost_lazyOps _ _ _) (by omega) fun _ ↦ ?_
      refine StepOk.bind (Calls.absorb_cost hashCost_lazyOps _ _ _) (by omega) fun _ ↦ ?_
      exact StepOk.pure _ (Or.inr (h2.mono (fun _ h ↦ h) (by omega)))
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- A query asks for an opening and costs nothing. -/
theorem step_query (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback .query).run d) := by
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
theorem step_rows (opened : List (List K)) (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback (.rows opened)).run d) := by
  simp only [driveLazy, StateT.run]
  split
  · next i ps complete k heqs heqa heqp =>
    split
    · exact ⟨0, StepOk.stop _ _ _ _⟩
    · rcases hd with hd | hd
      · rw [heqs] at hd; exact absurd hd (by simp)
      · rw [heqp] at hd
        obtain ⟨-, h2⟩ := hd
        simp only [lazyCosts] at h2
        have hk : PCost lazyCosts (fun _ ↦ True) (k opened) b :=
          (h2 opened).mono (fun _ h ↦ h) (Nat.sub_le _ _)
        split
        · refine ⟨0 + 0, StepOk.bind (s₁ := 0) (s₂ := 0) (forM_cost_zero _ (fun ⟨x, leaf⟩ ↦
            Common.isWeightBound_query (spec := LSpec) askCost (.inr (.inl _))) _) (by omega)
            fun _ ↦ StepOk.pure _ (Or.inr hk)⟩
        · exact ⟨0, StepOk.pure _ (Or.inr hk)⟩
  · exact ⟨0, StepOk.stop _ _ _ _⟩

/-- **A step of the driver within the budget** of its program. -/
theorem step (q : Move Word) (d : LazyDriver A) (b : Nat) (hd : DriverOk b d) :
    ∃ s, StepOk b s ((driveLazy lazyOps grindTries fallback q).run d) := by
  cases q with
  | send x => exact step_send fallback x d b hd
  | sample => exact step_sample fallback d b hd
  | grind => exact step_grind fallback d b hd
  | commit word => exact step_commit fallback word d b hd
  | query => exact step_query fallback d b hd
  | rows opened => exact step_rows fallback opened d b hd

/-- **The script's moves, run by the driver, cost at most the budget of the program.** -/
theorem interp_cost {β : Type} :
    ∀ (X : Rpm.Free (Move Word) Move.Answer β) (d : LazyDriver A) (b : Nat), DriverOk b d →
      Common.QueryCostAtMost ((X.interp (driveLazy lazyOps grindTries fallback)).run d) askCost b
  | .pure a, d, b, _ => by simp [Common.isWeightBound_pure]
  | .query q k, d, b, hd => by
    obtain ⟨s, hs, hx, hz⟩ := step fallback q d b hd
    rw [Rpm.Free.interp_query, StateT.run_bind]
    refine (cost_bind_of_support (b := b - s) hx fun z hz' ↦
      interp_cost (k z.1) z.2 (b - s) (hz z hz')).mono ?_
    omega

end Driver

/-- The budgets of the opening are at most `2^81`. -/
theorem lazyProve_budget :
    32 + 8 + (1 + 7 * Calls.levelCost lazyCosts) +
      (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))) ≤ 2 ^ 81 := by
  simp only [Calls.levelCost, lazyCosts, Calls.verifierCosts, blocks, grindTries]
  norm_num

/-- **The Merkle-lazy opening** costs at most `2^81` queries of `H`: the out-of-domain point and
the seed, the prover's moves run by the driver, and the verifier's run. -/
theorem lazyProve_cost {n : Nat} (pick : Pick n) (logInvRate : Nat) (hv : ZkValid n logInvRate)
    (committed : LazyCommitted n) (p : Vector E n) (value : E) :
    Common.QueryCostAtMost (lazyProve lazyOps pick logInvRate committed p value) askCost
      (2 ^ 81) := by
  refine Common.QueryCostAtMost.mono (Q := 32 + 8 + (1 + 7 * Calls.levelCost lazyCosts) +
      (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192)))) ?_ lazyProve_budget
  unfold lazyProve
  split
  · exact cost_pure _ _
  · obtain ⟨first, rest, hl, hcr⟩ := Calls.ladder_crude hv.1
    have hl' : ladder (n + 2) logInvRate = some (first :: rest) := hl
    have hn : n + 2 ≤ 32 := by
      have := hv.1.2.1
      unfold LeanPcs.maxVariables at this
      exact this
    have hcb := hcr.2
    simp only [hl']
    refine cost_bind (a := 32) (b := 8 + (1 + 7 * Calls.levelCost lazyCosts) +
        (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))))
      ((Calls.oodPointWith_cost hashCost_lazyOps _ _).mono hn) (fun _ ↦ ?_) (by omega)
    refine cost_bind (a := 8) (b := (1 + 7 * Calls.levelCost lazyCosts) +
        (32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192))))
      ((Calls.claimSeedWith_cost hashCost_lazyOps _ _ _).mono ?_) (fun _ ↦ ?_) (by omega)
    · show blocks (90 + 24 * (n + 2)) + 1 ≤ 8
      have : blocks (90 + 24 * (n + 2)) ≤ blocks (90 + 24 * 32) := Calls.blocks_mono (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hn) 90)
      have h7 : blocks (90 + 24 * 32) = 7 := by decide
      omega
    refine cost_bind (a := 1 + 7 * Calls.levelCost lazyCosts)
      (b := 32 + 8 + (1 + 7 * Calls.levelCost (Calls.verifierCosts 54 192)))
      (interp_cost _ _ _ _ (Or.inr ?_)) (fun r ↦ ?_) le_rfl
    · refine (Calls.pCost_stopInK _ 1 Whir.initialFold _ (Calls.verifyWhir_cost (c := lazyCosts) ?_
        (fun _ _ _ ↦ le_rfl) le_rfl (first :: rest) _ _ _ _ _ hn
        (fun l hm ↦ ⟨(hcb l hm).1, (hcb l hm).2.1⟩) (fun l hm ↦ ?_))).mono (fun _ h ↦ h) ?_
      · intro a b hab
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) hab)) 2
      · have := (hcb l (List.mem_of_mem_tail hm)).2.2
        show _ ≤ 54
        omega
      · have := hcr.1
        have := Nat.mul_le_mul_right (Calls.levelCost lazyCosts) this
        show 1 + _ ≤ _
        omega
    · rcases hp : r.2.proof with _ | proof
      · exact cost_pure _ _
      · refine cost_bind (a := 32 + 8 + (1 + 7 * Calls.levelCost
          (Calls.verifierCosts 54 192))) (b := 0)
          (Calls.verifyFoldsH_cost hashCost_lazyOps hv.1 _ _ _) (fun w ↦ ?_) (by omega)
        rcases w with _ | folds
        · exact cost_pure _ _
        · exact cost_pure _ _

/-! ## The game -/

/-- **The Merkle-lazy game's queries of `H`**: the distinguisher's `Q` and the honest side's,
at most `2^82`. -/
theorem lazyGame_cost (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat) (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (lazyGame false pick distinguisher) askCost (Q + 2 ^ 82) := by
  unfold lazyGame lazyWorldWith
  refine liftL_bind_cost distinguisher Q (2 ^ 82) _ hD _ fun choice rest hrest ↦ ?_
  split
  · next hvalid =>
    refine liftL_liftCoins_bind_cost _ _ _ fun masks hmasks ↦ ?_
    have hlen : masks.length ≤ zkAttempts :=
      (length_of_mem_support_draws _ _ masks hmasks).le
    have hbud : masks.length * (2 ^ 54 + 64) ≤ 2 ^ 81 := by
      have := Nat.mul_le_mul_right (2 ^ 54 + 64) hlen
      unfold zkAttempts at this
      omega
    refine (cost_bind_of_support (b := rest + 2 ^ 81)
      (lazyCommit_cost _ _ hvalid masks) fun c hc ↦ ?_).mono (by
        have h82 : (2 : Nat) ^ 82 = 2 ^ 81 + 2 ^ 81 := by norm_num
        rw [h82]
        generalize (2 : Nat) ^ 81 = B at hbud ⊢
        generalize masks.length * (2 ^ 54 + 64) = A at hbud ⊢
        omega)
    rcases c with _ | committed
    · exact cost_pure _ _
    · refine liftL_bind_cost _ rest (2 ^ 81) _ (hrest committed.commitment) _
        fun ⟨p, decide⟩ left hleft ↦ ?_
      refine (cost_bind (a := 2 ^ 81) (b := left) (lazyProve_cost _ _ hvalid _ _ _)
        (fun ⟨proof, _⟩ ↦ liftL_cost _ _ (hleft proof)) le_rfl).mono (by omega)
  · exact cost_pure _ _

/-- **The logged world makes at most `Q + 2^82` queries of `H`**, for a distinguisher of at most
`Q` calls of `π` and `π⁻¹`: the indifferentiability simulator asks `H` at most once for each call
of the game, and the honest side makes at most `2^82`. -/
theorem hashed_le_proved : HashedLe fun Q ↦ Q + 2 ^ 82 := by
  intro distinguisher Q hD z hz
  simp only [lazyWorldLogged, StateT.run', StateT.run_map, support_map, Set.mem_image,
    Functor.map_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h := hashedCount_le_of_cost _ _ (lazyGame_cost realPick distinguisher Q hD) _ (∅, []) w hw
  show (hashedOf w.2.2).length ≤ Q + 2 ^ 82
  rw [hashedOf_length]
  simpa [hashedCount] using h

end LeanPcs.Zk

end
