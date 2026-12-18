module

public import LeanVM.Pcs.Zk.Steps.TrimFlag
public import LeanVM.Pcs.Calls

/-!
# The Merkle-lazy game's calls of the permutation

`lazyGame_piCost`: the Merkle-lazy game on the distinguisher's words calls the permutation at most
`Q + 2^82` times, the distinguisher's `Q` and the honest prover's. The Merkle-lazy environment
(`driveLazy`) calls it only at a move that is the next step of the verifier's program, within that
step's cost (`drive_costPost`), so a script's moves cost at most the program's budget
(`interp_piCost`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover LeanPcs.Calls
open OracleComp OracleSpec
open scoped ENNReal

/-- The Merkle hash costs no call of the permutation, and the permutation one. -/
theorem hashCost_piCost : HashCost piCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) piCost
    (.inl (.inr (.inl data)))).mono (Nat.zero_le _)
  perm x := Common.isWeightBound_query (spec := LSpec) piCost (.inl (.inr (.inr (.forward x))))

/-! ## Costs with a condition on the value -/

/-- **A computation within a budget whose values satisfy a condition.** -/
def CostPost {α : Type} (X : OracleComp LSpec α) (a : Nat) (post : α → Prop) : Prop :=
  Common.QueryCostAtMost X piCost a ∧ ∀ z ∈ support X, post z

/-- A value costs nothing. -/
theorem costPost_pure {α : Type} {a : α} {post : α → Prop} (h : post a) :
    CostPost (pure a) 0 post :=
  ⟨cost_pure a 0, fun z hz ↦ by
    simp only [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact h⟩

/-- A computation within a budget, with no condition on its values. -/
theorem costPost_of_cost {α : Type} {X : OracleComp LSpec α} {a : Nat}
    (h : Common.QueryCostAtMost X piCost a) : CostPost X a fun _ ↦ True :=
  ⟨h, fun _ _ ↦ trivial⟩

/-- A bind's cost, the continuation's from the first part's values. -/
theorem CostPost.bind {α β : Type} {X : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    {a b : Nat} {P : α → Prop} {Q : β → Prop} (hX : CostPost X a P)
    (hf : ∀ x, P x → CostPost (f x) b Q) : CostPost (X >>= f) (a + b) Q :=
  ⟨cost_bind_of_support hX.1 fun x hx ↦ (hf x (hX.2 x hx)).1, fun z hz ↦ by
    obtain ⟨x, hx, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    exact (hf x (hX.2 x hx)).2 z hz⟩

/-- A larger budget. -/
theorem CostPost.mono {α : Type} {X : OracleComp LSpec α} {a b : Nat} {P : α → Prop}
    (h : CostPost X a P) (hab : a ≤ b) : CostPost X b P :=
  ⟨h.1.mono hab, h.2⟩

/-! ## Coins and the distinguisher -/

/-- Coins cost no call of the permutation. -/
theorem lift_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c)) piCost 0 := by
  induction c with
  | pure a => exact cost_pure a 0
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun i ↦ ih i⟩

/-- **A phase of the distinguisher, then a continuation**: the phase's budget `B` and what it
leaves for the continuation, with `E` more. -/
theorem lift_bind_cost {α β : Type} (c : Rpm.Comp α) (B E : Nat) (next : α → Nat → Prop)
    (hc : c.QueryCostWithin Rpm.permutationCallCost B next) (f : α → OracleComp LSpec β)
    (hf : ∀ a r, next a r → Common.QueryCostAtMost (f a) piCost (r + E)) :
    Common.QueryCostAtMost (lazyOps.lift c >>= f) piCost (B + E) := by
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
        simp only [piCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- The last phase of the distinguisher. -/
theorem lift_cost {α : Type} (c : Rpm.Comp α) (B : Nat)
    (hc : c.QueryCostAtMost Rpm.permutationCallCost B) :
    Common.QueryCostAtMost (lazyOps.lift c) piCost B := by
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
        simp only [piCost, Rpm.permutationCallCost] at hq ⊢ <;> omega

/-- Planting a tree of `2^height` leaves costs at most `2^height`. -/
theorem plantLevels_piCost (height : Nat) :
    Common.QueryCostAtMost (plantLevels lazyOps height) piCost (2 ^ height) := by
  unfold plantLevels
  refine cost_bind (a := 0) ?_ (fun leaves ↦ cost_bind (levelsWithHash_cost hashCost_piCost _ _)
    (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := arrayMapM_cost (w := piCost)
    (fun _ : Nat ↦ lazyOps.lift (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height))
    fun _ _ ↦ lift_liftCoins_cost _
  rwa [Nat.mul_zero] at h

/-- A loop of calls that cost nothing costs nothing. -/
theorem forM_cost {β : Type} (f : β → OracleComp LSpec PUnit)
    (hf : ∀ b, Common.QueryCostAtMost (f b) piCost 0) :
    ∀ l : List β, Common.QueryCostAtMost (l.forM f) piCost 0
  | [] => cost_pure (spec := LSpec) PUnit.unit 0
  | b :: l => by
    change Common.QueryCostAtMost (f b >>= fun _ ↦ l.forM f) piCost 0
    exact cost_bind (hf b) (fun _ ↦ forM_cost f hf l) le_rfl

/-! ## The Merkle-lazy environment -/

section Driver

variable {A : Type} (fuel L height width : Nat) (fallback : History → Nat × List Nat)

/-- The budget left to a driver's state: that of its program, unless its moves count no more. -/
def Budget (d : LazyDriver A) (b : Nat) : Prop :=
  d.stopped = false → PCost (proverCosts fuel L height width) (fun _ ↦ True) d.program b

/-- A stopped state needs no budget. -/
theorem budget_stop (d : LazyDriver A) (q : Move Unit) (r : q.Answer) (b : Nat) :
    Budget fuel L height width (d.stop.hear q r) b := fun h ↦ by cases h

/-- **A move of the Merkle-lazy environment costs at most the step of the program it meets**, and
leaves the program the rest of its budget. -/
theorem drive_costPost (q : Move Word) (d : LazyDriver A) (b : Nat)
    (hd : Budget fuel L height width d b) :
    ∃ a ≤ b, CostPost ((driveLazy lazyOps fuel fallback q).run d) a
      fun z ↦ Budget fuel L height width z.2 (b - a) := by
  cases q with
  | send x =>
    simp only [driveLazy, StateT.run]
    split
    · next _ _ _ k hs _ hp =>
      have hP := hd hs
      rw [hp] at hP
      exact ⟨1, hP.1, (costPost_of_cost (absorb_cost hashCost_piCost _ _ _)).bind fun sp _ ↦
        costPost_pure fun _ ↦ hP.2 x⟩
    · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
  | sample =>
    simp only [driveLazy, StateT.run]
    split
    · next _ _ _ k hs _ hp =>
      have hP := hd hs
      rw [hp] at hP
      exact ⟨1, hP.1, (costPost_of_cost (squeeze_cost hashCost_piCost _)).bind fun r _ ↦
        costPost_pure fun _ ↦ hP.2 r.1⟩
    · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
  | grind =>
    simp only [driveLazy, StateT.run]
    split
    · next _ _ _ bits k hs _ hp =>
      have hP := hd hs
      rw [hp] at hP
      refine ⟨2 * fuel + 2, hP.1, (costPost_of_cost
        (findNonceM_cost hashCost_piCost bits d.sponge fuel)).bind fun res _ ↦ ?_⟩
      rcases res with _ | n
      · exact (costPost_pure fun h ↦ by cases h).mono (Nat.zero_le _)
      · exact (costPost_of_cost (absorbNonce_cost hashCost_piCost _ _)).bind fun r _ ↦
          costPost_pure fun _ ↦ hP.2
    · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
  | commit word =>
    simp only [driveLazy, StateT.run]
    split
    · next _ _ _ h w row k hs _ hp =>
      have hP := hd hs
      rw [hp] at hP
      obtain ⟨-, -, -, hle, hk⟩ := hP
      have hnote : Common.QueryCostAtMost (lazyOps.note (leafContents h word)) piCost 0 :=
        Common.isWeightBound_query (spec := LSpec) piCost (.inr (.inr _))
      refine ⟨2 ^ h * (blocks (8 * L) + 1) + 2, hle, ((costPost_of_cost hnote).bind fun _ _ ↦
        (costPost_of_cost (plantLevels_piCost h)).bind fun levels _ ↦
        (costPost_of_cost (absorb_cost hashCost_piCost _ _ _)).bind fun sp0 _ ↦
        (costPost_of_cost (absorb_cost hashCost_piCost _ _ _)).bind fun sp1 _ ↦
        costPost_pure fun _ ↦ hk).mono ?_⟩
      have : 2 ^ h ≤ 2 ^ h * (blocks (8 * L) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
  | query =>
    simp only [driveLazy, StateT.run]
    split
    · next _ _ _ i ps _ _ hs _ hp =>
      split
      · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
      · exact ⟨0, Nat.zero_le _, costPost_pure fun _ ↦ by rw [Nat.sub_zero]; exact hd hs⟩
    · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
  | rows opened =>
    simp only [driveLazy, StateT.run]
    split
    · next _ _ _ i ps _ k hs _ hp =>
      have hP := hd hs
      rw [hp] at hP
      split
      · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩
      · refine ⟨0, Nat.zero_le _, (costPost_of_cost (a := 0) ?_).bind fun _ _ ↦
          costPost_pure fun _ ↦ by rw [Nat.sub_zero]; exact hP.2.2 opened⟩
        exact forM_cost _ (fun _ ↦ Common.isWeightBound_query (spec := LSpec) piCost
          (.inr (.inl _))) _
    · exact ⟨0, Nat.zero_le _, costPost_pure (budget_stop fuel L height width _ _ _ _)⟩

/-- **A script's moves in the Merkle-lazy environment cost at most the program's budget.** -/
theorem interp_piCost {α : Type} (c : Rpm.Free (Move Word) Move.Answer α) :
    ∀ (d : LazyDriver A) (b : Nat), Budget fuel L height width d b →
      Common.QueryCostAtMost ((c.interp (driveLazy lazyOps fuel fallback)).run d) piCost b := by
  induction c with
  | pure a =>
    intro d b _
    exact cost_pure (spec := LSpec) (a, d) b
  | query q k ih =>
    intro d b hd
    rw [Rpm.Free.interp_query, StateT.run_bind]
    obtain ⟨a, hab, hcost, hpost⟩ := drive_costPost fuel L height width fallback q d b hd
    exact (cost_bind_of_support hcost fun z hz ↦ ih z.1 z.2 (b - a) (hpost z hz)).mono
      (by omega)

end Driver

/-! ## The game -/

/-- **The Merkle-lazy opening at a valid shape** calls the permutation at most `2^33` times. -/
theorem lazyProve_piCost {shape : Shape} (hvalid : shape.Valid) (commitment : Commitment)
    (claim : PcsClaim shape.n) (firstLevels : Array (Array Digest256))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) :
    Common.QueryCostAtMost
      (lazyProve lazyOps shape commitment claim firstLevels none usedWords) piCost (2 ^ 33) := by
  obtain ⟨levels, hl, hfacts⟩ := ladder_facts hvalid
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
    cases levels with
    | nil => exact absurd hfacts.three_le_length (by simp)
    | cons a l => exact ⟨a, l, rfl⟩
  have hfit := fits hvalid hl
  refine Common.QueryCostAtMost.mono ?_ (calls_le hvalid hl).2.1
  unfold lazyProve proveCalls
  simp only [Option.mapM_none, pure_bind, hl]
  have hnote : ∀ leaves, Common.QueryCostAtMost (lazyOps.note leaves) piCost 0 := fun _ ↦
    Common.isWeightBound_query (spec := LSpec) piCost (.inr (.inr _))
  refine ((oodPointsWith_cost hashCost_piCost _ _).bind fun ood ↦
    (claimSeedWith_cost hashCost_piCost _ _ _).bind fun seed ↦
    (lift_liftCoins_cost _).bind fun coins ↦ (hnote _).bind fun _ ↦
    (interp_piCost (2 ^ 25) 51 (maxLogDomain (first :: rest)) 64 _ _ _ _
      fun _ ↦ verifyWhir_proverCost hfit _ _).bind (b := whirCost
        (verifierCosts (maxLogDomain (first :: rest)) 64) (first :: rest)) fun r ↦ ?_).mono
    (by omega)
  split
  · exact cost_pure _ _
  · refine cost_bind (verifyWhir_run_cost hashCost_piCost hvalid hl _ _ fun root hroot ↦ ?_)
      (fun res ↦ by split <;> exact cost_pure _ 0) le_rfl
    simp only [List.mem_singleton] at hroot
    subst hroot
    exact ⟨le_maxLogDomain List.mem_cons_self, le_rfl, hfit.first⟩

/-- Planting the tree of level `0` costs at most the calls of `commit`. -/
theorem plantFirst_piCost (shape : Shape) :
    Common.QueryCostAtMost (plantFirst lazyOps shape) piCost (commitCalls shape) := by
  unfold plantFirst commitCalls
  rcases ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · exact cost_pure _ _
  · exact cost_pure _ _
  · have : 2 ^ first.logDomain ≤ 2 ^ first.logDomain * (blocks (8 * 2 ^ first.fold) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (plantLevels_piCost _).mono (by dsimp only; omega)

/-- **The Merkle-lazy game's calls of the permutation**: the distinguisher's `Q` and the honest
prover's, at most `2^82`. -/
theorem lazyGame_piCost (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Common.QueryCostAtMost (lazyGame true realPick distinguisher) piCost (Q + 2 ^ 82) := by
  unfold lazyGame lazyWorldWith
  simp only [↓reduceIte, pure_bind]
  refine lift_bind_cost distinguisher Q (2 ^ 82) _ hD _ fun choice rest hrest ↦ ?_
  split
  · next hvalid =>
    obtain ⟨levels, hl, -⟩ := ladder_facts hvalid
    have h1 := (calls_le hvalid hl).1
    have h2 := (calls_le hvalid hl).2.2
    unfold verifierCalls at h2
    refine ((plantFirst_piCost choice.shape).bind fun firstLevels ↦
      (oodPointsWith_cost hashCost_piCost _ _).bind fun ood ↦
      lift_bind_cost _ rest (2 ^ 33) _ (hrest _) _ fun pd left hleft ↦ ?_).mono (by omega)
    exact ((lazyProve_piCost hvalid _ _ _ _).bind fun pv ↦
      (lift_cost _ left (hleft pv.1)).bind fun _ ↦ cost_pure _ 0).mono (by omega)
  · exact cost_pure _ _

end LeanPcs.Zk

end
