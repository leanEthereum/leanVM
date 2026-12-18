module

public import LeanVM.Pcs.Complete.ExpHonest
public import LeanVM.Pcs.Complete.Natural
public import LeanVM.Protocol.ExperimentBridge
import Common.QueryCost
public import Common.Probability

/-!
# The commitment's permutation calls

The honest commitment over `π` makes at most `2^35` calls of `π`: its tree of at most `2^31`
leaves of at most four blocks and `2^31` nodes of one block, and its `2n` out-of-domain hashes.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script Tree buildTreeWithHash leafDigestsWithHash levelsWithHash parentsWithHash)
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed levelLanes encodeFirst proveWhir)
open OracleComp OracleSpec

/-! ## Hashing over `π` -/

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

/-! ## The tree -/

theorem allQP_queryH (P : KeccakCalls.Domain → Prop) {x : Bytes} (hx : P (.inl x)) :
    AllQueriesSatisfy (callKeccak256 x) P :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inl x) P).mpr hx

theorem allQP_mapM (P : KeccakCalls.Domain → Prop) {β γ : Type}
    (f : β → OracleComp KeccakCalls γ) :
    ∀ l : List β, (∀ a ∈ l, AllQueriesSatisfy (f a) P) → AllQueriesSatisfy (l.mapM f) P
  | [], _ => by rw [List.mapM_nil]; exact allQueriesSatisfy_pure _ _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (h a (by simp)) fun b ↦
      allQueriesSatisfy_bind (allQP_mapM P f l fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha'))
        fun _ ↦ allQueriesSatisfy_pure _ _

theorem allQP_arrayMapM (P : KeccakCalls.Domain → Prop) {β γ : Type}
    (f : β → OracleComp KeccakCalls γ) (xs : Array β)
    (h : ∀ a ∈ xs.toList, AllQueriesSatisfy (f a) P) : AllQueriesSatisfy (xs.mapM f) P := by
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind (allQP_mapM P f _ h) fun _ ↦ allQueriesSatisfy_pure _ _

theorem allQ1_levels : ∀ (k : ℕ) (level : Array Digest256),
    AllQueriesSatisfy (levelsWithHash callKeccak256 k level) fun t ↦ hashBlocks t ≤ 1
  | 0, _ => allQueriesSatisfy_pure _ _
  | k + 1, level => by
    simp only [levelsWithHash]
    refine allQueriesSatisfy_bind ?_ fun _ ↦ allQueriesSatisfy_bind (allQ1_levels k _) fun _ ↦
      allQueriesSatisfy_pure _ _
    exact allQP_arrayMapM _ _ _ fun _ _ ↦ allQP_queryH _ (by
      simp [hashBlocks, digestBytes_length])

theorem qc_buildTree (height : ℕ) {word : Word} (hw : ∀ p, (word p).length ≤ 64) :
    Common.QueryCostAtMost (buildTreeWithHash callKeccak256 height word) hashBlocks
      (2 ^ height * 5 + (2 ^ height * 1 + 0)) := by
  unfold buildTreeWithHash
  refine Common.QueryCostAtMost.bind (isWeightBound_of_isTotalQueryBound hashBlocks 5
    (isTotalQueryBound_leafDigestsM height word)
    (allQP_arrayMapM _ _ _ fun i _ ↦ allQP_queryH _ (by
      have := hw i
      simp only [hashBlocks, flatMap_kBytes_length]
      omega))) fun _ ↦ ?_
  refine Common.QueryCostAtMost.bind (isWeightBound_of_isTotalQueryBound hashBlocks 1
    (isTotalQueryBound_levelsM height _) (allQ1_levels _ _)) fun _ ↦ ?_
  exact Common.isWeightBound_pure _ _ 0

theorem qc_commitWithHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) :
    Common.QueryCostAtMost (commitWithHash callKeccak256 shape words rc) hashBlocks (2 ^ 35) := by
  by_cases hs : shape.Valid
  · obtain ⟨first, rest, hL⟩ := levels_of_valid hs
    have hn : shape.n ≤ 32 := hs.2.1
    unfold commitWithHash
    rw [hL.ladder]
    dsimp only
    have h1 : 2 ^ first.logDomain ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) hL.domain
    have hb := qc_buildTree first.logDomain (word :=
      encodeFirst first (levelLanes first words.toArray rc)) fun x ↦ by
      rw [encodeFirst_length, levelLanes_length]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hL.firstFold
      omega
    refine (Common.QueryCostAtMost.bind (b := 2 * shape.n) hb fun tree ↦ ?_).mono (by omega)
    exact (Common.QueryCostAtMost.bind (b := 0) (qc_ood shape tree.root)
      (fun _ ↦ Common.isWeightBound_pure _ _ 0)).mono (by omega)
  · unfold commitWithHash
    have : ladder shape.n shape.logInvRate = none := by simp [ladder, hs]
    rw [this]
    exact Common.isWeightBound_pure _ _ _

theorem toOracleComp_commit (shape : Shape) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) :
    Rpm.toOracleComp (Prover.commit Rpm.queryPermutation shape words rc) =
      simulateQ keccakCallsOverQueryPermutation
        (commitWithHash callKeccak256 shape words rc) := by
  rw [commit_eq_withHash]
  rw [commitWithHash_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    commitWithHash_natural (fun x ↦ simulateQ keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f)]
  congr 1
  funext x
  rw [Rpm.toOracleComp_keccak256With]
  simp [callKeccak256, keccakCallsOverQueryPermutation]

/-! ## The adversary's side -/

section Free

variable {Q : Type} {A : Q → Type} {α β : Type}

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

end LeanPcs.Complete

end
