module

public import LeanVM.Pcs.Complete.ExpProve
public import LeanVM.Pcs.Calls
public import LeanVM.Pcs.Complete.ExpDuplex
import Common.QueryCost

/-!
# The queries of the honest side

The honest commitment, the honest opening and the verifier over the two calls make few queries, all
short, and follow the duplex discipline.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script Tree buildTreeWithHash leafDigestsWithHash levelsWithHash findNonceM)
open OracleComp OracleSpec
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed levelLanes encodeFirst proveWhir)

/-! ## Few short queries -/

/-- **At most `N` queries, each short.** -/
def Good {α : Type} (X : OracleComp KeccakCalls α) (N : ℕ) : Prop :=
  IsTotalQueryBound X N ∧ AllQueriesSatisfy X Short

namespace Good

variable {α β : Type}

theorem mono {X : OracleComp KeccakCalls α} {N M : ℕ} (h : Good X N) (hNM : N ≤ M) : Good X M :=
  ⟨h.1.mono hNM, h.2⟩

theorem pure' (a : α) (N : ℕ) : Good (pure a : OracleComp KeccakCalls α) N :=
  ⟨trivial, allQ_pure a⟩

theorem bind {X : OracleComp KeccakCalls α} {f : α → OracleComp KeccakCalls β} {a b : ℕ}
    (hX : Good X a) (hf : ∀ x, Good (f x) b) : Good (X >>= f) (a + b) :=
  ⟨isTotalQueryBound_bind hX.1 fun x ↦ (hf x).1, allQueriesSatisfy_bind hX.2 fun x ↦ (hf x).2⟩

end Good

theorem good_of_qc {α : Type} {X : OracleComp KeccakCalls α} {N : ℕ}
    (h : Common.QueryCostAtMost X hashBlocks N) (hN : N ≤ 2 ^ 20) : Good X N := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a => exact Good.pure' a N
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    have h1 : 1 ≤ hashBlocks t := by rcases t <;> simp [hashBlocks]
    refine ⟨?_, ?_⟩
    · rw [isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun u ↦ ((ih u (h.2 u) (by omega)).1).mono (by omega)⟩
    · rw [allQueriesSatisfy_query_bind_iff]
      refine ⟨?_, fun u ↦ (ih u (h.2 u) (by omega)).2⟩
      rcases t with x | s
      · have := h.1
        simp only [hashBlocks] at this
        simp only [Short]
        omega
      · trivial

/-! ## The costs of the oracles -/

theorem hashCost : Calls.HashCost hashBlocks callKeccak256 callKeccakF1600 :=
  ⟨fun data ↦ (Common.isWeightBound_query hashBlocks (.inl data)).mono
      (by simp [hashBlocks, Calls.blocks]),
    fun x ↦ (Common.isWeightBound_query hashBlocks (.inr x)).mono (by simp [hashBlocks])⟩

/-- The out-of-domain points cost `2 n` blocks. -/
theorem qc_ood (shape : Shape) (root : Digest256) :
    Common.QueryCostAtMost (oodPointsWithHash callKeccak256 shape root) hashBlocks (2 * shape.n) := by
  unfold oodPointsWithHash
  have hcoord : ∀ index b : Nat, Common.QueryCostAtMost (do
      let digest ← callKeccak256 ("leanPCS-ood".toUTF8.toList ++
        [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [index.toUInt8, b.toUInt8])
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24))) : OracleComp KeccakCalls E)
        hashBlocks 1 := fun index b ↦
    Calls.cost_bind ((hashCost.hash _).mono (by
      simp only [Calls.blocks, List.length_append, digestBytes_length, List.length_cons,
        List.length_nil]
      decide +kernel)) (fun _ ↦ Calls.cost_pure _ 0) le_rfl
  refine Calls.cost_bind (Calls.mapM_cost _ 1 _ fun b _ ↦ hcoord 0 b) (fun _ ↦ Calls.cost_bind
    (Calls.mapM_cost _ 1 _ fun b _ ↦ hcoord 1 b) (fun _ ↦ Calls.cost_pure _ 0) le_rfl) ?_
  simp only [List.length_range]
  omega

/-- The claim's seed costs the blocks of its bytes and one call. -/
theorem qc_seed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    Common.QueryCostAtMost (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim)
      hashBlocks (Calls.blocks (106 + 24 * shape.n) + 1) :=
  Calls.cost_bind (by
    have := hashCost.hash (claimBytes shape commitment claim)
    rwa [Calls.claimBytes_length] at this) (fun _ ↦ hashCost.perm _) le_rfl

/-! ## The levels of a valid shape -/

/-- **What the queries of the honest side use of a valid shape's levels.** -/
structure Levels (shape : Shape) (first : Level) (rest : List Level) : Prop where
  ladder : ladder shape.n shape.logInvRate = some (first :: rest)
  ok : PcsOK 31 (first :: rest)
  cost : pcsCost 31 (first :: rest) ≤ 2 ^ 18
  folds : ∀ l ∈ first :: rest, l.fold ≤ 6
  domain : first.logDomain ≤ 31
  firstFold : first.fold ≤ 6
  whir : Calls.whirCost (Calls.verifierCosts (Calls.maxLogDomain (first :: rest)) 64)
    (first :: rest) ≤ 2 ^ 14
  lanes : shape.lanes ≤ 64

theorem levels_of_valid {shape : Shape} (hs : shape.Valid) :
    ∃ first rest, Levels shape first rest := by
  obtain ⟨levels, hl, hf⟩ := ladder_facts hs
  obtain ⟨hok, hcost⟩ := pcsCost_le hs hl
  obtain ⟨first, rest, rfl⟩ : ∃ first rest, levels = first :: rest := by
    cases levels with
    | nil => exact absurd hf.three_le_length (by simp)
    | cons a l => exact ⟨a, l, rfl⟩
  refine ⟨first, rest, hl, hok, hcost, fun l hl ↦ (hf.level_bounds l hl).2.1, ?_,
    (hf.level_bounds first (by simp)).2.1, ?_, (Calls.fits hs hl).first⟩
  · have hsum := hf.sum_domain_le
    have hmem : 2 ^ first.logDomain ≤ 2 ^ 31 := by
      refine le_trans ?_ hsum
      simp only [List.map_cons, List.sum_cons]
      omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hmem
  · have h := (Calls.calls_le hs hl).2.2
    unfold Calls.verifierCalls at h
    omega
/-! ## The verifier -/

/-- **The verifier makes at most `2^14` short queries**, at any shape. -/
theorem good_verifyWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Good (verifyWithHash callKeccak256 callKeccakF1600 shape commitment claim proof) (2 ^ 14) := by
  by_cases hs : shape.Valid
  · obtain ⟨first, rest, hL⟩ := levels_of_valid hs
    have hl := hL.ladder
    have hn : shape.n ≤ 32 := hs.2.1
    refine good_of_qc ?_ (by norm_num)
    unfold verifyWithHash
    rw [hl]
    dsimp only
    simp only [runWithHash_eq_zk]
    have hcalls := (Calls.calls_le hs hl).2.2
    unfold Calls.verifierCalls at hcalls
    have hrun : ∀ (oodPoints : List E × List E) (seed : KeccakState),
        Common.QueryCostAtMost (pcsRunWithHash callKeccak256 callKeccakF1600
          (verifyWhir (first :: rest) (inputClaims commitment claim oodPoints))
          ⟨⟨seed, [], none⟩, proof, [(commitment.root, first.logDomain, shape.lanes,
            shape.lanes)], {}⟩) hashBlocks
          (Calls.whirCost (Calls.verifierCosts (Calls.maxLogDomain (first :: rest)) 64)
            (first :: rest)) := fun oodPoints seed ↦
      Calls.verifyWhir_run_cost hashCost hs hl _ _ (by
        intro r hr
        simp only [List.mem_singleton] at hr
        subst hr
        exact ⟨Calls.le_maxLogDomain (by simp), le_rfl, hL.lanes⟩)
    exact Calls.cost_bind (qc_ood shape commitment.root) (fun oodPoints ↦ Calls.cost_bind
      (qc_seed shape commitment claim) (fun seed ↦ Calls.cost_bind (b := 0) (hrun oodPoints seed)
        (fun r ↦ by rcases r with _ | ⟨_, _⟩ <;> exact Calls.cost_pure _ _) le_rfl) le_rfl)
      (by omega)
  · unfold verifyWithHash
    have : ladder shape.n shape.logInvRate = none := by simp [ladder, hs]
    rw [this]
    exact Good.pure' _ _

/-- **The verifier follows the duplex discipline**, from every history. -/
theorem duplexP_verifyWithHash (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) (h : List KeccakState) :
    DuplexP (verifyWithHash callKeccak256 callKeccakF1600 shape commitment claim proof) h
      fun _ _ ↦ True := by
  unfold verifyWithHash
  split
  · refine ((hOnly_ood _ _).duplexP h).bind fun _ h' hh ↦ ?_
    subst hh
    refine (duplexP_seed _ _ _ h').bind fun seed h' hs ↦ ?_
    refine (duplexP_run _ _ h' hs).bind fun r _ _ ↦ ?_
    split <;> trivial
  · trivial

/-! ## The commitment -/

theorem good_buildTree_first {shape : Shape} {first : Level} {rest : List Level}
    (hL : Levels shape first rest) (words : Vector K (2 ^ shape.n)) (rc : LaneRandomness K) :
    Good (buildTreeWithHash callKeccak256 first.logDomain
      (encodeFirst first (levelLanes first words.toArray rc))) (2 ^ 32) := by
  refine ⟨(isTotalQueryBound_buildTreeM _ _).mono ?_, allQ_buildTree _ fun x ↦ ?_⟩
  · exact Nat.pow_le_pow_right (by norm_num) (by have := hL.domain; omega)
  · rw [encodeFirst_length, levelLanes_length]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hL.firstFold
    omega

theorem good_commitWithHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) :
    Good (commitWithHash callKeccak256 shape words rc) (2 ^ 32 + 64) := by
  by_cases hs : shape.Valid
  · obtain ⟨first, rest, hL⟩ := levels_of_valid hs
    unfold commitWithHash
    rw [hL.ladder]
    refine Good.bind (good_buildTree_first hL words rc) fun tree ↦ ?_
    have hn : shape.n ≤ 32 := hs.2.1
    have hood : Good (oodPointsWithHash callKeccak256 shape tree.root) (2 * shape.n) :=
      good_of_qc (qc_ood shape tree.root) (by omega)
    exact (Good.bind hood fun _ ↦ Good.pure' _ 0).mono (by omega)
  · unfold commitWithHash
    have : ladder shape.n shape.logInvRate = none := by simp [ladder, hs]
    rw [this]
    exact Good.pure' _ _

theorem duplexP_commitWithHash (shape : Shape) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) (h : List KeccakState) :
    DuplexP (commitWithHash callKeccak256 shape words rc) h fun _ _ ↦ True := by
  unfold commitWithHash
  split
  · refine ((hOnly_buildTreeM _ _).duplexP h).bind fun tree h' hh ↦ ?_
    subst hh
    refine ((hOnly_ood _ _).duplexP _).bind fun _ h'' hh ↦ ?_
    subst hh
    trivial
  · trivial

/-! ## The opening -/

theorem good_claimSeedWithHash (shape : Shape) (hn : shape.n ≤ 32) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    Good (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim) 8 :=
  (good_of_qc (qc_seed shape commitment claim) (by simp only [Calls.blocks]; omega)).mono
    (by simp only [Calls.blocks]; omega)

theorem good_proveWithHash {shape : Shape} (hs : shape.Valid) (committed : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) :
    Good (proveWithHash callKeccak256 callKeccakF1600 committed point coins fuel)
      (2 ^ 18 * proverFactor 31 fuel + 2 ^ 15) := by
  obtain ⟨first, rest, hL⟩ := levels_of_valid hs
  have hn : shape.n ≤ 32 := hs.2.1
  unfold proveWithHash
  rw [hL.ladder]
  dsimp only
  have hood : Good (oodPointsWithHash callKeccak256 shape committed.commitment.root)
      (2 * shape.n) :=
    good_of_qc (qc_ood shape committed.commitment.root) (by omega)
  refine Good.mono (N := 2 * shape.n + (8 + (2 ^ 18 * proverFactor 31 fuel + 2 ^ 14))) ?_
    (by omega)
  refine Good.bind hood fun oodPoints ↦ ?_
  refine Good.bind (good_claimSeedWithHash shape hn committed.commitment (committed.claimAt point))
    fun seed ↦ ?_
  have hcost : PcsProgram.Costs 31
      (verifyWhir (first :: rest) (inputClaims committed.commitment (committed.claimAt point)
        oodPoints)) (pcsCost 31 (first :: rest)) fun _ ↦ True := costs_whirLevels 0 _ _ hL.ok
  have hfrom : Good (runFromWithHash callKeccak256 callKeccakF1600 fuel
      (verifyWhir (first :: rest) (inputClaims committed.commitment (committed.claimAt point)
        oodPoints))
      (some (proveWhir (first :: rest)
        (levelLanes first committed.words.toArray committed.randomness)
        (inputClaims committed.commitment (committed.claimAt point) oodPoints) coins))
      ⟨seed, [], none⟩ [(committed.tree, shape.lanes)]) (2 ^ 18 * proverFactor 31 fuel) :=
    ⟨(isTotalQueryBound_runFromWithHash fuel 31 _ _ _ _ _ _ hcost).mono
        (Nat.mul_le_mul_right _ hL.cost),
      allQ_runFromWithHash fuel _ _ _ _ (wordsLE_proveWhir _ _ _ _ hL.folds)⟩
  refine Good.bind hfrom fun o ↦ ?_
  rcases o with _ | proof
  · exact Good.pure' _ _
  · have hrun : Good (runWithHash callKeccak256 callKeccakF1600
        (verifyWhir (first :: rest) (inputClaims committed.commitment (committed.claimAt point)
          oodPoints))
        ⟨⟨seed, [], none⟩, proof, [(committed.commitment.root, first.logDomain, shape.lanes,
          shape.lanes)], {}⟩) (2 ^ 14) := by
      rw [runWithHash_eq_zk]
      refine good_of_qc ((Calls.verifyWhir_run_cost hashCost hs hL.ladder _ _ ?_).mono hL.whir)
        (by norm_num)
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      exact ⟨Calls.le_maxLogDomain (by simp), le_rfl, hL.lanes⟩
    dsimp only
    refine Good.mono (N := 2 ^ 14 + 0) ?_ (by omega)
    refine Good.bind hrun fun r ↦ ?_
    rcases r with _ | ⟨betas, _⟩ <;> exact Good.pure' _ _

theorem duplexP_proveWithHash {shape : Shape} (committed : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : ℕ) (h : List KeccakState) :
    DuplexP (proveWithHash callKeccak256 callKeccakF1600 committed point coins fuel) h
      fun _ _ ↦ True := by
  unfold proveWithHash
  split
  · refine ((hOnly_ood _ _).duplexP h).bind fun _ h' hh ↦ ?_
    subst hh
    refine (duplexP_seed _ _ _ h').bind fun seed h' hs ↦ ?_
    refine (duplexP_runFromWithHash _ _ _ _ _ h' hs).grow.bind fun o h'' hr ↦ ?_
    rcases o with _ | proof
    · trivial
    · refine (duplexP_run _ _ h'' (hr.2 hs)).bind fun r _ _ ↦ ?_
      rcases r with _ | ⟨betas, _⟩ <;> trivial
  · trivial

end LeanPcs.Complete

end
