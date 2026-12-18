/-
  LeanVM.Guest.Batch.Complete

  Completeness of the children's claim batching: for any power-of-two bytecode, valid children's
  claims, and valid proof-of-work nonce, an explicit honest prover constructs `BatchingHints`
  that `batch` accepts, yielding a deferred `BytecodeClaim` that holds on `bytecode`.
-/

module

public import LeanVM.Guest.Batch.Run
import LeanVM.Protocol.Whir.Complete.Tables
import Mathlib.Tactic.LinearCombination

/-!
# The batching is complete for an honest prover

`honestBatchHints` builds the prover's `BatchingHints` for `batch` given a proof-of-work nonce:
after absorbing the children and squeezing `λ`, round `j` sends `(g(1), g(∞))` for the quadratic
round polynomial `g(x) = cubeSum n (bytecodePoly bytecode cs lB) (pre ++ [x])`, and the final
hint is `multilinearEval (bytecode.map ofK) rs` at the squeezed challenges `rs`.

`batch_honestBatchHints` proves that whenever `bytecode` has power-of-two length, at most
`maxRecursions` children carry valid claims on `bytecode`, and `nonce` passes the proof-of-work
check, `batch` accepts `honestBatchHints` and returns a deferred `BytecodeClaim` that holds on
`bytecode`.
-/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Node Finset

@[expose] public section

/-! ## Honest sumcheck rounds -/

/-- The leading `x²` coefficient of `x ↦ cubeSum n (fun y ↦ u y * v y) (pre ++ [x])` for
multilinear `u` and `v`. -/
def cubeSumInf (n : ℕ) (u v : List E → E) (pre : List E) : E :=
  ∑ y ∈ range (2 ^ (n - pre.length - 1)),
    (u (pre ++ 0 :: EndToEnd.boolPoint (n - pre.length - 1) y) +
        u (pre ++ 1 :: EndToEnd.boolPoint (n - pre.length - 1) y)) *
      (v (pre ++ 0 :: EndToEnd.boolPoint (n - pre.length - 1) y) +
        v (pre ++ 1 :: EndToEnd.boolPoint (n - pre.length - 1) y))

/-- The honest prover's round message `(g(1), g(∞))` after challenges `pre`. -/
def honestRoundMsg (n : ℕ) (u v : List E → E) (pre : List E) : E × E :=
  (cubeSum n (fun y ↦ u y * v y) (pre ++ [1]), cubeSumInf n u v pre)

/-- One round of `sumcheckRoundPolynomial` on `honestRoundMsg` evaluates the exact cube sum of
`u * v` at any challenge `x`. -/
theorem sumcheckRoundPolynomial_honestRoundMsg {n : ℕ} {u v : List E → E}
    (hu : Multilinear n u) (hv : Multilinear n v) {pre : List E} (h : pre.length < n) (x : E) :
    sumcheckRoundPolynomial (cubeSum n (fun y ↦ u y * v y) pre) (honestRoundMsg n u v pre) x =
      cubeSum n (fun y ↦ u y * v y) (pre ++ [x]) := by
  have hlen : ∀ y : E, n - (pre ++ [y]).length = n - pre.length - 1 := fun _ ↦ by simp; omega
  have h0 : cubeSum n (fun y ↦ u y * v y) pre +
      cubeSum n (fun y ↦ u y * v y) (pre ++ [1]) =
      cubeSum n (fun y ↦ u y * v y) (pre ++ [0]) := by
    rw [cubeSum_split h]
    linear_combination (cubeSum n (fun y ↦ u y * v y) (pre ++ [1])) *
      Whir.Complete.two_eq_zero_E
  unfold sumcheckRoundPolynomial honestRoundMsg
  dsimp only
  rw [h0]
  simp only [cubeSum, cubeSumInf, hlen, List.append_assoc, List.singleton_append]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hbp : pre.length + 1 + (EndToEnd.boolPoint (n - pre.length - 1) y).length = n := by
    rw [Whir.Complete.length_boolPoint]; omega
  rw [hu pre _ hbp x, hv pre _ hbp x]
  set u0 := u (pre ++ 0 :: EndToEnd.boolPoint (n - pre.length - 1) y)
  set u1 := u (pre ++ 1 :: EndToEnd.boolPoint (n - pre.length - 1) y)
  set v0 := v (pre ++ 0 :: EndToEnd.boolPoint (n - pre.length - 1) y)
  set v1 := v (pre ++ 1 :: EndToEnd.boolPoint (n - pre.length - 1) y)
  linear_combination (x * u1 * v1) * Whir.Complete.two_eq_zero_E

/-- The honest prover's `k` remaining sumcheck rounds from prefix challenges `pre` and sponge `sp`,
returning `(sumcheckMessages, squeezedChallenges)`. -/
def honestRounds (n : ℕ) (u v : List E → E) : ℕ → List E → Sponge → List (E × E) × List E
  | 0, _, _ => ([], [])
  | k + 1, pre, sp =>
    let msg := honestRoundMsg n u v pre
    let sp' := (sq (obsAll sp [msg.1, msg.2])).2
    let r := challengeOf sp'.state
    let (restMsgs, restRs) := honestRounds n u v k (pre ++ [r]) sp'
    (msg :: restMsgs, r :: restRs)

private theorem length_honestRounds_fst (n : ℕ) (u v : List E → E) :
    ∀ (k : ℕ) (pre : List E) (sp : Sponge), (honestRounds n u v k pre sp).1.length = k
  | 0, _, _ => rfl
  | k + 1, pre, sp => by
    simp only [honestRounds, List.length_cons]
    exact congrArg (· + 1) (length_honestRounds_fst n u v k _ _)

private theorem length_honestRounds_snd (n : ℕ) (u v : List E → E) :
    ∀ (k : ℕ) (pre : List E) (sp : Sponge), (honestRounds n u v k pre sp).2.length = k
  | 0, _, _ => rfl
  | k + 1, pre, sp => by
    simp only [honestRounds, List.length_cons]
    exact congrArg (· + 1) (length_honestRounds_snd n u v k _ _)

/-- Running `rsRun` on `honestRounds` reproduces the honest prover's challenges and ends at the
exact cube sum of `u * v` at the full challenge vector. -/
theorem rsRun_honestRounds {n : ℕ} {u v : List E → E} (hu : Multilinear n u)
    (hv : Multilinear n v) :
    ∀ (k : ℕ) (pre : List E) (sp : Sponge), pre.length + k = n →
      (rsRun (honestRounds n u v k pre sp).1 (cubeSum n (fun y ↦ u y * v y) pre) sp).1 =
        ((honestRounds n u v k pre sp).2,
          cubeSum n (fun y ↦ u y * v y) (pre ++ (honestRounds n u v k pre sp).2))
  | 0, pre, _, _ => by simp [honestRounds, rsRun]
  | k + 1, pre, sp, hlen => by
    have hlt : pre.length < n := by omega
    simp only [honestRounds, rsRun, rsStep]
    rw [sumcheckRoundPolynomial_honestRoundMsg hu hv hlt]
    have ih := rsRun_honestRounds hu hv k
      (pre ++ [challengeOf (sq (obsAll sp [(honestRoundMsg n u v pre).1,
        (honestRoundMsg n u v pre).2])).2.state])
      (sq (obsAll sp [(honestRoundMsg n u v pre).1,
        (honestRoundMsg n u v pre).2])).2
      (by simp; omega)
    simp only [ih, List.append_assoc, List.singleton_append]

/-! ## Honest batching hints and completeness -/

/-- The honest prover's `BatchingHints` for `batch` on `bytecode` and `cs`, given a proof-of-work
nonce `nonce`. -/
def honestBatchHints (bytecode : List K) (cs : List ChildClaims) (nonce : E) : BatchingHints :=
  let n := Nat.log2 bytecode.length
  let sp0 := (powStep keccakF1600 (batchSponge cs) nonce).2
  let (lB, sp1) := sqL cs.length sp0
  let (msgs, rs) := honestRounds n (multilinearEval (bytecode.map ofK))
    (batchedBytecodeWeight cs lB) n [] sp1
  ⟨nonce, msgs, multilinearEval (bytecode.map ofK) rs⟩

private theorem batchedClaim_eq_bytecodeTrue {bytecode : List K} {cs : List ChildClaims}
    (hhold : ∀ c ∈ cs, c.freshClaim.Holds bytecode ∧ c.carriedClaim.Holds bytecode)
    (lB : List (E × E)) :
    batchedClaim cs lB = bytecodeTrue bytecode cs lB := by
  induction cs generalizing lB with
  | nil => simp [batchedClaim, bytecodeTrue]
  | cons c cs ih =>
    cases lB with
    | nil => simp [batchedClaim, bytecodeTrue]
    | cons l lB =>
      have hc := hhold c List.mem_cons_self
      have ih' := ih (fun c' hc' ↦ hhold c' (List.mem_cons_of_mem _ hc')) lB
      simp only [batchedClaim, bytecodeTrue, List.zipWith_cons_cons, Whir.Complete.sumE_eq,
        List.sum_cons, hc.1.2, hc.2.2] at ih' ⊢
      rw [ih']

private theorem child_points_length_of_holds {bytecode : List K} {cs : List ChildClaims}
    (hhold : ∀ c ∈ cs, c.freshClaim.Holds bytecode ∧ c.carriedClaim.Holds bytecode) :
    ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = Nat.log2 bytecode.length ∧
      c.carriedClaim.bytecodePoint.length = Nat.log2 bytecode.length := by
  intro c hc
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := hhold c hc
  exact ⟨by rw [← h1, Nat.log2_two_pow], by rw [← h2, Nat.log2_two_pow]⟩

/-- **Completeness of `batch` for `honestBatchHints`**: for any power-of-two bytecode, at most
`maxRecursions` children whose fresh and carried bytecode claims hold, and any nonce passing the
proof-of-work check, `batch` accepts `honestBatchHints` and defers a `BytecodeClaim` that holds
on `bytecode`. -/
theorem batch_honestBatchHints {bytecode : List K} {cs : List ChildClaims} {nonce : E}
    (hbc : bytecode.length = 2 ^ Nat.log2 bytecode.length)
    (hlen : cs.length ≤ maxRecursions)
    (hhold : ∀ c ∈ cs, c.freshClaim.Holds bytecode ∧ c.carriedClaim.Holds bytecode)
    (hpow : powOk batchLambdaGrindBits (powStep keccakF1600 (batchSponge cs) nonce).1 = true) :
    ∃ claim : BytecodeClaim,
      batch (Nat.log2 bytecode.length) cs (honestBatchHints bytecode cs nonce) = some claim ∧
      claim.Holds bytecode := by
  set n := Nat.log2 bytecode.length
  set sp0 := (powStep keccakF1600 (batchSponge cs) nonce).2
  set lB := (sqL cs.length sp0).1
  set sp1 := (sqL cs.length sp0).2
  set res := honestRounds n (multilinearEval (bytecode.map ofK))
    (batchedBytecodeWeight cs lB) n [] sp1
  have hp : ∀ c ∈ cs, c.freshClaim.bytecodePoint.length = n ∧
      c.carriedClaim.bytecodePoint.length = n := child_points_length_of_holds hhold
  have hmsgs : res.1.length = n := length_honestRounds_fst _ _ _ n [] sp1
  have hrs : res.2.length = n := length_honestRounds_snd _ _ _ n [] sp1
  have hu : Multilinear n (multilinearEval (bytecode.map ofK)) :=
    multilinear_multilinearEval (by rw [List.length_map, hbc])
  have hv : Multilinear n (batchedBytecodeWeight cs lB) := multilinear_bytecodeWeight hp lB
  have hclaim : batchedClaim cs lB = cubeSum n (bytecodePoly bytecode cs lB) [] := by
    rw [batchedClaim_eq_bytecodeTrue hhold lB, bytecode_cubeSum hbc hp lB]
  have hrun := rsRun_honestRounds hu hv n [] sp1 (by simp)
  rw [List.nil_append, cubeSum_full hrs] at hrun
  refine ⟨⟨res.2, multilinearEval (bytecode.map ofK) res.2⟩, ?_, ?_⟩
  · rw [batch_eq_some_iff]
    refine ⟨⟨hlen, hmsgs, hp⟩, ?_⟩
    rw [batch_eq]
    have hpow' : powB cs (honestBatchHints bytecode cs nonce) =
        powStep keccakF1600 (batchSponge cs) nonce := rfl
    rw [hpow']
    simp only [hpow, ↓reduceIte, honestBatchHints]
    have hrun' : (rsRun res.1 (batchedClaim cs lB) sp1).1 =
        (res.2, multilinearEval (bytecode.map ofK) res.2 * batchedBytecodeWeight cs lB res.2) := by
      rw [hclaim]
      exact hrun
    show (if (rsRun res.1 (batchedClaim cs lB) sp1).1.2 =
          multilinearEval (bytecode.map ofK) res.2 *
            batchedBytecodeWeight cs lB (rsRun res.1 (batchedClaim cs lB) sp1).1.1 then
        some (BytecodeClaim.mk (rsRun res.1 (batchedClaim cs lB) sp1).1.1
          (multilinearEval (bytecode.map ofK) res.2))
      else none) = some (BytecodeClaim.mk res.2 (multilinearEval (bytecode.map ofK) res.2))
    rw [hrun']
    simp
  · exact ⟨by rw [hrs, ← hbc], rfl⟩

/-- **Completeness of `DeferredClaimBatched` for a node with children**: given a power-of-two
bytecode, a non-empty list of at most `maxRecursions` children whose fresh and deferred bytecode
claims hold, and a nonce passing the proof-of-work check, `honestBatchHints` produces a deferred
`BytecodeClaim` that holds on `bytecode` and satisfies `DeferredClaimBatched`. -/
theorem deferredClaimBatched_honestBatchHints {bytecode : List K} {iv : Digest256}
    {claims : NodeClaims} {witness : NodeWitness} {nonce : E}
    (hbc : bytecode.length = 2 ^ Nat.log2 bytecode.length)
    (hne : witness.children ≠ [])
    (hlen : witness.children.length ≤ maxRecursions)
    (hhold : ∀ c ∈ witness.children,
      c.freshClaim.Holds bytecode ∧ c.statement.deferredClaim.Holds bytecode)
    (hpow : powOk batchLambdaGrindBits
      (powStep keccakF1600 (batchSponge (witness.childClaims iv)) nonce).1 = true) :
    ∃ claim : BytecodeClaim,
      DeferredClaimBatched bytecode iv ⟨claims, claim⟩
        { witness with batchingHints := honestBatchHints bytecode (witness.childClaims iv) nonce } ∧
      claim.Holds bytecode := by
  have hlen' : (witness.childClaims iv).length ≤ maxRecursions := by
    simpa [NodeWitness.childClaims] using hlen
  have hhold' : ∀ c ∈ witness.childClaims iv,
      c.freshClaim.Holds bytecode ∧ c.carriedClaim.Holds bytecode := by
    intro c hc
    obtain ⟨child, hmem, rfl⟩ := List.mem_map.mp hc
    exact hhold child hmem
  obtain ⟨claim, hbatch, hclaim⟩ := batch_honestBatchHints hbc hlen' hhold' hpow
  refine ⟨claim, ?_, hclaim⟩
  simp only [DeferredClaimBatched, hne, ↓reduceIte]
  exact hbatch

end
end LeanVM.Guest.Batch
