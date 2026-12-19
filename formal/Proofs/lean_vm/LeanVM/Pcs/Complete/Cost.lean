module

public import LeanVM.Pcs.Complete.Run
public import LeanVM.Pcs.Complete.Levels
public import LeanVM.Pcs.Complete.CostProgram
public import LeanVM.Pcs.Complete.CostCalls
public import LeanVM.Pcs.Complete.CostRun
public import LeanVM.Pcs.Complete.CostVerify
public import LeanVM.Protocol.Rpm.Cost
public import LeanVM.Protocol.Rpm.Duplex
public import LeanVM.Protocol.Compile.Cost
public import LeanVM.Protocol.Compile.Rom.Prover

/-!
# The calls of leanPCS's honest prover

Worst-case counts of the permutation calls, over the two calls of leanVM's random-oracle model
(`KeccakCalls`), the permutation call `callKeccakF1600` standing for `π`:

* `costLE_verifyWhir`: the cost of the verifier's program on a valid shape, in leanVM's calculus
  (`VerifierProgram.Costs`);
* `grindRun`, the prover's run with the roots given: few calls, all short, in the duplex
  discipline;
* the commitment, the opening with its hints, the verifier and the commitment of the
  zero-knowledge layout over the permutation call: at most so many calls of the permutation
  (`hashBlocks` counts one for each).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (Script)
open OracleComp OracleSpec

/-! ## The verifier's program -/

/-- **The cost of `verifyWhir` on a valid shape**: at most `2^20` quarters of a query, its
commitments of height at most `36`. -/
theorem costLE_verifyWhir {shape : Shape} (hs : shape.Valid) {levels : List Level}
    (hl : ladder shape.n shape.logInvRate = some levels) (point : List E) (value : E)
    (ood : List E) (oodValue : E) :
    (verifyWhir levels shape.n point value ood oodValue).CostLE 36 (2 ^ 20) := by
  have hc := pcsCheck_of_valid hs
  unfold pcsCheck at hc
  rw [hl] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hH, hD⟩, hcost⟩ := hc
  unfold LeanPcs.verifyWhir
  refine VerifierProgram.Costs.seq (a := 4) VerifierProgram.Costs.sampleE (fun _ _ ↦ ?_)
    (by omega)
  exact (costs_whirLevels shape.n _ _ levels 0 _ shape.n (by simp) hH hD).mono (by omega)
    fun _ h ↦ h

/-! ## The run with the roots given -/

/-- The calls of `grindRun` on a program of cost `n`. -/
theorem isTotalQueryBound_grindRunAux (fuel height : ℕ) {α β : Type} :
    ∀ (P : VerifierProgram α) (S : Option (Script β)) (sp : Sponge) (cs : List (ℕ × Word))
      (roots : List Digest320) (n : ℕ) (Q : α → Prop), P.Costs height n Q →
      IsTotalQueryBound (grindRun callKeccakF1600 fuel P S sp cs roots) (n * (2 * fuel + 2))
  | .ret _, _, _, _, _, _, _, _ => trivial
  | .fail, _, _, _, _, _, _, _ => trivial
  | .read k, S, sp, cs, roots, n, Q, hp => by
    simp only [grindRun]
    refine (isTotalQueryBound_absorb_le (n := (n - 1) * (2 * fuel + 2)) _ _ _ fun sp' ↦
      isTotalQueryBound_grindRunAux fuel height _ _ sp' cs roots (n - 1) Q (hp.2 _)).mono ?_
    have h1 := hp.1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .sample k, S, sp, cs, roots, n, Q, hp => by
    simp only [grindRun]
    refine (isTotalQueryBound_squeeze_le (n := (n - 4) * (2 * fuel + 2)) _ fun r ↦
      isTotalQueryBound_grindRunAux fuel height _ _ r.2 cs roots (n - 4) Q (hp.2 _)).mono ?_
    have h1 := hp.1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .grind bits k, S, sp, cs, roots, n, Q, hp => by
    simp only [grindRun]
    refine (isTotalQueryBound_bind (isTotalQueryBound_findNonceBelow bits sp fuel)
      (n₂ := (n - 5) * (2 * fuel + 2) + 2) fun o ↦ ?_).mono ?_
    · split
      · trivial
      · exact isTotalQueryBound_absorbNonce_le (c := (n - 5) * (2 * fuel + 2)) _ _ fun r ↦
          isTotalQueryBound_grindRunAux fuel height k _ r.2 cs roots (n - 5) Q hp.2
    · have h1 := hp.1
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 5 := ⟨n - 5, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul]
      omega
  | .commit ht w row k, S, sp, cs, roots, n, Q, hp => by
    simp only [grindRun]
    refine (isTotalQueryBound_absorb_le (n := (n - 2) * (2 * fuel + 2) + 1) _ _ _ fun sp0 ↦
      isTotalQueryBound_absorb_le _ _ _ fun sp1 ↦
        isTotalQueryBound_grindRunAux fuel height k _ sp1 _ _ (n - 2) Q hp.2.2.2).mono ?_
    have h1 := hp.2.2.1
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .query i ps k, S, sp, cs, roots, n, Q, hp => by
    simp only [grindRun]
    split
    · trivial
    · exact (isTotalQueryBound_grindRunAux fuel height _ _ sp cs roots
        (n - VerifierProgram.openCost height ps.length) Q (hp.2 _)).mono
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- **`grindRun` makes at most `n (2 fuel + 2)` calls** on a program of cost `n`. -/
theorem isTotalQueryBound_grindRun (fuel : ℕ) {α β : Type} {height n : ℕ} {P : VerifierProgram α}
    (hP : P.CostLE height n) (S : Option (Script β)) (sp : Sponge) (cs : List (ℕ × Word))
    (roots : List Digest320) :
    IsTotalQueryBound (grindRun callKeccakF1600 fuel P S sp cs roots) (n * (2 * fuel + 2)) :=
  isTotalQueryBound_grindRunAux fuel height P S sp cs roots n _ hP

/-- **Every call of `grindRun` is short**: it calls the permutation alone. -/
theorem allQ_grindRun (fuel : ℕ) {α β : Type} (P : VerifierProgram α) (S : Option (Script β))
    (sp : Sponge) (cs : List (ℕ × Word)) (roots : List Digest320) :
    AllQueriesSatisfy (grindRun callKeccakF1600 fuel P S sp cs roots) Short := by
  induction P generalizing S sp cs roots with
  | ret a => exact allQ_pure _
  | fail => exact allQ_pure _
  | read k ih =>
    simp only [grindRun]
    exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp' ↦ ih _ _ _ _ _
  | sample k ih =>
    simp only [grindRun]
    exact allQueriesSatisfy_bind (allQ_squeeze _) fun r ↦ ih _ _ _ _ _
  | grind bits k ih =>
    simp only [grindRun]
    refine allQueriesSatisfy_bind (allQ_findNonceBelow _ _ _) fun o ↦ ?_
    split
    · exact allQ_pure _
    · exact allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦ ih _ _ _ _
  | commit ht w row k ih =>
    simp only [grindRun]
    exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
      allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦ ih _ _ _ _
  | query i ps k ih =>
    simp only [grindRun]
    split
    · exact allQ_pure _
    · exact ih _ _ _ _ _

/-- **`grindRun` follows the duplex discipline** from a sponge whose state is an answer. -/
theorem duplexP_grindRun (fuel : ℕ) {α β : Type} (P : VerifierProgram α) (S : Option (Script β))
    (sp : Sponge) (cs : List (ℕ × Word)) (roots : List Digest320) {h : List KeccakState}
    (hsp : sp.state ∈ h) :
    DuplexP (grindRun callKeccakF1600 fuel P S sp cs roots) h fun _ _ ↦ True := by
  induction P generalizing S sp cs roots h with
  | ret a => trivial
  | fail => trivial
  | read k ih =>
    simp only [grindRun]
    exact (duplexP_absorb hsp _ _).bind fun sp' h' hs' ↦ ih _ _ _ _ _ hs'
  | sample k ih =>
    simp only [grindRun]
    exact (duplexP_squeeze hsp).bind fun r h' hr ↦ ih _ _ _ _ _ hr
  | grind bits k ih =>
    simp only [grindRun]
    refine (duplexP_findNonceBelow bits hsp fuel).bind fun r h' hr ↦ ?_
    split
    · trivial
    · exact (duplexP_absorbNonce hr _).bind fun r' h'' hr' ↦ ih _ _ _ _ hr'
  | commit ht w row k ih =>
    simp only [grindRun]
    exact (duplexP_absorb hsp _ _).bind fun sp0 h0 hs0 ↦ (duplexP_absorb hs0 _ _).bind
      fun sp1 h1 hs1 ↦ ih _ _ _ _ hs1
  | query i ps k ih =>
    simp only [grindRun]
    split
    · trivial
    · exact ih _ _ _ _ _ hsp

/-! ## The commitment, the opening and the verifier over the permutation call -/

/-- **The commitment makes at most `2^40` permutation calls.** -/
theorem qc_commit (shape : Shape) (words : Vector K (2 ^ shape.n)) :
    Common.QueryCostAtMost
      (Prover.commit (M := OracleComp KeccakCalls) callKeccakF1600 shape words) hashBlocks
      (2 ^ 40) := by
  unfold Prover.commit
  by_cases hv : shape.Valid
  · obtain ⟨first, rest, hl, hf, hr, -, -⟩ := exists_ladder hv
    rw [hl]
    have hh : levelHeight shape.n first.whir ≤ 30 := by
      have h1 : shape.n ≤ 32 := hv.2.1
      have h4 := hv.2.2.2
      have hlb : EndToEnd.laneBits = 6 := rfl
      unfold levelHeight
      rw [hf, hr, hlb]
      omega
    have hT := calls_buildTree (levelHeight shape.n first.whir) 64
      (LeanVM.Prover.stackWordFast shape.n shape.logInvRate words.toArray) (by
        intro x
        simp [LeanVM.Prover.stackWordFast, LeanVM.Prover.stackWordFast.stackWordOf])
    have hp : 2 ^ levelHeight shape.n first.whir ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hh
    have hn : shape.n ≤ 32 := hv.2.1
    refine Calls.mono (N := (2 ^ levelHeight shape.n first.whir * (8 * 64 / 136 + 1) +
      2 ^ levelHeight shape.n first.whir) + (shape.n + 0))
      (hT.bind fun tree ↦ (calls_oodPoint shape _).bind fun _ ↦ Calls.pure' _ 0) ?_
    norm_num
    omega
  · have : ladder shape.n shape.logInvRate = none := by
      unfold ladder
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hv)
    rw [this]
    exact Calls.pure' _ _

/-- **The opening with its hints makes at most `2^60` permutation calls**, for a fuel of at most
`2^25`. -/
theorem qc_proveLog {shape : Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 25) :
    Common.QueryCostAtMost
      (proveLog (M := OracleComp KeccakCalls) callKeccakF1600 committed point fuel) hashBlocks
      (2 ^ 60) := by
  unfold proveLog
  by_cases hv : shape.Valid
  · obtain ⟨first, rest, hl, -⟩ := exists_ladder hv
    rw [hl]
    have hc := pcsCheck_of_valid hv
    unfold pcsCheck at hc
    rw [hl] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn : shape.n ≤ 32 := hv.2.1
    have hU : runUnit fuel ≤ 2 ^ 39 := by unfold runUnit; omega
    have hU2 : 2 ^ 20 * runUnit fuel ≤ 2 ^ 20 * 2 ^ 39 := Nat.mul_le_mul_left _ hU
    refine Calls.mono (N := shape.n + (7 + (1 + (2 ^ 20 * runUnit fuel + 0))))
      ((calls_oodPoint _ _).bind fun oodPoint ↦ ((calls_shake256_320 _).mono (M := 7) (by
        rw [claimBytes_length]; omega)).bind fun digest ↦ ((Calls.queryF _).mono (M := 1)
        le_rfl).bind fun seed ↦
          (calls_runFromLog fuel 36 le_rfl _ _ _ _ _ _
            (costLE_verifyWhir hv hl point.toList _ oodPoint _)
            (wordsLE_proveWhir 36 _ _ _ _ _ hc.1.1)).bind fun _ ↦ Calls.pure' _ 0) ?_
    omega
  · have : ladder shape.n shape.logInvRate = none := by
      unfold ladder
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hv)
    rw [this]
    exact Calls.pure' _ _

/-- **The verifier makes at most `2^60` permutation calls.** -/
theorem qc_verifyFoldsWith (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Common.QueryCostAtMost
      (verifyFoldsWith (M := OracleComp KeccakCalls) callKeccakF1600 shape commitment claim proof)
      hashBlocks (2 ^ 60) := by
  unfold verifyFoldsWith
  by_cases hv : shape.Valid
  · obtain ⟨first, rest, hl, hf, hr, -⟩ := exists_ladder hv
    rw [hl]
    have hc := pcsCheck_of_valid hv
    unfold pcsCheck at hc
    rw [hl] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hn : shape.n ≤ 32 := hv.2.1
    have hh : levelHeight shape.n first.whir ≤ 30 := by
      have h4 := hv.2.2.2
      have hlb : EndToEnd.laneBits = 6 := rfl
      unfold levelHeight
      rw [hf, hr, hlb]
      omega
    have hlanes : shape.lanes ≤ 64 := by
      show 2 ^ Whir.initialFold ≤ 64
      decide +kernel
    have hroots : ∀ r ∈ [(commitment.root, levelHeight shape.n first.whir, shape.lanes,
        shape.lanes)], r.2.1 ≤ 36 ∧ r.2.2.1 ≤ 64 ∧ r.2.2.2 ≤ 64 := by
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      exact ⟨show levelHeight shape.n first.whir ≤ 36 by omega, hlanes, hlanes⟩
    have hseed : Calls (claimSeedWith callKeccakF1600 shape commitment claim) (7 + 1) := by
      unfold claimSeedWith
      exact ((calls_shake256_320 _).mono (M := 7) (by
        rw [claimBytes_length]; omega)).bind fun _ ↦ Calls.queryF _
    refine Calls.mono (N := shape.n + ((7 + 1) + (2 ^ 20 + 0)))
      ((calls_oodPoint _ _).bind fun oodPoint ↦ hseed.bind fun seed ↦
        (calls_run 36 _ _ (2 ^ 20) _
          (costLE_verifyWhir hv hl claim.point.toList claim.value oodPoint commitment.oodValue)
          (widthsLE_verifyWhir _ _ _ _ _ _ (foldsLE_of_pcsHeightsLE _ _ _ hc.1.1))
          hroots).bind fun r ↦ ?_) ?_
    · split <;> exact Calls.pure' _ _
    · omega
  · have : ladder shape.n shape.logInvRate = none := by
      unfold ladder
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hv)
    rw [this]
    exact Calls.pure' _ _

/-- A shape that is not valid has no levels, so its commitment is none. -/
theorem commit_of_not_valid {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)
    {shape : Shape} (hv : ¬ shape.Valid) (words : Vector K (2 ^ shape.n)) :
    Prover.commit π shape words = pure none := by
  have : ladder shape.n shape.logInvRate = none := by
    unfold ladder
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hv)
  unfold Prover.commit
  rw [this]

/-- **The commitment in the zero-knowledge layout makes at most `2^41` permutation calls for each
table of masks.** -/
theorem qc_zkCommit {n : ℕ} (logInvRate : ℕ) (data : Vector K (2 ^ n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    Common.QueryCostAtMost
      (Prover.Zk.commit (M := OracleComp KeccakCalls) callKeccakF1600 logInvRate data masks)
      hashBlocks (masks.length * 2 ^ 41) := by
  induction masks with
  | nil =>
    unfold Prover.Zk.commit
    exact Calls.pure' _ _
  | cons m rest ih =>
    unfold Prover.Zk.commit
    split
    · exact Calls.pure' _ _
    · by_cases hv : Shape.Valid ⟨n + 2, logInvRate⟩
      · have hn : n + 2 ≤ 32 := hv.2.1
        refine Calls.mono (N := 2 ^ 40 + ((n + 2) + rest.length * 2 ^ 41))
          ((qc_commit _ _).bind fun r ↦ ?_) ?_
        · cases r with
          | none => exact (Calls.pure' _ _).mono (Nat.zero_le _)
          | some c =>
            refine Calls.mono (N := (n + 2) + rest.length * 2 ^ 41)
              ((calls_oodPoint _ _).bind fun _ ↦ ?_) le_rfl
            split
            · exact Calls.pure' _ _
            · exact ih
        · rw [List.length_cons, Nat.succ_mul]
          omega
      · rw [commit_of_not_valid _ hv]
        exact Calls.pure' _ _

end LeanPcs.Complete

end
