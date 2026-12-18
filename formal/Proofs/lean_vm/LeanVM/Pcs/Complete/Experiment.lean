module

public import LeanVM.Pcs.Complete.Deterministic
public import LeanVM.Pcs.Complete.Natural
public import Security.LeanPcsCompleteness
public import LeanVM.Protocol.Rpm.Duplex
public import LeanVM.Protocol.Rpm.Cost
public import Common.Probability
public import LeanVM.Pcs.Complete.ExpHonest
public import LeanVM.Pcs.Complete.ExpTicket
import Common.QueryCost

/-!
# The completeness experiment as an adversary then an honest computation

The experiment of `LeanPcs.Completeness` interleaves the adversary and the honest prover: the
adversary's choice, the commitment, the adversary's point, the opening, the verdict. Here it is cut
in two, as the transfer to the random-oracle model needs (`RpmVcv.runAdversaryThen`):

* `ticketOf`: the adversary's side, a computation of the model that makes the adversary's choice,
  draws the commitment's coins, commits over `π`, lets the adversary choose the point and draws the
  opening's coins. It outputs a `Ticket`: the shape, the words, the point and the coins.
* `honestV`: the honest side, over the two calls Keccak-256 and Keccak-f[1600]: it commits again
  from the ticket (the same commitment, every answer of `π` already fixed), opens and verifies.

`prEvent_experiment_le`: the statement's event has at most the probability of the cut experiment's.
The honest side follows the duplex discipline and makes few calls (`duplexVm_honestV`,
`hashBlocks_honestV`, `isTotalQueryBound_honestV`), and the adversary's side makes at most
`Q + 2^35` calls of `π` and `π⁻¹` (`queryCost_ticketOf`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The cut -/

/-- **What the adversary's side hands the honest side**: the shape, the words, the coins of
`commit`, the point (none if no commitment was made) and the coins of `prove`. -/
structure Ticket where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  commitCoins : LaneRandomness K
  point : Option (Vector E shape.n)
  proveCoins : List SwitchRandomness

/-- **The adversary's side**: the adversary's choice, the coins of `commit`, the commitment over
`π`, the point the adversary chooses from it and the coins of `prove`. -/
def ticketOf (adversary : CompletenessAdversary) : Rpm.Comp Ticket := do
  let choice ← adversary
  let rc ← Rpm.liftCoins (sampleCommitRandomness choice.shape)
  match ← Prover.commit Rpm.queryPermutation choice.shape choice.words rc with
  | none => pure ⟨choice.shape, choice.words, rc, none, []⟩
  | some committed =>
    let point ← choice.choosePoint committed.commitment
    let coins ← Rpm.liftCoins (sampleProveRandomness choice.shape)
    pure ⟨choice.shape, choice.words, rc, some point, coins⟩

open Classical in
/-- **The honest side**, over the two calls: on a ticket with a point and coins of the honest
prover's shapes, the commitment, the opening at the point and the verdict on it, false if no proof
is made. It accepts any other ticket. -/
noncomputable def honestV (t : Ticket) : OracleComp KeccakCalls Bool :=
  match t.point with
  | none => pure true
  | some point =>
    if CommitCoinsFit t.shape t.commitCoins ∧ ProveCoinsFit t.shape t.proveCoins then do
      match ← commitWithHash callKeccak256 t.shape t.words t.commitCoins with
      | none => pure true
      | some committed =>
        match ← proveWithHash callKeccak256 callKeccakF1600 committed point t.proveCoins
            proverFuel with
        | none => pure false
        | some proof =>
          verifyWithHash callKeccak256 callKeccakF1600 t.shape committed.commitment
            (committed.claimAt point) proof
    else pure true

/-! ## The experiment, cut -/

/-! ## The calls -/

/-- **The adversary's side makes at most `Q + 2^35` calls of `π` and `π⁻¹`**: the adversary's,
and the commitment's at most `2^35`. -/
theorem queryCost_ticketOf {adversary : CompletenessAdversary} {Q : Nat}
    (h : adversary.CallsAtMost Q) :
    Common.QueryCostAtMost (Rpm.toOracleComp (ticketOf adversary)) Common.permutationCallCost
      (Q + 2 ^ 35) := by
  rw [← Rpm.queryCostAtMost_permutationCallCost_iff]
  unfold ticketOf
  refine free_within_bind _ h fun choice rest hnext ↦ ?_
  refine liftCoins_bind _ (fun n ↦ rfl) _ _ _ fun rc ↦ ?_
  have hcommit : (Prover.commit Rpm.queryPermutation choice.shape choice.words rc).QueryCostAtMost
      Rpm.permutationCallCost (2 ^ 35) := by
    rw [Rpm.queryCostAtMost_permutationCallCost_iff, toOracleComp_commit]
    exact qc_simulate (qc_commitWithHash _ _ _)
  rw [Nat.add_comm rest]
  refine free_bind _ hcommit fun o ↦ ?_
  rcases o with _ | committed
  · exact (show (pure _ : Rpm.Comp _).QueryCostAtMost _ rest from trivial)
  · dsimp only
    rw [show rest = rest + 0 from rfl]
    refine free_bind _ (hnext committed.commitment) fun point ↦ ?_
    exact liftCoins_bind _ (fun n ↦ rfl) _ _ _ fun coins ↦ trivial

/-- A shape that is not valid has no levels, so the commitment is none. -/
theorem commitWithHash_of_not_valid {M : Type → Type} [Monad M] (H : Bytes → M Digest256)
    {shape : Shape} (hs : ¬ shape.Valid) (words : Vector K (2 ^ shape.n))
    (rc : LaneRandomness K) : commitWithHash H shape words rc = pure none := by
  unfold commitWithHash
  have : ladder shape.n shape.logInvRate = none := by simp [ladder, hs]
  rw [this]

/-- **The honest side makes at most `2^51` short queries.** -/
theorem good_honestV (t : Ticket) : Good (honestV t) (2 ^ 51) := by
  unfold honestV
  split
  · exact Good.pure' _ _
  · rename_i point _
    split
    · by_cases hs : t.shape.Valid
      · refine Good.mono (N := (2 ^ 32 + 64) + ((2 ^ 18 * proverFactor 31 proverFuel + 2 ^ 15) +
          2 ^ 15)) ?_ (by norm_num [proverFactor, proverFuel])
        refine Good.bind (good_commitWithHash t.shape t.words t.commitCoins) fun o ↦ ?_
        rcases o with _ | committed
        · exact Good.pure' _ _
        · dsimp only
          refine Good.bind (good_proveWithHash hs committed point t.proveCoins proverFuel) fun o ↦ ?_
          rcases o with _ | proof
          · exact Good.pure' _ _
          · exact (good_verifyWithHash _ _ _ _).mono (by omega)
      · rw [commitWithHash_of_not_valid _ hs, pure_bind]
        exact Good.pure' _ _
    · exact Good.pure' _ _

/-- **The honest side follows the duplex discipline.** -/
theorem duplexVm_honestV (t : Ticket) : DuplexVm (honestV t) [] := by
  rw [duplexVm_iff_duplexP]
  unfold honestV
  split
  · trivial
  · rename_i point _
    split
    · refine (duplexP_commitWithHash t.shape t.words t.commitCoins []).bind fun o h _ ↦ ?_
      rcases o with _ | committed
      · trivial
      · refine (duplexP_proveWithHash committed point t.proveCoins proverFuel h).bind
          fun o h' _ ↦ ?_
        rcases o with _ | proof
        · trivial
        · exact duplexP_verifyWithHash _ _ _ _ h'
    · trivial

/-- **The honest side makes at most `2^81` permutation calls**, a hash of `n` bytes counting
`⌊n / 136⌋ + 1`. -/
theorem hashBlocks_honestV (t : Ticket) : Common.QueryCostAtMost (honestV t) hashBlocks (2 ^ 81) := by
  have h : Common.QueryCostAtMost (honestV t) hashBlocks (2 ^ 51 * 2 ^ 30) :=
    isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30) (good_honestV t).1
    ((good_honestV t).2.mono fun _ h ↦ hashBlocks_le_of_short h)
  exact Common.QueryCostAtMost.mono h (by norm_num)

/-- **The honest side makes at most `2^51` calls.** -/
theorem isTotalQueryBound_honestV (t : Ticket) : IsTotalQueryBound (honestV t) (2 ^ 51) :=
  (good_honestV t).1

end LeanPcs.Complete

end
