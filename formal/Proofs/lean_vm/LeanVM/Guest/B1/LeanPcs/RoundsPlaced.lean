/-
  LeanVM.Guest.B1.LeanPcs.RoundsPlaced

  The placed lemmas of the rounds' functions in the form the opening's assembly composes
  (`PlacedAt`), each a leaf of its caller's shape.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Placed
public import LeanVM.Guest.B1.LeanPcs.PowerAt
public import LeanVM.Guest.B1.LeanPcs.ClosingAt
public import LeanVM.Guest.B1.LeanPcs.FoldRoundsAt
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
public import LeanVM.Guest.Budget.LeanPcsLeafWords
import LeanVM.Guest.B1.Eq.FoldFinal
import LeanVM.Guest.B1.Fwd.PureIn
import Mathlib.Tactic.IntervalCases

/-!
# The rounds' functions, placed as leaves

`lean_pcs_power` is a leaf of `levelShp`, `lean_pcs_closing` an arm of `finalShp`'s closing dispatch,
`lean_pcs_fold_rounds` an arm of both shapes' fold dispatch. Their trees pop nothing and are exact at
every node. `lean_pcs_power`'s words are within its leaf's bound by the words certificate
(`Shp.leaf_total_le`), and so are those of the evaluation `lean_pcs_closing` calls. The other two's
exact words are within theirs by the kernel's comparison (`closingOk_all`,
`Count.foldRounds_words_le`).

* `placedAt_of_leaf`: a leaf's `PlacedAt` from its completeness popping nothing, exact at every
  node, within words at most the leaf's bound;
* `lean_pcs_power_placed`: `lean_pcs_power` at `[x, g^n]`, `n < 2^LEAN_PCS_Q_BITS`, returns `x^n`;
* `lean_pcs_closing_placed`: the closing rounds of `i + 1` variables, on the rounds a `foldRun` at zero
  bits accepts and the final polynomial, return the last claim and the polynomial at the rounds'
  challenges;
* `lean_pcs_fold_rounds_placed`: the fold rounds at `b` grinding bits, on the rounds a `foldRun` accepts,
  return a pointer to the last sponge's run, the cursor past the rounds and the last claim.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen multilinearEval)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **A leaf's placed lemma** from its completeness by a tree that pops nothing and is exact at
every node, within `B` words, `B` at most the leaf's bound. -/
theorem placedAt_of_leaf {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {es : List (ℕ × ℕ)} {B v : ℕ}
    (hv : (Shp.leaf f es).eval true wcertOf LeanVM.Guest.Deployed.fs = some v) (hB : B ≤ v)
    (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2))
    (h : CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 f Lin args Out
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B) :
    PlacedAt cert f Lin args Out (.leaf f es) [] :=
  ⟨v, hv, CompleteAtDTBR.placedLeaf (ps := [])
    (h.mono hB fun rd t ht ↦ ⟨by rw [ht.1]; exact SameStreams.refl _, ht.2⟩) es ha⟩

/-- **`lean_pcs_power`, placed**: at `n_g = g^n`, `n < 2^LEAN_PCS_Q_BITS`, it returns `x^n`. -/
theorem lean_pcs_power_placed (x : E) {n : ℕ} (hn : n < 2 ^ leanPcsQBits) (Lin : Layout) :
    PlacedAt cert fn_idx% «lean_pcs_power» Lin [x, gen ^ n] (Returns [x ^ n])
      (.leaf fn_idx% «lean_pcs_power» []) [] := by
  obtain ⟨v, hv, -⟩ := power_words_le
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (lean_pcs_power_completeAt 16 x hn Lin fun rd t args rets hn hvd hb ↦ ?_)
  exact Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked w_handOk hv hn hvd hb
    fun _ h ↦ absurd h List.not_mem_nil

/-- The arm `i` of the closing dispatch is `closingTable`'s entry of `i + 1` variables. -/
theorem closingArm_mem {i : ℕ} (hi : i < 5) :
    (i + 1, leanPcsClosingArms.getD i 0) ∈ closingTable := by
  interval_cases i <;> decide

/-- The evaluations `lean_pcs_closing` calls read memory alone. -/
theorem closingMsg_pure : coreProgram.PureIn (foldFinalMsgNames.map (·.1)) :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **The closing rounds of `i + 1` variables are counted**: the evaluation has a words bound, and
the arm's frame, a frame of `plain_round` a round and that bound are within the arm's leaf's. -/
def closingOkG (cert : FnId → Cert) (fs : FnId → ℕ) (i : ℕ) : Bool :=
  match (armShp leanPcsClosingArms i []).eval true cert fs,
    (Shp.leaf (closingMsgFn (i + 1)) []).eval true cert fs with
  | some v, some vm =>
    Nat.ble (fs (leanPcsClosingArms.getD i 0) + ((i + 1) * fs fn_idx% «plain_round» + vm)) v
  | _, _ => false

/-- Every arm is counted, at the certificates and the frame sizes by index. -/
theorem closingOk_all : (List.range 5).all (closingOkG wcertFast fsFast) = true := by
  decide +kernel

theorem closingOk {i : ℕ} (hi : i < 5) : closingOkG wcertOf Deployed.fs i = true := by
  have h := List.all_eq_true.mp closingOk_all i (List.mem_range.mpr hi)
  rw [wcertFast_eq, fsFast_eq] at h
  exact h

/-- **`lean_pcs_closing`, placed**: the arm `i` of the closing dispatch, on `i + 1` rounds that
`foldRun` accepts at zero bits from the sponge `S` and `claim`, and the `2^(i + 1)` words `fold`.
The caller's words hold the sponge's cells at `fsE`, the rounds' words at `curE`, their challenges
at `tlE` and `fold` at `msgE`. -/
theorem lean_pcs_closing_placed (hR : B1.VerifySub.DeployedRuns cert) {i : ℕ} (hi : i < 5)
    {rounds : List (E × E × E)} {S : KeccakState} {claim : E} {out : List E × E × KeccakState}
    {fold : List E} {fsE curE tlE msgE : ℕ} {Lin : Layout} (hlen : rounds.length = i + 1)
    (hrun : foldRun 0 rounds S claim = some out) (hfold : fold.length = 2 ^ (i + 1))
    (hS : (fsE, cellsList S) ∈ Lin) (hcur : (curE, foldWords 0 rounds) ∈ Lin)
    (htl : (tlE, out.1) ∈ Lin) (hmsg : (msgE, fold) ∈ Lin) :
    PlacedAt cert (leanPcsClosingArms.getD i 0) Lin
      [VerifySub.ptr fsE, VerifySub.ptr curE, claim, VerifySub.ptr tlE, VerifySub.ptr msgE]
      (Returns [out.2.1, multilinearEval fold out.1]) (armShp leanPcsClosingArms i []) [] := by
  have hmem := closingArm_mem hi
  have hm := (closingTable_msg _ hmem).2
  have hc := closingOk hi
  unfold closingOkG at hc
  split at hc
  swap
  · exact absurd hc Bool.false_ne_true
  next v vm hv hvm =>
  refine placedAt_of_leaf hv (Nat.le_of_ble_eq_true hc) (fun _ h ↦ absurd h List.not_mem_nil)
    (lean_pcs_closing_completeAt hR.fit _ hmem 16 hlen hrun hS hcur htl hmsg
      (CompleteAtDem.ofFBT (VerifySub.CompleteAtFBT.toE (T := fun _ _ ↦ True) (fun fp ↦ ?_)
        (closingMsg_exactOk _ hmem))))
  exact (completeAt_of_rel_pureBat closingMsg_pure (List.mem_map.mpr ⟨_, hm, rfl⟩)
    (fun rd hL ↦ (fold_final_msg_holds _ hm rd [VerifySub.ptr msgE, VerifySub.ptr tlE]
        [multilinearEval fold out.1]).mpr
      ⟨fold, out.1, hfold, (length_foldRun hrun).trans hlen, hL (msgE, fold) List.mem_cons_self,
        hL (tlE, out.1) (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩) 16
    fun rd t hn hv' hb ↦ Shp.leaf_total_le Deployed.fs_tailKey_le w_checked w_handOk hvm hn hv'
      hb fun _ h ↦ absurd h List.not_mem_nil).toDTB fp

/-- The arm `b` of the fold dispatch, with its loop, is `foldRoundsTable`'s entry of `b` bits. -/
theorem foldArm_mem {b : ℕ} (hb : b < 17) :
    (b, leanPcsFoldArms.getD b 0, leanPcsFoldLoops.getD b 0) ∈ foldRoundsTable := by
  interval_cases b <;> decide

/-- **`lean_pcs_fold_rounds`, placed**: the arm `b` of the fold dispatch, on at least one round that
`foldRun` accepts at `b` bits from the sponge `S` and `claim`. The caller's words hold the sponge's
cells at `fsE`, the rounds' words at `curE`, their challenges at `alE` and, when the level grinds,
the exponent table at `sqE`. -/
theorem lean_pcs_fold_rounds_placed (hR : B1.VerifySub.DeployedRuns cert) {b : ℕ} (hb : b < 17) {rounds : List (E × E × E)}
    {S : KeccakState} {claim : E} {out : List E × E × KeccakState} {fsE curE alE sqE : ℕ}
    {Lin : Layout} (hne : rounds ≠ []) (hlen : rounds.length < 2 ^ 32)
    (hrun : foldRun b rounds S claim = some out) (hS : (fsE, cellsList S) ∈ Lin)
    (hcur : (curE, foldWords b rounds) ∈ Lin) (hal : (alE, out.1) ∈ Lin)
    (hsq : b ≠ 0 → (sqE, expTabAllWords) ∈ Lin) :
    PlacedAt cert (leanPcsFoldArms.getD b 0) Lin
      [VerifySub.ptr fsE, VerifySub.ptr curE, claim, VerifySub.ptr alE,
        VerifySub.ptr sqE * gen ^ winTabAt, gen ^ rounds.length]
      (RunOut out.2.2 [] [VerifySub.ptr (curE + roundLen b * rounds.length), out.2.1])
      (armShp leanPcsFoldArms b [(5, rounds.length)]) [] := by
  obtain ⟨v, hv, hle⟩ := foldRounds_words_le hb (n := rounds.length)
    (List.length_pos_iff.mpr hne) (by omega)
  refine placedAt_of_leaf hv hle (fun q hq ↦ ?_)
    (lean_pcs_fold_rounds_completeAt hR.fit _ (foldArm_mem hb) (by norm_num) hne hlen
      hrun hS hcur hal hsq)
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK _

end
end LeanVM.Guest.B1.LeanPcs
