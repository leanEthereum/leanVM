/-
  LeanVM.Guest.B1.Pcs.RoundsPlaced

  The placed lemmas of the rounds' functions in the form the opening's assembly composes
  (`PlacedAt`), each a leaf of its caller's shape.
-/

module

public import LeanVM.Guest.B1.Pcs.Placed
public import LeanVM.Guest.B1.Pcs.PowerAt
public import LeanVM.Guest.B1.Pcs.ClosingAt
public import LeanVM.Guest.B1.Pcs.FoldRoundsAt
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import Mathlib.Tactic.IntervalCases
public import LeanVM.Guest.Budget.PcsLeafWords

/-!
# The rounds' functions, placed as leaves

`pcs_power` is a leaf of `levelShp`, `pcs_closing` an arm of `finalShp`'s closing dispatch,
`pcs_fold_rounds` an arm of both shapes' fold dispatch. Their trees pop nothing and are exact at
every node. `pcs_power`'s words are within its leaf's bound by the words certificate
(`Shp.leaf_total_le`), the other two's exact words by the kernel's comparison with it
(`Count.closing_words_le`, `Count.foldRounds_words_le`).

* `placedAt_of_leaf`: a leaf's `PlacedAt` from its completeness popping nothing, exact at every
  node, within words at most the leaf's bound;
* `pcs_power_placed`: `pcs_power` at `[x, g^n]`, `n < 2^PCS_Q_BITS`, returns `x^n`;
* `pcs_closing_placed`: the closing rounds of `i + 1` variables, on the rounds a `foldRun` at zero
  bits accepts, return a pointer to the last sponge's run and the last claim;
* `pcs_fold_rounds_placed`: the fold rounds at `b` grinding bits, on the rounds a `foldRun` accepts,
  return a pointer to the last sponge's run, the cursor past the rounds and the last claim.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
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

/-- **`pcs_power`, placed**: at `n_g = g^n`, `n < 2^PCS_Q_BITS`, it returns `x^n`. -/
theorem pcs_power_placed (x : E) {n : ℕ} (hn : n < 2 ^ pcsQBits) (Lin : Layout) :
    PlacedAt cert fn_idx% «pcs_power» Lin [x, gen ^ n] (Returns [x ^ n])
      (.leaf fn_idx% «pcs_power» []) [] := by
  obtain ⟨v, hv, -⟩ := power_words_le
  refine placedAt_of_leaf hv le_rfl (fun _ h ↦ absurd h List.not_mem_nil)
    (pcs_power_completeAt 16 x hn Lin fun rd t args rets hn hvd hb ↦ ?_)
  exact Shp.leaf_total_le LeanVM.Guest.Deployed.fs_tailKey_le w_checked w_handOk hv hn hvd hb
    fun _ h ↦ absurd h List.not_mem_nil

/-- The arm `i` of the closing dispatch is `closingTable`'s entry of `i + 1` variables. -/
theorem closingArm_mem {i : ℕ} (hi : i < 5) :
    (i + 1, pcsClosingArms.getD i 0) ∈ closingTable := by
  interval_cases i <;> decide

/-- **`pcs_closing`, placed**: the arm `i` of the closing dispatch, on `i + 1` rounds that
`foldRun` accepts at zero bits from the sponge `S` and `claim`. The caller's words hold the sponge's
cells at `fsE`, the rounds' words at `curE` and their challenges at `tlE`. -/
theorem pcs_closing_placed (hR : B1.VerifySub.DeployedRuns cert) {i : ℕ} (hi : i < 5) {rounds : List (E × E × E)} {S :
    KeccakState}
    {claim : E} {out : List E × E × KeccakState} {fsE curE tlE : ℕ} {Lin : Layout}
    (hlen : rounds.length = i + 1) (hrun : foldRun 0 rounds S claim = some out)
    (hS : (fsE, cellsList S) ∈ Lin) (hcur : (curE, foldWords 0 rounds) ∈ Lin)
    (htl : (tlE, out.1) ∈ Lin) :
    PlacedAt cert (pcsClosingArms.getD i 0) Lin
      [VerifySub.ptr fsE, VerifySub.ptr curE, claim, VerifySub.ptr tlE]
      (RunOut out.2.2 [] [out.2.1]) (armShp pcsClosingArms i []) [] := by
  obtain ⟨v, hv, hle⟩ := closing_words_le hi
  exact placedAt_of_leaf hv hle (fun _ h ↦ absurd h List.not_mem_nil)
    (pcs_closing_completeAt hR.fit _ (closingArm_mem hi) 16 hlen hrun hS hcur htl)

/-- The arm `b` of the fold dispatch, with its loop, is `foldRoundsTable`'s entry of `b` bits. -/
theorem foldArm_mem {b : ℕ} (hb : b < 17) :
    (b, pcsFoldArms.getD b 0, pcsFoldLoops.getD b 0) ∈ foldRoundsTable := by
  interval_cases b <;> decide

/-- **`pcs_fold_rounds`, placed**: the arm `b` of the fold dispatch, on at least one round that
`foldRun` accepts at `b` bits from the sponge `S` and `claim`. The caller's words hold the sponge's
cells at `fsE`, the rounds' words at `curE`, their challenges at `alE` and, when the level grinds,
the exponent table at `sqE`. -/
theorem pcs_fold_rounds_placed (hR : B1.VerifySub.DeployedRuns cert) {b : ℕ} (hb : b < 17) {rounds : List (E × E × E)}
    {S : KeccakState} {claim : E} {out : List E × E × KeccakState} {fsE curE alE sqE : ℕ}
    {Lin : Layout} (hne : rounds ≠ []) (hlen : rounds.length < 2 ^ 32)
    (hrun : foldRun b rounds S claim = some out) (hS : (fsE, cellsList S) ∈ Lin)
    (hcur : (curE, foldWords b rounds) ∈ Lin) (hal : (alE, out.1) ∈ Lin)
    (hsq : b ≠ 0 → (sqE, expTabAllWords) ∈ Lin) :
    PlacedAt cert (pcsFoldArms.getD b 0) Lin
      [VerifySub.ptr fsE, VerifySub.ptr curE, claim, VerifySub.ptr alE,
        VerifySub.ptr sqE * gen ^ winTabAt, gen ^ rounds.length]
      (RunOut out.2.2 [] [VerifySub.ptr (curE + roundLen b * rounds.length), out.2.1])
      (armShp pcsFoldArms b [(5, rounds.length)]) [] := by
  obtain ⟨v, hv, hle⟩ := foldRounds_words_le hb (n := rounds.length)
    (List.length_pos_iff.mpr hne) (by omega)
  refine placedAt_of_leaf hv hle (fun q hq ↦ ?_)
    (pcs_fold_rounds_completeAt hR.fit _ (foldArm_mem hb) (by norm_num) hne hlen
      hrun hS hcur hal hsq)
  rw [List.mem_singleton.mp hq]
  exact gen_pow_eq_ofK _

end
end LeanVM.Guest.B1.Pcs
