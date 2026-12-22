/-
  LeanVM.Guest.B1.Pcs.FoldRoundsComplete

  `pcs_fold_rounds`, completely: on a memory holding the rounds' honest words, chain and states,
  the function relates its arguments to the last sponge, the cursor past the words and the last
  claim.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRounds
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.B1.Whir.CLoop
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.StmtsAppend
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `pcs_fold_rounds`, completely

The converse of `FoldRounds.lean`, at the relation: where the memory holds what an honest run
writes, every specialization's relation holds.

* `RoundHeld bits rd chain cursor alphas j fs claim S r c S' fs'`: the honest memory of the round
  at `g^j`: the chain's four cells, the capacity of `S` at the sponge's pointer, the round's words
  at its cursor, its challenge at `alphas·g^j`, and a run of the state left at the next pointer.
* `plainLoop_iter`, `grindLoop_iter`: on it, the loop's iteration holds of a valuation, the honest
  one (`grindAt`, then the grind's `gcVals` and the round's tail).
* `RoundsHeld`: the rounds' honest memory in order; **`pcs_fold_rounds_complete`**: on it, the
  function's relation at `g^n` returns the chain's last pointer, the cursor past the words and the
  claim `foldRun` returns.

A grind's window range checks pass on a memory defined below `2^κ`, `11 ≤ κ` (`LowDef`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Whir (FnIs osParams AllOk loop_complete holdsList_flat)

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## One iteration -/

/-- **The honest memory of the round at `g^j`**: the chain's cells `2j`, `2j + 1` hold the sponge's
pointer and the claim, the pointer the capacity of `S`; the round's words are at its cursor, the
round runs from `S` to `S'` with the challenge `c`, stored at `alphas·g^j`; the chain's next two
cells hold a pointer to a run of `S'` and the folded claim. -/
def RoundHeld (bits : ℕ) (rd : Reader) (chain cursor alphas : E) (j : ℕ) (fs claim : E)
    (S : KeccakState) (r : E × E × E) (c : E) (S' : KeccakState) (fs' : E) : Prop :=
  LoadHolds rd chain (2 * j) fs ∧ LoadHolds rd chain (2 * j + 1) claim ∧ PtrAt rd fs S ∧
    foldStep bits S r = some (c, S') ∧
    ReadsAt rd (cursor * gen ^ (roundLen bits * j)) (roundWords bits r) ∧
    LoadHolds rd alphas j c ∧ LoadHolds rd chain (2 * j + 2) fs' ∧
    LoadHolds rd chain (2 * j + 3) (r.1 + c * (claim + (1 + c) * r.2.1)) ∧ StateAt rd fs' S'

/-- **The iteration at zero bits holds on an honest memory**, of the honest valuation. -/
theorem plainLoop_iter
    (hT : ∀ a r, MeaningPlainRound rd a r → C fn_idx% «plain_round» a r)
    {chain cursor alphas tabs N : E} {j : ℕ} {fs claim : E} {S S' : KeccakState}
    {r : E × E × E} {c fs' : E} (h : RoundHeld 0 rd chain cursor alphas j fs claim S r c S' fs') :
    ∃ σ : Val, (osParams 6).map σ = gen ^ j :: N :: [chain, cursor, tabs, alphas] ∧
      AllOk C rd σ plainLoopA ∧ σ (.n 19) = gen ^ j * gen + N ∧
      [σ (.n 21), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        gen ^ j * gen :: N :: [chain, cursor, tabs, alphas] := by
  obtain ⟨l0, l1, hptr, hstep, hreads, la, l2, l3, hst⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((foldStep_zero S r).symm.trans hstep))
  rw [show roundLen 0 = 2 from rfl, two_mul, pow_add] at hreads
  refine ⟨Val.ofArgs [gen ^ j, N, chain, cursor, tabs, alphas, gen ^ j * gen ^ j,
    chain * (gen ^ j * gen ^ j), fs, gen ^ j * gen ^ j, cursor * (gen ^ j * gen ^ j), claim, fs',
    cursor * (gen ^ j * gen ^ j) * gen ^ 2,
    r.1 + ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1 *
      (claim + (1 + ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1) * r.2.1),
    ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).squeeze.1, alphas * gen ^ j, gen,
    gen ^ j * gen, gen ^ j * gen + N, gen, gen ^ j * gen], rfl, ?_, rfl, rfl⟩
  refine ((holdsList_flat plainLoopA plainLoopA_flat True (fun _ ↦ True)).mp ?_).1
  simp only [plainLoopA, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    and_true]
  exact ⟨rfl, rfl, (chain_load (k := 0)).mpr l0, rfl, rfl, (chain_load (k := 1)).mpr l1,
    hT _ _ (meaningPlainRound_of hreads hptr hst), (chain_load (k := 2)).mpr l2,
    (chain_load (k := 3)).mpr l3, rfl, (loadHolds_mul_gen_pow rd alphas j 0 _).mpr la,
    word_gen.symm, rfl, rfl, word_gen.symm, rfl⟩

/-- The honest value `k < 74` of a grinding round's iteration, before its `grind_check`: the
parameters, the chain's cells and the cursor, the three scalars packed (`fsPackVals`), the capacity
of `S`, the tail run, the padding run, the permutation's run of `S'` and its lanes
(`challengeLanesVals`). -/
def grindAt (x N chain cursor tabs alphas fs claim : E) (r : E × E × E) (S S' : KeccakState) :
    ℕ → E
  | 0 => x
  | 1 => N
  | 2 => chain
  | 3 => cursor
  | 4 => tabs
  | 5 => alphas
  | 6 => x * x
  | 7 => chain * (x * x)
  | 8 => fs
  | 9 => x * x
  | 10 => x * x * x
  | 11 => cursor * (x * x * x)
  | 12 => claim
  | 13 => r.1
  | 14 => fsPackVals r.1 dsObserve 0
  | 15 => fsPackVals r.1 dsObserve 1
  | 16 => fsPackVals r.1 dsObserve 2
  | 17 => fsPackVals r.1 dsObserve 3
  | 18 => fsPackVals r.1 dsObserve 4
  | 19 => fsPackVals r.1 dsObserve 5
  | 20 => fsPackVals r.1 dsObserve 6
  | 21 => fsPackVals r.1 dsObserve 7
  | 22 => r.2.1
  | 23 => fsPackVals r.2.1 dsObserve 0
  | 24 => fsPackVals r.2.1 dsObserve 1
  | 25 => fsPackVals r.2.1 dsObserve 2
  | 26 => fsPackVals r.2.1 dsObserve 3
  | 27 => fsPackVals r.2.1 dsObserve 4
  | 28 => fsPackVals r.2.1 dsObserve 5
  | 29 => fsPackVals r.2.1 dsObserve 6
  | 30 => fsPackVals r.2.1 dsObserve 7
  | 31 => r.2.2
  | 32 => fsPackVals r.2.2 dsPowNonce 0
  | 33 => fsPackVals r.2.2 dsPowNonce 1
  | 34 => fsPackVals r.2.2 dsPowNonce 2
  | 35 => fsPackVals r.2.2 dsPowNonce 3
  | 36 => fsPackVals r.2.2 dsPowNonce 4
  | 37 => fsPackVals r.2.2 dsPowNonce 5
  | 38 => fsPackVals r.2.2 dsPowNonce 6
  | 39 => fsPackVals r.2.2 dsPowNonce 7
  | 40 => cellsOfState S false 8
  | 41 => cellsOfState S false 9
  | 42 => cellsOfState S false 10
  | 43 => cellsOfState S false 11
  | 44 => cellsOfState S false 12
  | 45 => (Keccak.scalarCells r.2.2 dsPowNonce).1
  | 46 => (Keccak.scalarCells r.2.2 dsPowNonce).2
  | 47 => 0
  | 48 => 0
  | 49 => keccakPadValue
  | 50 => 0
  | 51 => 0
  | 52 => 0
  | 53 => 0
  | 54 => cellsOfState S' false 0
  | 55 => cellsOfState S' false 1
  | 56 => cellsOfState S' false 2
  | 57 => cellsOfState S' false 3
  | 58 => cellsOfState S' false 4
  | 59 => cellsOfState S' false 5
  | 60 => cellsOfState S' false 6
  | 61 => cellsOfState S' false 7
  | 62 => cellsOfState S' false 8
  | 63 => cellsOfState S' false 9
  | 64 => cellsOfState S' false 10
  | 65 => cellsOfState S' false 11
  | 66 => cellsOfState S' false 12
  | 67 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 0
  | 68 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 1
  | 69 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 2
  | 70 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 3
  | 71 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 4
  | 72 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 5
  | 73 => challengeLanesVals (cellsOfState S' false 0) (cellsOfState S' false 1) 6
  | _ => 0

/-- The honest values of a grinding round's tail, from the value after its `grind_check`: the
folded claim's terms, the next pointer, the challenge's address and the loop's step. -/
def grindTailVals (x N alphas claim : E) (r : E × E × E) (c fs' : E) : List E :=
  [1, 1 + c, (1 + c) * r.2.1, claim + (1 + c) * r.2.1, c * (claim + (1 + c) * r.2.1),
    r.1 + c * (claim + (1 + c) * r.2.1), fs', alphas * x, gen, x * gen, x * gen + N, gen, x * gen]

/-- **The honest valuation of a grinding round's iteration**: `grindAt`, the grind's own values
(`gcVals` on the permutation's proof-of-work lane), then `grindTailVals`. -/
noncomputable def grindVal (rd : Reader) (bits : ℕ) (x N chain cursor tabs alphas fs claim : E)
    (r : E × E × E) (S S' : KeccakState) (fs' : E) : Val :=
  setl (setv (fun v ↦ grindAt x N chain cursor tabs alphas fs claim r S S' v.idx) 74
      (gcLen bits - 2) (fun i ↦ gcVals rd bits (powLane S') tabs (i + 2)))
    (grindEnd bits) (grindTailVals x N alphas claim r (challengeOf S') fs')

section GrindVal

variable {bits : ℕ} {x N chain cursor tabs alphas fs claim : E} {r : E × E × E}
  {S S' : KeccakState} {fs' : E}

theorem grindVal_low {k : ℕ} (hk : k < 74) :
    grindVal rd bits x N chain cursor tabs alphas fs claim r S S' fs' (.n k) =
      grindAt x N chain cursor tabs alphas fs claim r S S' k := by
  unfold grindVal setl
  rw [set_n_lt (by unfold grindEnd gcLen; omega), set_n_lt hk]

theorem grindVal_gc {k : ℕ} (h2 : 2 ≤ k) (hk : k < gcLen bits) :
    grindVal rd bits x N chain cursor tabs alphas fs claim r S S' fs' (.n (74 + k - 2)) =
      gcVals rd bits (powLane S') tabs k := by
  unfold grindVal setl
  rw [set_n_lt (by unfold grindEnd; omega), set_n_in (by omega) (by omega),
    show 74 + k - 2 - 74 + 2 = k by omega]

theorem grindVal_tail {i : ℕ} (hi : i < 13) :
    grindVal rd bits x N chain cursor tabs alphas fs claim r S S' fs' (.n (grindEnd bits + i)) =
      (grindTailVals x N alphas claim r (challengeOf S') fs').getD i 0 := by
  have hlen : (grindTailVals x N alphas claim r (challengeOf S') fs').length = 13 := rfl
  unfold grindVal setl
  rw [set_n_in (Nat.le_add_right _ _) (by rw [hlen]; omega), Nat.add_sub_cancel_left]

end GrindVal

/-- **The iteration at a grind of `bits` holds on an honest memory**, of the honest valuation: the
window table at `tabs`, the memory defined below `2^κ`, `11 ≤ κ`. -/
theorem grindLoop_iter {κ : ℕ} (hκ : 11 ≤ κ) (hlow : LowDef κ rd) {bits : ℕ}
    (hb : bits ∈ grindBitsDeployed) (hb0 : bits ≠ 0) {chain cursor alphas tabs N : E}
    (ht : WinTabs rd tabs) {j : ℕ} {fs claim : E} {S S' : KeccakState} {r : E × E × E}
    {c fs' : E} (h : RoundHeld bits rd chain cursor alphas j fs claim S r c S' fs') :
    ∃ σ : Val, (osParams 6).map σ = gen ^ j :: N :: [chain, cursor, tabs, alphas] ∧
      AllOk C rd σ (grindLoopA bits) ∧ σ (.n (grindEnd bits + 10)) = gen ^ j * gen + N ∧
      [σ (.n (grindEnd bits + 12)), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        gen ^ j * gen :: N :: [chain, cursor, tabs, alphas] := by
  obtain ⟨l0, l1, hptr, hstep, hreads, la, l2, l3, hst⟩ := h
  -- The round's proof of work passes, and its state and challenge are the nonce's permutation's.
  have hok : ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).GrindOk bits r.2.2 := by
    unfold foldStep at hstep
    rw [ite_eq_right hb0] at hstep
    split at hstep
    · rename_i h
      exact h
    · cases hstep
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((foldStep_grind hb0 S hok).symm.trans hstep))
  set S' := ((⟨S, []⟩ : Fs).absorbAll [r.1, r.2.1] dsObserve).nonceState r.2.2 with hS'
  rw [show roundLen bits = 3 from ite_eq_right hb0, show roundWords bits r = [r.1, r.2.1, r.2.2]
    from ite_eq_right hb0, show 3 * j = j + j + j by ring, pow_add, pow_add] at hreads
  set σ := grindVal rd bits (gen ^ j) N chain cursor tabs alphas fs claim r S S' fs' with hσ
  have L : ∀ k, k < 74 → σ (.n k) =
      grindAt (gen ^ j) N chain cursor tabs alphas fs claim r S S' k :=
    fun k hk ↦ grindVal_low hk
  have T : ∀ i, i < 13 → σ (.n (grindEnd bits + i)) =
      (grindTailVals (gen ^ j) N alphas claim r (challengeOf S') fs').getD i 0 :=
    fun i hi ↦ grindVal_tail hi
  -- The three scalars, packed.
  have p13 : FsPackOk σ (.n 13) 14 dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [L (14 + i) (by omega), L 13 (by omega)]
    interval_cases i <;> rfl
  have p22 : FsPackOk σ (.n 22) 23 dsObserve := fsPackOk_of_vals fun i hi ↦ by
    rw [L (23 + i) (by omega), L 22 (by omega)]
    interval_cases i <;> rfl
  have p31 : FsPackOk σ (.n 31) 32 dsPowNonce := fsPackOk_of_vals fun i hi ↦ by
    rw [L (32 + i) (by omega), L 31 (by omega)]
    interval_cases i <;> rfl
  -- The permutation: the rate of the three scalars and the capacity of `S`.
  have hins : (([.n 19, .n 21, .n 28, .n 30, .n 45, .n 46, .n 47, .n 48] : List V) ++
      vRun 40 5).map σ =
      rateOf [(r.1, dsObserve), (r.2.1, dsObserve), (r.2.2, dsPowNonce)] ++ capOf S := by
    rw [rateOf_eq_cells _ (by simp)]
    show [σ (.n 19), σ (.n 21), σ (.n 28), σ (.n 30), σ (.n 45), σ (.n 46), σ (.n 47),
        σ (.n 48), σ (.n 40), σ (.n 41), σ (.n 42), σ (.n 43), σ (.n 44)] =
      [(Keccak.scalarCells r.1 dsObserve).1, (Keccak.scalarCells r.1 dsObserve).2,
        (Keccak.scalarCells r.2.1 dsObserve).1, (Keccak.scalarCells r.2.1 dsObserve).2,
        (Keccak.scalarCells r.2.2 dsPowNonce).1, (Keccak.scalarCells r.2.2 dsPowNonce).2, 0, 0,
        cellsOfState S false 8, cellsOfState S false 9, cellsOfState S false 10,
        cellsOfState S false 11, cellsOfState S false 12]
    rw [L 19 (by omega), L 21 (by omega), L 28 (by omega), L 30 (by omega), L 45 (by omega),
      L 46 (by omega), L 47 (by omega), L 48 (by omega), L 40 (by omega), L 41 (by omega),
      L 42 (by omega), L 43 (by omega), L 44 (by omega)]
    rfl
  have hrun : RunOf σ (vRun 54 13) S' := fun k hk ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
      getElem_vRun, L (54 + k) (by omega)]
    interval_cases k <;> rfl
  have hkeccak : (Atom.keccak ((([.n 19, .n 21, .n 28, .n 30, .n 45, .n 46, .n 47, .n 48] :
      List V) ++ vRun 40 5) ++ zeroSlots 50) (vRun 54 13) fsFlags).Holds rd σ := by
    refine (holds_keccak_permA (by simp) (by simp) ⟨by rw [L 50 (by omega)]; rfl,
      by rw [L 51 (by omega)]; rfl⟩).mpr ⟨fun k ↦ ?_, fun c ↦ ?_⟩
    · have e : ([.n 19, .n 21, .n 28, .n 30, .n 45, .n 46, .n 47, .n 48] ++ vRun 40 5 :
          List V)[k.val]'(by simp) = ([.n 19, .n 21, .n 28, .n 30, .n 45, .n 46, .n 47,
          .n 48, .n 40, .n 41, .n 42, .n 43, .n 44] : List V)[k.val]'(by simp) := rfl
      rw [e]
      obtain ⟨k, hk'⟩ := k
      interval_cases k <;> (simp only [List.getElem_cons_zero, List.getElem_cons_succ]) <;>
        (rw [L _ (by omega)]) <;> rfl
    · rw [hins, permOf_carried, ← nonceState_two]
      have := hrun c.val c.isLt
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
        at this
  have hcl : ChallengeLanesOk σ (.n 54) (.n 55) 67 := challengeLanesOk_of_vals
    (by rw [L 55 (by omega)]; rfl) fun i hi ↦ by
      rw [L (67 + i) (by omega), L 54 (by omega), L 55 (by omega)]
      interval_cases i <;> rfl
  obtain ⟨h73, h70⟩ := challengeLanesT_values hcl (Tables.runOf_cells01 hrun).1
    (Tables.runOf_cells01 hrun).2
  -- The grind's expansion at its honest values.
  have h4 : σ (.n 4) = tabs := by rw [L 4 (by omega)]; rfl
  have hgc : ∀ {next : Prop}, next →
      Stmt.HoldsList C rd σ (gcInlineT bits 74 (.n 70) (.n 4)) next (fun _ ↦ True) :=
    fun hn ↦ gcInline_complete_of (gcRc_of_lowDef hκ hlow) hb (by rw [h4]; exact ht)
      (by rw [show σ (.n 70) = _ from h70]; exact powLane_isInK _)
      (by rw [show σ (.n 70) = _ from h70]; exact (grindOk_iff r.2.2).mp hok)
      (fun k h2 hk ↦ by
        rw [show σ (.n 70) = _ from h70, h4]
        exact grindVal_gc h2 hk) hn
  have h0 : σ (.n 0) = gen ^ j := by rw [L 0 (by omega)]; rfl
  have h1 : σ (.n 1) = N := by rw [L 1 (by omega)]; rfl
  have h2 : σ (.n 2) = chain := by rw [L 2 (by omega)]; rfl
  have h3 : σ (.n 3) = cursor := by rw [L 3 (by omega)]; rfl
  have h5 : σ (.n 5) = alphas := by rw [L 5 (by omega)]; rfl
  have h7 : σ (.n 7) = chain * (gen ^ j * gen ^ j) := by rw [L 7 (by omega)]; rfl
  have h8 : σ (.n 8) = fs := by rw [L 8 (by omega)]; rfl
  have h11 : σ (.n 11) = cursor * (gen ^ j * gen ^ j * gen ^ j) := by rw [L 11 (by omega)]; rfl
  have h12 : σ (.n 12) = claim := by rw [L 12 (by omega)]; rfl
  have h13 : σ (.n 13) = r.1 := by rw [L 13 (by omega)]; rfl
  have h22 : σ (.n 22) = r.2.1 := by rw [L 22 (by omega)]; rfl
  have h31 : σ (.n 31) = r.2.2 := by rw [L 31 (by omega)]; rfl
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · show [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] = _
    rw [h0, h1, h2, h3, h4, h5]
  · refine ((holdsList_flat _ (grindLoopA_flat bits) True (fun _ ↦ True)).mp ?_).1
    simp only [grindLoopA, holdsList_append]
    simp only [grindRoundHead, Stmt.HoldsList, Stmt.Holds, Atom.Holds]
    refine ⟨by rw [L 6 (by omega), h0]; rfl, by rw [h7, h2, L 6 (by omega)]; rfl,
      by rw [h7, h8]; exact (chain_load (k := 0)).mpr l0, by rw [L 9 (by omega), h0]; rfl,
      by rw [L 10 (by omega), L 9 (by omega), h0]; rfl,
      by rw [h11, h3, L 10 (by omega)]; rfl,
      by rw [h7, h12]; exact (chain_load (k := 1)).mpr l1, ?_⟩
    simp only [grindRoundFs, holdsList_append, holds_fsNextT, holds_fsNonceT, holds_stLoadT,
      holds_tail3T, holds_padRunT]
    refine ⟨⟨by rw [h11, h13]; exact hreads 0 (by simp), p13⟩,
      ⟨by rw [h11, h22]; exact hreads 1 (by simp), p22⟩,
      ⟨by rw [h11, h31]; exact hreads 2 (by simp), p31⟩, fun i hi ↦ ?_, ?_, ?_, ?_⟩
    · rw [h8, L (40 + i) (by omega)]
      have := hptr i hi
      interval_cases i <;> exact this
    · exact ⟨by rw [L 45 (by omega), L 37 (by omega)]; rfl,
        by rw [L 46 (by omega), L 39 (by omega)]; rfl, by rw [L 47 (by omega)]; rfl,
        by rw [L 48 (by omega)]; rfl⟩
    · exact ⟨by rw [L 49 (by omega)]; rfl, by rw [L 50 (by omega)]; rfl,
        by rw [L 51 (by omega)]; rfl, by rw [L 52 (by omega)]; rfl,
        by rw [L 53 (by omega)]; rfl⟩
    · simp only [permA, Stmt.HoldsList, Stmt.Holds]
      refine ⟨hkeccak, ?_⟩
      rw [holds_challengeLanesT]
      refine ⟨hcl, hgc ?_⟩
      simp only [grindRoundTail, addrT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true]
      have t0 := T 0 (by omega)
      have t1 := T 1 (by omega)
      have t2 := T 2 (by omega)
      have t3 := T 3 (by omega)
      have t4 := T 4 (by omega)
      have t5 := T 5 (by omega)
      have t6 := T 6 (by omega)
      have t7 := T 7 (by omega)
      have t8 := T 8 (by omega)
      have t9 := T 9 (by omega)
      have t10 := T 10 (by omega)
      have t11 := T 11 (by omega)
      have t12 := T 12 (by omega)
      rw [Nat.add_zero] at t0
      refine ⟨by rw [t0]; exact word_one.symm, by rw [t1, t0, show σ (.n 73) = _ from h73]; rfl,
        by rw [t2, t1, h22]; rfl, by rw [t3, h12, t2]; rfl,
        by rw [t4, show σ (.n 73) = _ from h73, t3]; rfl, by rw [t5, h13, t4]; rfl,
        ⟨by rw [t6]; exact hst.1, fun k hk w hw ↦ ?_⟩,
        by rw [h7, t6]; exact (chain_load (k := 2)).mpr l2,
        by rw [h7, t5]; exact (chain_load (k := 3)).mpr l3, by rw [t7, h5, h0]; rfl,
        by rw [t7, show σ (.n 73) = _ from h73]
           exact (loadHolds_mul_gen_pow rd alphas j 0 _).mpr la,
        by rw [t8]; exact word_gen.symm, by rw [t9, h0, t8]; rfl, by rw [t10, t9, h1]; rfl,
        by rw [t11]; exact word_gen.symm, by rw [t12, h0, t11]; rfl⟩
      rw [t6] at hw
      have hk13 : k < 13 := by simpa using hk
      have := hst.2 k hk13 w ⟨hst.1, hw⟩
      rw [this, getElem_vRun]
      have hr := hrun k hk13
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
        Option.getD_some, getElem_vRun, eq_comm] at hr
  · rw [T 10 (by omega)]
    rfl
  · rw [T 12 (by omega), h1, h2, h3, h4, h5]
    rfl

/-! ## The rounds in order -/

/-- **The honest memory of the rounds from round `j`**, the sponge's pointer `fs` naming `S` and
the claim `claim` in the chain's cells `2j`, `2j + 1`: each round's `RoundHeld`, in order, to the
chain's last two cells. -/
def RoundsHeld (bits : ℕ) (rd : Reader) (chain cursor alphas : E) :
    ℕ → List (E × E × E) → E → E → KeccakState → Prop
  | j, [], fs, claim, _ => LoadHolds rd chain (2 * j) fs ∧ LoadHolds rd chain (2 * j + 1) claim
  | j, r :: rest, fs, claim, S => ∃ c S' fs',
      RoundHeld bits rd chain cursor alphas j fs claim S r c S' fs' ∧
        RoundsHeld bits rd chain cursor alphas (j + 1) rest fs'
          (r.1 + c * (claim + (1 + c) * r.2.1)) S'

/-- The chain's first two cells of an honest memory. -/
theorem RoundsHeld.start {bits : ℕ} {chain cursor alphas : E} :
    ∀ {rounds : List (E × E × E)} {j : ℕ} {fs claim : E} {S : KeccakState},
      RoundsHeld bits rd chain cursor alphas j rounds fs claim S →
      LoadHolds rd chain (2 * j) fs ∧ LoadHolds rd chain (2 * j + 1) claim
  | [], _, _, _, _, h => h
  | _ :: _, _, _, _, _, ⟨_, _, _, h, _⟩ => ⟨h.1, h.2.1⟩

/-- Every round of an honest memory holds its own. -/
theorem RoundsHeld.round {bits : ℕ} {chain cursor alphas : E} :
    ∀ {rounds : List (E × E × E)} {j : ℕ} {fs claim : E} {S : KeccakState},
      RoundsHeld bits rd chain cursor alphas j rounds fs claim S → ∀ i < rounds.length,
      ∃ fs claim S r c S' fs', RoundHeld bits rd chain cursor alphas (j + i) fs claim S r c S' fs'
  | [], _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, _, _, _, ⟨_, _, _, h, _⟩, 0, _ => ⟨_, _, _, _, _, _, _, h⟩
  | _ :: rest, j, _, _, _, ⟨_, _, _, _, h⟩, i + 1, hi => by
    obtain ⟨fs, claim, S, r, c, S', fs', hr⟩ :=
      RoundsHeld.round h i (by simpa using hi)
    exact ⟨fs, claim, S, r, c, S', fs', by rwa [show j + (i + 1) = j + 1 + i by ring]⟩

/-- An honest memory runs the rounds: `foldRun` returns, and the chain's last two cells hold a
pointer and the claim it returns. -/
theorem RoundsHeld.run {bits : ℕ} {chain cursor alphas : E} :
    ∀ {rounds : List (E × E × E)} {j : ℕ} {fs claim : E} {S : KeccakState},
      RoundsHeld bits rd chain cursor alphas j rounds fs claim S →
      ∃ out p, foldRun bits rounds S claim = some out ∧
        LoadHolds rd chain (2 * (j + rounds.length)) p ∧
        LoadHolds rd chain (2 * (j + rounds.length) + 1) out.2.1
  | [], _, fs, claim, S, h => ⟨([], claim, S), fs, rfl, h.1, h.2⟩
  | r :: rest, j, _, _, _, ⟨c, S', _, hr, h⟩ => by
    obtain ⟨out, p, hrun, hp, hc⟩ := RoundsHeld.run h
    refine ⟨_, p, foldRun_cons hr.2.2.2.1 hrun, ?_, ?_⟩
    · rwa [List.length_cons, show j + (rest.length + 1) = j + 1 + rest.length by ring]
    · rwa [List.length_cons, show j + (rest.length + 1) = j + 1 + rest.length by ring]

/-! ## The function -/

/-- A specialization whose two bodies are the templates, completely. -/
theorem foldRounds_complete_of {κ : ℕ} (hκ : 11 ≤ κ) (hlow : LowDef κ rd)
    {e : ℕ × FnId × FnId} (he : FoldRoundsIs e) (hb : e.1 = 0 ∨ e.1 ∈ grindBitsDeployed)
    {fs0 cur claim alphas tabs chain p : E} {S : KeccakState} {rounds : List (E × E × E)}
    {out : List E × E × KeccakState} (ht : e.1 ≠ 0 → WinTabs rd tabs)
    (hheld : RoundsHeld e.1 rd chain cur alphas 0 rounds fs0 claim S)
    (hrun : foldRun e.1 rounds S claim = some out)
    (hp : LoadHolds rd chain (2 * rounds.length) p)
    (hc : LoadHolds rd chain (2 * rounds.length + 1) out.2.1) :
    coreProgram.Rel rd e.2.1 [fs0, cur, claim, alphas, tabs, gen ^ rounds.length]
      [p, cur * gen ^ (roundLen e.1 * rounds.length), out.2.1] := by
  obtain ⟨bits, name, loop⟩ := e
  obtain ⟨⟨fn, hfind, hps, hbody⟩, ⟨lfn, hlfind, hlps, hlbody⟩⟩ := he
  dsimp only at hbody hlbody hb ht hheld hrun ⊢
  obtain ⟨l0, l1⟩ := hheld.start
  -- The loop behind its guard: nothing at no round, else every iteration on its honest memory.
  have hloop : IsInK ((1 : E) + gen ^ rounds.length) ∧ ((1 : E) + gen ^ rounds.length ≠ 0 →
      coreProgram.Rel rd loop (1 :: gen ^ rounds.length :: [chain, cur, tabs, alphas]) []) := by
    rcases Nat.eq_zero_or_pos rounds.length with h0 | hn0
    · rw [h0, pow_zero]
      exact ⟨isInK_add (by simpa using gen_pow_isInK 0) (by simpa using gen_pow_isInK 0),
        fun h ↦ absurd (CharTwo.add_self_eq_zero (1 : E)) h⟩
    · by_cases hb0 : bits = 0
      · rw [foldLoopBody, ite_eq_left hb0, plainLoopBody] at hlbody
        subst hb0
        refine loop_complete hlfind plainLoopA_flat hlbody hn0 rfl fun j hj ↦ ?_
        obtain ⟨_, _, _, _, _, _, _, hr⟩ := hheld.round j hj
        rw [Nat.zero_add] at hr
        rw [hlps]
        exact plainLoop_iter (fun a r hm ↦ (plain_round_holds rd a r).mpr hm) hr
      · rw [foldLoopBody, ite_eq_right hb0, grindLoopBody] at hlbody
        refine loop_complete hlfind (grindLoopA_flat bits) hlbody hn0 rfl fun j hj ↦ ?_
        obtain ⟨_, _, _, _, _, _, _, hr⟩ := hheld.round j hj
        rw [Nat.zero_add] at hr
        rw [hlps]
        exact grindLoop_iter hκ hlow (hb.resolve_left hb0) hb0 (ht hb0) hr
  rw [rel_iff_fnSem hfind]
  unfold Fn.Sem
  rw [hps, hbody, foldRoundsBody]
  by_cases hb0 : bits = 0
  · rw [ite_eq_left hb0, show roundLen bits = 2 from ite_eq_left hb0, two_mul, pow_add]
    refine ⟨Val.ofArgs [fs0, cur, claim, alphas, tabs, gen ^ rounds.length, gen,
      gen ^ rounds.length * gen, gen ^ rounds.length * gen * (gen ^ rounds.length * gen), chain,
      1, 1 + gen ^ rounds.length, 1, gen ^ rounds.length * gen ^ rounds.length,
      chain * (gen ^ rounds.length * gen ^ rounds.length),
      gen ^ rounds.length * gen ^ rounds.length,
      cur * (gen ^ rounds.length * gen ^ rounds.length), p,
      cur * (gen ^ rounds.length * gen ^ rounds.length), out.2.1], rfl, ?_⟩
    simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil, true_and]
    exact ⟨word_gen.symm, rfl, rfl, l0, l1, word_one.symm, rfl, word_one.symm, hloop.1,
      hloop.2, rfl, rfl, rfl, rfl, (chain_load (k := 0)).mpr hp, rfl,
      (chain_load (k := 1)).mpr hc, rfl⟩
  · rw [ite_eq_right hb0, show roundLen bits = 3 from ite_eq_right hb0,
      show 3 * rounds.length = rounds.length + rounds.length + rounds.length by ring, pow_add,
      pow_add]
    refine ⟨Val.ofArgs [fs0, cur, claim, alphas, tabs, gen ^ rounds.length, gen,
      gen ^ rounds.length * gen, gen ^ rounds.length * gen * (gen ^ rounds.length * gen), chain,
      1, 1 + gen ^ rounds.length, 1, gen ^ rounds.length * gen ^ rounds.length,
      chain * (gen ^ rounds.length * gen ^ rounds.length),
      gen ^ rounds.length * gen ^ rounds.length,
      gen ^ rounds.length * gen ^ rounds.length * gen ^ rounds.length,
      cur * (gen ^ rounds.length * gen ^ rounds.length * gen ^ rounds.length), p,
      cur * (gen ^ rounds.length * gen ^ rounds.length * gen ^ rounds.length), out.2.1], rfl, ?_⟩
    simp only [holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
      List.map_nil, true_and]
    exact ⟨word_gen.symm, rfl, rfl, l0, l1, word_one.symm, rfl, word_one.symm, hloop.1,
      hloop.2, rfl, rfl, rfl, rfl, rfl, (chain_load (k := 0)).mpr hp, rfl,
      (chain_load (k := 1)).mpr hc, rfl⟩

/-- **`pcs_fold_rounds` is complete**, at every specialization: on a memory defined below `2^κ`,
`11 ≤ κ`, holding the rounds' honest words, chain and states (`RoundsHeld`) and, when the level
grinds, the window table, the function's relation at `g^n` returns the chain's last pointer, the
cursor past the rounds' words and the claim `foldRun` returns. -/
theorem pcs_fold_rounds_complete : ∀ e ∈ foldRoundsTable, ∀ {κ : ℕ}, 11 ≤ κ → ∀ (rd : Reader),
    LowDef κ rd → ∀ {fs0 cur claim alphas tabs chain : E} {S : KeccakState}
      {rounds : List (E × E × E)}, (e.1 ≠ 0 → WinTabs rd tabs) →
      RoundsHeld e.1 rd chain cur alphas 0 rounds fs0 claim S →
      ∃ out p, foldRun e.1 rounds S claim = some out ∧
        LoadHolds rd chain (2 * rounds.length) p ∧
        coreProgram.Rel rd e.2.1 [fs0, cur, claim, alphas, tabs, gen ^ rounds.length]
          [p, cur * gen ^ (roundLen e.1 * rounds.length), out.2.1] := by
  intro e he κ hκ rd hlow fs0 cur claim alphas tabs chain S rounds ht hheld
  obtain ⟨out, p, hrun, hp, hc⟩ := hheld.run
  rw [Nat.zero_add] at hp hc
  exact ⟨out, p, hrun, hp, foldRounds_complete_of hκ hlow (foldRoundsTable_ok e he)
    (foldRoundsTable_bits e he) ht hheld hrun hp hc⟩

end
end LeanVM.Guest.B1.Pcs
