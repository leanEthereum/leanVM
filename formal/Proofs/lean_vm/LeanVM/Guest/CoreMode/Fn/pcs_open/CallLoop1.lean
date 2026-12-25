/-
  LeanVM.Guest.CoreMode.Fn.pcs_open.CallLoop1

  The entry set of `pcs_open`'s loop over the glued weights, written before `pcs_open` enters it
  (`CoreMode.SemF.call`).
-/

module

public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeDefs
public import LeanVM.Guest.B1.Pcs.OpenBody
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.pcs_open.Line
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Site
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.CoreMode.Fn.pcs_path.Sem
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_open»
import Mathlib.Tactic.Ring

/-!
# `pcs_open`: what `pcs_open_loop1` reads is written before its call

`pcs_open_loop1` at the counter `g^0` and the bound `last = g^(levels - 1)` needs `pcs_glued`'s
entry set at each level `k < levels - 1` (`gluedLoopPre`): the cells behind level `k`'s record, and
the coordinates `PCS_FOLD_0 + PCS_FOLD·k ≤ i < n` at `pt` and at `pt1`, `n` the opening's size.
Before the call:

* level `0`'s record's cells are in `pcs_level__L1_L6`'s return set, a later level's in
  `pcs_open_loop0`'s, the loop entered as `last` is not `g`;
* `pt[i]`, `i < 1 + PCS_FOLD·(levels - 1)`, is a challenge of the level `(i - 1) / PCS_FOLD`, in
  `pcs_open_loop0`'s return set; a later one is in the run `pcs_final` guarantees at return
  (`hfinal`, a run of the callee's static contract), its count `PCS_FOLD` and the final polynomial's
  variables (`shape[SH_YR]`);
* `pt1[i]`, `i < n`, is in the run `plus_one_run__L{n}` guarantees at return, the arm of the
  dispatch on `nsel` (`hplus`, a run of the callee's static contract).

The counts are the shape record's (`SizeAt`), whose levels and variables add up to `n` (`ladder`).
`open_call_loop1`: the field's part at `pcs_open_loop1`, where the record of a size `n` lies at
`shape`.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_open

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.EndExec LeanPcs
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.CoreMode.Own.opening_queries (prefix_of_mem callS_mem_walk)
open LeanVM.Guest.CoreMode.Own.pcs_path (dispatch_idx_walk)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `pcs_open`'s values the obligation names: `last` is `oLast`, the word `shape[SH_MID]` it is made
from `oMid`, `shape[SH_YR]` `oYr`; `levels` is computed at each of its three uses. -/
abbrev oNsel : V := .n (val% «pcs_open» "nsel")
abbrev oTabs : V := .n (val% «pcs_open» "tabs")
abbrev oShape : V := .n (val% «pcs_open» "shape")
abbrev oPt : V := .n (val% «pcs_open» "pt")
abbrev oPt1 : V := .n (val% «pcs_open» "pt1")
abbrev oChain : V := .n (val% «pcs_open» "chain")
abbrev oMid : V := .n (val% «pcs_open» "s21#0")
abbrev oLast : V := .n (val% «pcs_open» "final[0]")
abbrev oLevels : V := .n (val% «pcs_open» "levels")
abbrev oLevelsCond0 : V := .n (val% «pcs_open» "levels_cond~0")
abbrev oLevelsCond : V := .n (val% «pcs_open» "levels_cond")
abbrev oXl : V := .n (val% «pcs_open» "xl")
abbrev oLevels2 : V := .n (val% «pcs_open» "levels@2")
abbrev oFinalRec : V := .n (val% «pcs_open» "final_rec")
abbrev oFinalShape : V := .n (val% «pcs_open» "final_shape")
abbrev oFinalPt : V := .n (val% «pcs_open» "final_pt")
abbrev oYr : V := .n (val% «pcs_open» "claim~20")
abbrev oClaim : V := .n (val% «pcs_open» "claim")
abbrev oYrAtTail : V := .n (val% «pcs_open» "yr_at_tail")
abbrev oPlussed : V := .n (val% «pcs_open» "plussed")
abbrev oGluedCond : V := .n (val% «pcs_open» "glued_cond")
abbrev oXl2 : V := .n (val% «pcs_open» "xl@2")
abbrev oLevels3 : V := .n (val% «pcs_open» "levels@3")

/-- The values `pcs_open` calls its loop over the glued weights on. -/
abbrev gluedArgs : List ℕ :=
  [val% «pcs_open» "xl@2", val% «pcs_open» "final[0]", val% «pcs_open» "chain",
    val% «pcs_open» "levels@3", val% «pcs_open» "pt", val% «pcs_open» "pt1",
    val% «pcs_open» "acc"]

/-- Those of its loop over the levels. -/
abbrev levelsArgs : List ℕ :=
  [val% «pcs_open» "xl", val% «pcs_open» "final[0]", val% «pcs_open» "chain",
    val% «pcs_open» "levels@2", val% «pcs_open» "pt", val% «pcs_open» "tabs"]

/-- Those of the final level, and its returns. -/
abbrev finalArgs : List ℕ :=
  [val% «pcs_open» "final_rec", val% «pcs_open» "final_shape", val% «pcs_open» "final_pt",
    val% «pcs_open» "tabs", val% «pcs_open» "claim~20"]
abbrev finalRets : List ℕ := [val% «pcs_open» "claim", val% «pcs_open» "yr_at_tail"]

/-- Those of `plus_one_run`, and its return. -/
abbrev plusArgs : List ℕ := [val% «pcs_open» "pt1", val% «pcs_open» "pt"]
abbrev plusRets : List ℕ := [val% «pcs_open» "plussed"]

/-- `pcs_open`'s call of its loop over the glued weights. -/
def loop1If : Stmt → Bool :=
  isIf (val% «pcs_open» "glued_cond") fn_idx% «pcs_open_loop1» gluedArgs

/-- **The run `plus_one_run__L{n}` guarantees at return**: the `n` words at its first slot, `out`.
-/
def plusOneRun (n : ℕ) : CRun := ⟨⟨[(0, 1)], 0⟩, 1, .num 0, .num n⟩

/-- **The run `pcs_final` guarantees at return**: the words at its slot `2`, `pt`, `PCS_FOLD + 1`
more than the exponent of its slot `4`, `yrsel`. -/
def finalRun : CRun := ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .mono ⟨[(4, 1)], pcsFold + 1⟩⟩

end

public section

theorem loop1If_sound (s : Stmt) (h : loop1If s = true) :
    s = .callIf oGluedCond fn_idx% «pcs_open_loop1» (gluedArgs.map V.n) := isIf_sound h

/-- **What the kernel reads off `pcs_open`'s body**: its call of `pcs_open_loop1`, the only one,
after statements free of `ret`, among them level `0`'s call, the levels' loop's, the final level's
and the dispatch of `plus_one_run`; the loops' counters and bounds, `levels = shape·g^PCS_HEAD`,
`last = shape[SH_MID]·g`, the final level's place `pt·g·last^PCS_FOLD` and its
`yrsel = shape[SH_YR]`. -/
theorem open_scan :
    openBody.any loop1If = true ∧ (before loop1If openBody).all Memory.Stmt.noRet = true ∧
    Res.sitesB (fun f _ _ ↦ f != fn_idx% «pcs_open_loop1») (before loop1If openBody) = true ∧
    Res.sitesB
    (fun f args _ ↦ f != fn_idx% «pcs_open_loop1» || vsB args gluedArgs)
      openBody = true ∧
    (before loop1If openBody).any (isCall fn_idx% «pcs_level__L1_L6»
      [val% «pcs_open» "chain", val% «pcs_open» "levels", val% «pcs_open» "pt",
        val% «pcs_open» "tabs"] []) = true ∧
    (before loop1If openBody).any
      (isIf (val% «pcs_open» "levels_cond") fn_idx% «pcs_open_loop0» levelsArgs) = true ∧
    (before loop1If openBody).any
    (isCall fn_idx% «pcs_final» finalArgs finalRets) = true ∧
    (before loop1If openBody).any
      (isDisp (val% «pcs_open» "nsel") plusOneArms plusArgs plusRets) = true ∧
    constIs (Res.topAtoms openBody) oXl2 0 = true ∧
    constIs (Res.topAtoms openBody) oXl 1 = true ∧
    constIs (Res.topAtoms openBody) oLevelsCond0 1 = true ∧
    (Res.topAtoms openBody).any (Digest.isAddAt oLevelsCond oLevelsCond0 oLast) = true ∧
    prodIs (Res.topAtoms openBody) oLevels3 oShape oShape 0 pcsHead = true ∧
    prodIs (Res.topAtoms openBody) oLevels oShape oShape 0 pcsHead = true ∧
    prodIs (Res.topAtoms openBody) oLevels2 oShape oShape 0 pcsHead = true ∧
    loadIs (Res.topAtoms openBody) oMid oShape shMid = true ∧
    prodIs (Res.topAtoms openBody) oLast oMid oMid 0 1 = true ∧
    prodIs (Res.topAtoms openBody) oFinalPt oPt oMid pcsFold (1 + pcsFold) = true ∧
    loadIs (Res.topAtoms openBody) oYr oShape shYr = true := by
  decide +kernel

/-- **The shape's counts add up**: at a size the guest opens, the levels, the final polynomial's
variables, and the variables a level leaves. -/
theorem ladder {n : ℕ} (h16 : pcsMinVars ≤ n) (h32 : n ≤ pcsMaxVars) :
    n ≤ 32 ∧ 16 ≤ n ∧ 2 ≤ levelCount n ∧ levelCount n ≤ 6 ∧ 1 ≤ residualVars n ∧
        residualVars n ≤ 5 ∧
      6 + 5 * (levelCount n - 1) + residualVars n = n ∧
      ∀ k, k + 1 < levelCount n → levelVars n k + (6 + 5 * k) = n := by
  have h16' : 16 ≤ n := h16
  have h32' : n ≤ 32 := h32
  unfold levelCount residualVars levelVars
  exact ⟨h32', h16', by omega, by omega, by omega, by omega, by omega, fun k hk ↦ by omega⟩

/-- A cell of `plus_one_run`'s run, at its slots' words. -/
theorem plusOneRun_set {ws : List E} {n i : ℕ} (hn : n < capE) (hi : i < n) :
    (plusOneRun n).Set (slotW ws) ((slotW ws 0).limb 0 * addressOfIndex i) := by
  refine ⟨0, n, i, ?_, ?_, Nat.zero_le _, hi, ?_⟩
  · show rep ((1 : E) * ofK (addressOfIndex 0)) = some 0
    rw [one_mul]
    exact rep_of (by decide)
  · show rep ((1 : E) * ofK (addressOfIndex n)) = some n
    rw [one_mul]
    exact rep_of hn
  · show _ = (slotW ws 0 ^ 1 * 1 * ofK (addressOfIndex 0) * ofK (addressOfIndex (1 * i))).limb 0
    rw [pow_one, mul_one, show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, Nat.one_mul,
      limb0_mul_ofK]

/-- A cell of `pcs_final`'s run, at its slots' words, where `yrsel` is `g^yr`. -/
theorem finalRun_set {ws : List E} {yr i : ℕ} (h4 : slotW ws 4 = gen ^ yr) (hyr : yr < 2 ^ 32)
    (hi : i < yr + (pcsFold + 1)) :
    finalRun.Set (slotW ws) ((slotW ws 2).limb 0 * addressOfIndex i) := by
  have hv : (⟨[(4, 1)], pcsFold + 1⟩ : CCell).valW (slotW ws) =
      ofK (addressOfIndex (yr + (pcsFold + 1))) := by
    simp only [CCell.valW, prodW, pow_one, mul_one]
    rw [h4, ← Value.gen_pow_eq_ofK (pcsFold + 1), ← pow_add, ← Value.gen_pow_eq_ofK]
  refine ⟨0, yr + (pcsFold + 1), i, ?_, ?_, Nat.zero_le _, hi, ?_⟩
  · show rep ((1 : E) * ofK (addressOfIndex 0)) = some 0
    rw [one_mul]
    exact rep_of (by decide)
  · show rep ((⟨[(4, 1)], pcsFold + 1⟩ : CCell).valW (slotW ws)) = some (yr + (pcsFold + 1))
    rw [hv]
    exact rep_of (by have h5 : pcsFold = 5 := rfl; unfold capE; omega)
  · show _ = (slotW ws 2 ^ 1 * 1 * ofK (addressOfIndex 0) * ofK (addressOfIndex (1 * i))).limb 0
    rw [pow_one, mul_one, show addressOfIndex 0 = 1 from pow_zero _, ofK_one, mul_one, Nat.one_mul,
      limb0_mul_ofK]

/-- **The loop's entry set on a path of `pcs_open`'s template**, where the shape record of a size
`n` lies at `shape` and `nsel = g^(n - PCS_MIN_VARIABLES)`: each of its cells is in the return set
of level `0` or of the levels' loop, or in the final level's run or `plus_one_run`'s. -/
theorem call_loop1_of {rd : Reader} {Cf : CFun} {σ : Val} (hbody : Cf.fn.body = openBody)
    {S1 SL : SemC}
    (hlevel : Cf.sm fn_idx% «pcs_level__L1_L6» = some S1) (hpost1 : S1.post = levelPost 0)
    (hloop : Cf.sm fn_idx% «pcs_open_loop0» = some SL) (hpostL : SL.post = levelLoopPost)
    (hfinal : finalRun ∈ (Cf.sigOf fn_idx% «pcs_final»).postR)
    (hplus : ∀ a (h : a < plusOneArms.length), plusOneRun (pcsMinVars + a) ∈
        (Cf.sigOf plusOneArms[a]).postR)
    {n : ℕ} (hsize : SizeAt rd (σ oShape) n) (hnsel : σ oNsel = gen ^ (n - pcsMinVars))
    {pre es : List Ev} {args rets vs : List V}
    (hw : walk σ Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «pcs_open_loop1» args rets :: es) vs)
    (hh : ∀ e ∈ pre ++ Ev.call fn_idx% «pcs_open_loop1» args rets :: es, e.Holds rd σ) {y : K}
    (hy : gluedLoopPre rd (args.map σ) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y := by
  obtain ⟨hany, hnr, hsP, hsA, hc1, hif0, hcF, hdp, cXl2, cXl, cLevelsCond0, aLevelsCond, pLevels3,
      pLevels, pLevels2, lMid, pLast, pFinalPt, lYr⟩ :=
    open_scan
  have h5 : pcsFold = 5 := rfl
  have h6 : pcsFold0 = 6 := rfl
  rw [hbody] at hw
  have hat := atoms_hold hw hh
  -- the call's arguments, and the events before it
  have hsite :=
      Res.calls_sites hsA hw _ (mem_calls_of_call (List.mem_append_right pre List.mem_cons_self))
  simp only [bne_self_eq_false, Bool.false_or] at hsite
  obtain rfl := vsB_sound hsite
  obtain ⟨esP, esR, hP, hes⟩ := walk_before loop1If_sound hany hnr hw
  have hnot : Ev.call fn_idx% «pcs_open_loop1» (gluedArgs.map V.n)
      rets ∉ esP := fun he ↦ by
    have h := Res.walk_sites _ hsP _ (by rw [hP]; exact mem_calls_of_call he)
    simp at h
  obtain ⟨hpre, -⟩ := prefix_of_mem hes hnot
  -- the shape record's counts
  obtain ⟨h16, h32, ⟨hmid, hyr, -⟩, hlevels⟩ := hsize
  obtain ⟨hn32, hn16, hlc2, hlc6, hrv1, hrv5, hres, hmuA⟩ := ladder h16 h32
  have eMid : σ oMid = gen ^ (levelCount n - 2) := loadHolds_unique (loadIs_sound lMid hat) hmid
  have eLast : σ oLast = gen ^ (levelCount n - 1) := by
    rw [prodIs_sound pLast hat, eMid, pow_zero, mul_one, ← pow_add,
      show levelCount n - 2 + 1 = levelCount n - 1 by omega]
  have eYr : σ oYr = gen ^ (residualVars n - 1) := loadHolds_unique (loadIs_sound lYr hat) hyr
  have eLevels3 : σ oLevels3 = σ oShape * gen ^ pcsHead := by
    rw [prodIs_sound pLevels3 hat, pow_zero, mul_one]
  have eLevels : σ oLevels = σ oShape * gen ^ pcsHead := by
    rw [prodIs_sound pLevels hat, pow_zero, mul_one]
  have eLevels2 : σ oLevels2 = σ oShape * gen ^ pcsHead := by
    rw [prodIs_sound pLevels2 hat, pow_zero, mul_one]
  have eFinalPt : σ oFinalPt = σ oPt * gen ^ (1 + 5 * (levelCount n - 1)) := by
    rw [prodIs_sound pFinalPt hat, eMid, ← pow_mul, mul_assoc, ← pow_add, h5,
      show (levelCount n - 2) * 5 + (1 + 5) = 1 + 5 * (levelCount n - 1) by omega]
  -- the loop's counter, bound and level
  obtain ⟨l, m, k, hl, hm, hm32, hlk, hkm, hy⟩ := hy
  have hl' : σ oXl2 = gen ^ l := hl
  have hm' : σ oLast = gen ^ m := hm
  obtain rfl : m = levelCount n - 1 := exp_inj hm32 (by omega) (hm'.symm.trans eLast)
  have hy' : GluedCells rd (σ oChain * gen ^ (pcsLv * k)) (σ oLevels3 * gen ^ (pcsLs * k)) y ∨
      ∃ mu < 2 ^ 32, LoadHolds rd (σ oLevels3 * gen ^ (pcsLs * k)) lsMu (gen ^ mu) ∧
        (ptrRun (σ oPt * gen ^ (pcsFold0 + pcsFold * k)) mu y ∨
          ptrRun (σ oPt1 * gen ^ (pcsFold0 + pcsFold * k)) mu y) := hy
  -- the levels' loop is entered where there is a level between the first and the final one
  have hloop0 : 1 < levelCount n - 1 →
      Ev.call fn_idx% «pcs_open_loop0» (levelsArgs.map V.n) [] ∈ pre := fun h ↦ by
    refine hpre _ (callIf_walk hP (mem_of_any (fun _ ↦ isIf_sound) hif0) ?_)
    show σ oLevelsCond ≠ 0
    rw [Digest.add_sound aLevelsCond hat, constIs_sound cLevelsCond0 hat, eLast, ne_eq,
        Value.e_add_eq_zero_iff]
    intro he
    have := exp_inj (by decide) (by omega) he
    omega
  have viaLoop : ∀ k', 1 ≤ k' → k' < levelCount n - 1 →
      levelPost pcsFold rd [σ oChain * gen ^ (pcsLv * k'), σ oLevels2 * gen ^ (pcsLs * k'),
        σ oPt * gen ^ (1 + pcsFold * k')] y → SemW Cf rd σ pre y := fun k' h1 h2 h ↦ by
    refine .inr ⟨_, _, _, SL, hloop0 (by omega), hloop, ?_⟩
    rw [hpostL]
    exact ⟨1, levelCount n - 1, k', constIs_sound cXl hat, eLast, hm32, h1, h2, h⟩
  rcases hy' with hG | ⟨mu, hmu32, hld, hpt⟩
  · -- the cells behind the level's record
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine .inr
        (.inr ⟨_, _, _, S1,
          hpre _ (callS_mem_walk hP (mem_of_any (fun _ ↦ isCall_sound) hc1)), hlevel, ?_⟩)
      rw [hpost1]
      refine .inl ?_
      rw [Nat.mul_zero, pow_zero, mul_one, mul_one, eLevels3, ← eLevels] at hG
      exact hG
    · refine .inr (viaLoop k hk hkm (.inl ?_))
      rw [eLevels3, ← eLevels2] at hG
      exact hG
  · -- the closing point's coordinates after the level, and one plus them
    have hk1 : k + 1 < levelCount n := by omega
    have hi := hmuA k hk1
    obtain rfl : mu = levelVars n k := by
      obtain ⟨-, -, -, -, -, -, -, -, hmuL⟩ := hlevels k (by omega)
      have hptr : σ oLevels3 * gen ^ (pcsLs * k) = levelShapePtr (σ oShape) k := by
        rw [eLevels3, levelShapePtr, pow_add, mul_assoc]
      rw [hptr] at hld
      exact exp_inj hmu32 (by omega) (loadHolds_unique hld (hmuL hk1).2)
    rcases hpt with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · by_cases hlate : 1 + 5 * (levelCount n - 1) ≤ 6 + 5 * k + j
      · -- the final level's challenges, a run of its static contract
        have hE : (σ oPt * gen ^ (pcsFold0 + pcsFold * k)).limb 0 * addressOfIndex j =
            (σ oFinalPt).limb 0 *
              addressOfIndex (6 + 5 * k + j - (1 + 5 * (levelCount n - 1))) := by
          rw [eFinalPt, limb_mul_gen_pow, limb_mul_gen_pow, h5, h6,
            show 1 + 5 * (levelCount n - 1) + (6 + 5 * k + j - (1 + 5 * (levelCount n - 1))) =
                6 + 5 * k + j by
              omega]
        refine .inl
          (.of_callR (g := fn_idx% «pcs_final») (args := finalArgs.map V.n)
            (rets := finalRets.map V.n)
            (hpre _ (callS_mem_walk hP (mem_of_any (fun _ ↦ isCall_sound) hcF))) hfinal ?_)
        rw [hE]
        exact finalRun_set
          (ws := [σ oFinalRec, σ oFinalShape, σ oFinalPt, σ oTabs, σ oYr, σ oClaim, σ oYrAtTail])
          eYr (by omega) (by rw [h5]; omega)
      · -- a level's between the first and the final one
        refine .inr (viaLoop ((5 + 5 * k + j) / 5) (by omega) (by omega)
          (.inr ⟨(5 + 5 * k + j) % 5, by rw [h5]; omega, ?_⟩))
        show (σ oPt * gen ^ (pcsFold0 + pcsFold * k)).limb 0 * addressOfIndex j =
          (σ oPt * gen ^ (1 + pcsFold * ((5 + 5 * k + j) / 5))).limb 0 *
              addressOfIndex ((5 + 5 * k + j) % 5)
        rw [limb_mul_gen_pow, limb_mul_gen_pow, h5, h6,
          show 1 + 5 * ((5 + 5 * k + j) / 5) + (5 + 5 * k + j) % 5 = 6 + 5 * k + j by omega]
    · -- `plus_one_run`'s run, at the arm of the size
      obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hP (mem_of_any (fun _ ↦ isDisp_sound) hdp)
      have ha17 : a < 17 := by
        have hlen : plusOneArms.length = 17 := by simp [plusOneArms, show pcsNSizes = 17 from rfl]
        omega
      have hmin : pcsMinVars = 16 := rfl
      obtain rfl : a = n - pcsMinVars := by
        rw [← Value.gen_pow_eq_ofK] at hx
        exact exp_inj (by omega) (by omega) (hx.symm.trans hnsel)
      refine .inl
          (.of_callR (g := plusOneArms[n - pcsMinVars]) (args := plusArgs.map V.n)
            (rets := plusRets.map V.n)
        (hpre _ hev) (hplus _ ha) ?_)
      rw [limb_mul_gen_pow]
      exact plusOneRun_set (ws := [σ oPt1, σ oPt, σ oPlussed])
          (i := pcsFold0 + pcsFold * k + j)
        (by unfold capE; omega) (by rw [h5, h6]; omega)

/-- **`pcs_open`'s obligation at its call of `pcs_open_loop1`** (`SemF.call`'s last part, the
callee's entry set `gluedLoopPre`): for core data of the deployed function whose context gives level
`0` and the levels' loop their return sets, and whose heap signatures give the final level and
`plus_one_run`'s arms their static runs; at a valuation where the shape record of a size `n` lies at
`shape` and `nsel = g^(n - PCS_MIN_VARIABLES)`, on a path whose events hold. -/
theorem open_call_loop1 {rd : Reader} {Cf : CFun} {σ : Val}
    (hfind : coreProgram.find? fn_idx% «pcs_open» = some Cf.fn)
    (hholds : ∀ es vs, walk σ Cf.fn.body = .ret es vs → ∀ e ∈ es, e.Holds rd σ) {S1 SL : SemC}
    (hlevel : Cf.sm fn_idx% «pcs_level__L1_L6» = some S1) (hpost1 : S1.post = levelPost 0)
    (hloop : Cf.sm fn_idx% «pcs_open_loop0» = some SL) (hpostL : SL.post = levelLoopPost)
    (hfinal : finalRun ∈ (Cf.sigOf fn_idx% «pcs_final»).postR)
    (hplus : ∀ a (h : a < plusOneArms.length),
      plusOneRun (pcsMinVars + a) ∈ (Cf.sigOf plusOneArms[a]).postR)
    {n : ℕ} (hsize : SizeAt rd (σ oShape) n) (hnsel : σ oNsel = gen ^ (n - pcsMinVars)) :
    ∀ pre args rets es vs,
      walk σ Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «pcs_open_loop1» args rets :: es) vs →
      ∀ y, gluedLoopPre rd (args.map σ) y →
        WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y := by
  intro pre args rets es vs hw y hy
  obtain ⟨fn, hfn, -, hbody⟩ := open_body
  obtain rfl : fn = Cf.fn := Option.some.inj (hfn.symm.trans hfind)
  exact call_loop1_of hbody hlevel hpost1 hloop hpostL hfinal hplus hsize hnsel hw
      (hholds _ _ hw) hy

end

end LeanVM.Guest.CoreMode.Own.pcs_open
