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
import LeanVM.Guest.CoreMode.Fn.pcs_open.Loop0Ret
import LeanVM.Guest.CoreMode.Fn.pcs_path.Sem
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.Value.Bits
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.Pcs LeanVM.Guest.EndExec LeanPcs
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.CoreMode.Own.opening_queries (prefix_of_mem)
open LeanVM.Guest.CoreMode.Own.pcs_path (dispatch_idx_walk)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `pcs_open`'s call of its loop over the glued weights. -/
def loop1If : Stmt → Bool := isIf 111 fn_idx% «pcs_open_loop1» [112, 75, 9, 114, 7, 8, 10]

/-- **The run `plus_one_run__L{n}` guarantees at return**: the `n` words at its first slot, `out`.
-/
def plusOneRun (n : ℕ) : CRun := ⟨⟨[(0, 1)], 0⟩, 1, .num 0, .num n⟩

/-- **The run `pcs_final` guarantees at return**: the words at its slot `2`, `pt`, `PCS_FOLD + 1`
more than the exponent of its slot `4`, `yrsel`. -/
def finalRun : CRun := ⟨⟨[(2, 1)], 0⟩, 1, .num 0, .mono ⟨[(4, 1)], pcsFold + 1⟩⟩

end

public section

theorem loop1If_sound (s : Stmt) (h : loop1If s = true) :
    s = .callIf (.n 111) fn_idx% «pcs_open_loop1»
    ([112, 75, 9, 114, 7, 8, 10].map V.n) := isIf_sound h

/-- **What the kernel reads off `pcs_open`'s body**: its call of `pcs_open_loop1`, the only one,
after statements free of `ret`, among them level `0`'s call, the levels' loop's, the final level's
and the dispatch of `plus_one_run`; the loops' counters and bounds, `levels = shape·g^PCS_HEAD`,
`last = shape[SH_MID]·g`, the final level's place `pt·g·last^PCS_FOLD` and its
`yrsel = shape[SH_YR]`. -/
theorem open_scan :
    openBody.any loop1If = true ∧ (before loop1If openBody).all Memory.Stmt.noRet = true ∧
    Res.sitesB (fun f _ _ ↦ f != fn_idx% «pcs_open_loop1») (before loop1If openBody) = true ∧
    Res.sitesB
    (fun f args _ ↦ f != fn_idx% «pcs_open_loop1» || vsB args [112, 75, 9, 114, 7, 8, 10])
      openBody = true ∧
    (before loop1If openBody).any (isCall fn_idx% «pcs_level__L1_L6» [9, 81, 7, 4] []) = true ∧
    (before loop1If openBody).any (isIf 83 fn_idx% «pcs_open_loop0» [84, 75, 9, 86, 7, 4]) = true ∧
    (before loop1If openBody).any
    (isCall fn_idx% «pcs_final» [91, 98, 104, 4, 105] [106, 107]) = true ∧
    (before loop1If openBody).any (isDisp 0 plusOneArms [8, 7] [108]) = true ∧
    constIs (Res.topAtoms openBody) (.n 112) 0 = true ∧
        constIs (Res.topAtoms openBody) (.n 84) 1 = true ∧
    constIs (Res.topAtoms openBody) (.n 82) 1 = true ∧
    (Res.topAtoms openBody).any (Digest.isAddAt (.n 83) (.n 82) (.n 75)) = true ∧
    prodIs (Res.topAtoms openBody) (.n 114) (.n 5) (.n 5) 0 pcsHead = true ∧
    prodIs (Res.topAtoms openBody) (.n 81) (.n 5) (.n 5) 0 pcsHead = true ∧
    prodIs (Res.topAtoms openBody) (.n 86) (.n 5) (.n 5) 0 pcsHead = true ∧
    loadIs (Res.topAtoms openBody) (.n 73) (.n 5) shMid = true ∧
    prodIs (Res.topAtoms openBody) (.n 75) (.n 73) (.n 73) 0 1 = true ∧
    prodIs (Res.topAtoms openBody) (.n 104) (.n 7) (.n 73) pcsFold (1 + pcsFold) = true ∧
    loadIs (Res.topAtoms openBody) (.n 105) (.n 5) shYr = true := by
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
    {n : ℕ} (hsize : SizeAt rd (σ (.n 5)) n) (hnsel : σ (.n 0) = gen ^ (n - pcsMinVars))
    {pre es : List Ev} {args rets vs : List V}
    (hw : walk σ Cf.fn.body = .ret (pre ++ Ev.call fn_idx% «pcs_open_loop1» args rets :: es) vs)
    (hh : ∀ e ∈ pre ++ Ev.call fn_idx% «pcs_open_loop1» args rets :: es, e.Holds rd σ) {y : K}
    (hy : gluedLoopPre rd (args.map σ) y) :
    WrittenS Cf.sigOf Cf.H rd σ (Cf.fn.params.map σ) pre y ∨ SemW Cf rd σ pre y := by
  obtain ⟨hany, hnr, hsP, hsA, hc1, hif0, hcF, hdp, c112, c84, c82, a83, p114, p81, p86, l73, p75,
      p104, l105⟩ :=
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
  have hnot : Ev.call fn_idx% «pcs_open_loop1» ([112, 75, 9, 114, 7, 8, 10].map V.n)
      rets ∉ esP := fun he ↦ by
    have h := Res.walk_sites _ hsP _ (by rw [hP]; exact mem_calls_of_call he)
    simp at h
  obtain ⟨hpre, -⟩ := prefix_of_mem hes hnot
  -- the shape record's counts
  obtain ⟨h16, h32, ⟨hmid, hyr, -⟩, hlevels⟩ := hsize
  obtain ⟨hn32, hn16, hlc2, hlc6, hrv1, hrv5, hres, hmuA⟩ := ladder h16 h32
  have e73 : σ (.n 73) = gen ^ (levelCount n - 2) := loadHolds_unique (loadIs_sound l73 hat) hmid
  have e75 : σ (.n 75) = gen ^ (levelCount n - 1) := by
    rw [prodIs_sound p75 hat, e73, pow_zero, mul_one, ← pow_add,
      show levelCount n - 2 + 1 = levelCount n - 1 by omega]
  have e105 : σ (.n 105) = gen ^ (residualVars n - 1) :=
      loadHolds_unique (loadIs_sound l105 hat) hyr
  have e114 : σ (.n 114) = σ (.n 5) * gen ^ pcsHead := by
    rw [prodIs_sound p114 hat, pow_zero, mul_one]
  have e81 : σ (.n 81) = σ (.n 5) * gen ^ pcsHead := by rw [prodIs_sound p81 hat, pow_zero, mul_one]
  have e86 : σ (.n 86) = σ (.n 5) * gen ^ pcsHead := by rw [prodIs_sound p86 hat, pow_zero, mul_one]
  have e104 : σ (.n 104) = σ (.n 7) * gen ^ (1 + 5 * (levelCount n - 1)) := by
    rw [prodIs_sound p104 hat, e73, ← pow_mul, mul_assoc, ← pow_add, h5,
      show (levelCount n - 2) * 5 + (1 + 5) = 1 + 5 * (levelCount n - 1) by omega]
  -- the loop's counter, bound and level
  obtain ⟨l, m, k, hl, hm, hm32, hlk, hkm, hy⟩ := hy
  have hl' : σ (.n 112) = gen ^ l := hl
  have hm' : σ (.n 75) = gen ^ m := hm
  obtain rfl : m = levelCount n - 1 := exp_inj hm32 (by omega) (hm'.symm.trans e75)
  have hy' : GluedCells rd (σ (.n 9) * gen ^ (pcsLv * k)) (σ (.n 114) * gen ^ (pcsLs * k)) y ∨
      ∃ mu < 2 ^ 32, LoadHolds rd (σ (.n 114) * gen ^ (pcsLs * k)) lsMu (gen ^ mu) ∧
        (ptrRun (σ (.n 7) * gen ^ (pcsFold0 + pcsFold * k)) mu y ∨
          ptrRun (σ (.n 8) * gen ^ (pcsFold0 + pcsFold * k)) mu y) := hy
  -- the levels' loop is entered where there is a level between the first and the final one
  have hloop0 : 1 < levelCount n - 1 →
      Ev.call fn_idx% «pcs_open_loop0» ([84, 75, 9, 86, 7, 4].map V.n) [] ∈ pre := fun h ↦ by
    refine hpre _ (callIf_walk hP (mem_of_any (fun _ ↦ isIf_sound) hif0) ?_)
    show σ (.n 83) ≠ 0
    rw [Digest.add_sound a83 hat, constIs_sound c82 hat, e75, ne_eq, Value.e_add_eq_zero_iff]
    intro he
    have := exp_inj (by decide) (by omega) he
    omega
  have viaLoop : ∀ k', 1 ≤ k' → k' < levelCount n - 1 →
      levelPost pcsFold rd [σ (.n 9) * gen ^ (pcsLv * k'), σ (.n 86) * gen ^ (pcsLs * k'),
        σ (.n 7) * gen ^ (1 + pcsFold * k')] y → SemW Cf rd σ pre y := fun k' h1 h2 h ↦ by
    refine .inr ⟨_, _, _, SL, hloop0 (by omega), hloop, ?_⟩
    rw [hpostL]
    exact ⟨1, levelCount n - 1, k', constIs_sound c84 hat, e75, hm32, h1, h2, h⟩
  rcases hy' with hG | ⟨mu, hmu32, hld, hpt⟩
  · -- the cells behind the level's record
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine .inr
        (.inr ⟨_, _, _, S1,
          hpre _ (call_walk hP (mem_of_any (fun _ ↦ isCall_sound) hc1)), hlevel, ?_⟩)
      rw [hpost1]
      refine .inl ?_
      rw [Nat.mul_zero, pow_zero, mul_one, mul_one, e114, ← e81] at hG
      exact hG
    · refine .inr (viaLoop k hk hkm (.inl ?_))
      rw [e114, ← e86] at hG
      exact hG
  · -- the closing point's coordinates after the level, and one plus them
    have hk1 : k + 1 < levelCount n := by omega
    have hi := hmuA k hk1
    obtain rfl : mu = levelVars n k := by
      obtain ⟨-, -, -, -, -, -, -, -, hmuL⟩ := hlevels k (by omega)
      have hptr : σ (.n 114) * gen ^ (pcsLs * k) = levelShapePtr (σ (.n 5)) k := by
        rw [e114, levelShapePtr, pow_add, mul_assoc]
      rw [hptr] at hld
      exact exp_inj hmu32 (by omega) (loadHolds_unique hld (hmuL hk1).2)
    rcases hpt with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · by_cases hlate : 1 + 5 * (levelCount n - 1) ≤ 6 + 5 * k + j
      · -- the final level's challenges, a run of its static contract
        have hE : (σ (.n 7) * gen ^ (pcsFold0 + pcsFold * k)).limb 0 * addressOfIndex j =
            (σ (.n 104)).limb 0 *
              addressOfIndex (6 + 5 * k + j - (1 + 5 * (levelCount n - 1))) := by
          rw [e104, limb_mul_gen_pow, limb_mul_gen_pow, h5, h6,
            show 1 + 5 * (levelCount n - 1) + (6 + 5 * k + j - (1 + 5 * (levelCount n - 1))) =
                6 + 5 * k + j by
              omega]
        refine .inl
          (.of_callR (g := fn_idx% «pcs_final») (args := [91, 98, 104, 4, 105].map V.n)
            (rets := [106, 107].map V.n)
            (hpre _ (call_walk hP (mem_of_any (fun _ ↦ isCall_sound) hcF))) hfinal ?_)
        rw [hE]
        exact finalRun_set
          (ws := [σ (.n 91), σ (.n 98), σ (.n 104), σ (.n 4), σ (.n 105), σ (.n 106), σ (.n 107)])
          e105 (by omega) (by rw [h5]; omega)
      · -- a level's between the first and the final one
        refine .inr (viaLoop ((5 + 5 * k + j) / 5) (by omega) (by omega)
          (.inr ⟨(5 + 5 * k + j) % 5, by rw [h5]; omega, ?_⟩))
        show (σ (.n 7) * gen ^ (pcsFold0 + pcsFold * k)).limb 0 * addressOfIndex j =
          (σ (.n 7) * gen ^ (1 + pcsFold * ((5 + 5 * k + j) / 5))).limb 0 *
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
          (.of_callR (g := plusOneArms[n - pcsMinVars]) (args := [8, 7].map V.n)
            (rets := [108].map V.n)
        (hpre _ hev) (hplus _ ha) ?_)
      rw [limb_mul_gen_pow]
      exact plusOneRun_set (ws := [σ (.n 8), σ (.n 7), σ (.n 108)])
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
    {n : ℕ} (hsize : SizeAt rd (σ (.n 5)) n) (hnsel : σ (.n 0) = gen ^ (n - pcsMinVars)) :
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
