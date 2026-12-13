/-
  Guest.CoreMode.Fn.open_stacked.LqQ

  What `open_stacked` hands `level_queries` (`LqQ`, `LqW`), carried to every honest instance of it.
-/

module

public import Guest.CoreMode.Fn.open_stacked.LqQDefs
public import Guest.CoreMode.Fn.open_stacked.Data
import Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import Guest.CoreMode.Fam.MonoChain
import Guest.CoreMode.Fam.RefAll
import Guest.CoreMode.Fam.LoopIdx
import Guest.EndExecW
import Guest.Functions.Place.ArmLqCall
import Guest.Functions.VerifySub.SoundFront
import Guest.ValRef
import Guest.Data.ValNames.verify_sub
public import Guest.Data.NameStrings
public import Guest.CoreMode.Fam.TermDefs
public import Guest.CoreMode.Fam.Down
public import Guest.CoreMode.Fam.LoopFast
public import Guest.Memory.GuestLoops.Data
public import Guest.Functions.VerifySub.Template
import Guest.EndExecDefs
import Guest.BytecodeLevel.FrameAll
import Guest.Functions.Whir.DataAll
import Guest.Functions.Whir.HelperAll
import Guest.Functions.VerifySub.Body
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# `level_queries`' records at its instances

`OsQ r J`: at an instance of an arm of `open_stacked`, the rate's selector names a rate and the tables parameter
holds the window and split tables. `osQ_all`: at every honest instance, from `verify_sub`, the arms' only caller
(`os_callers`): its call passes `rate_sel` and `tabs = g_squares·g^236` (`vs_os_sites`, `vs_tabs`), `rate_sel` a
rate's by its sizes (`Functions.VerifySub.vsSizesT_holds`), the tables carried (`carryQ_all`).

`lqQ_all`, `lqW_all`: `LqQ` and `LqW` at every honest instance, by one step (`lq_step`). A `level_queries`
specialization's only callers are the arms (`lq_callers`); an arm's frame naming it is a level's dispatch, whose
records the level's positions decoded (`Functions.Arm.arm_lq_recs`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions
open LeanVM.Guest.CoreMode.Own.open_stacked (arms)
open Common.Parameters (gen)

@[expose] public section

/-- **What `verify_sub` hands an arm of `open_stacked`**: a rate's selector, the window and split tables. -/
def OsQ (r : Ref) (J : Inst) : Prop :=
  ∀ m < 11, ∀ σ bufs kids, J.t = .node (openStackedName m) σ bufs kids →
    (∃ ri < 4, σ (.n Whir.osRate) = ofK (addressOfIndex ri)) ∧ WinTabs r.img.read (σ (.n Whir.osTabs)) ∧
      SplitTabs r.img.read (σ (.n Whir.osTabs))

end

public section

/-! ## The callers -/

theorem arms_eq : arms = (List.range 11).map openStackedName := by decide +kernel

theorem mem_arms {f : FnId} (h : f ∈ arms) : ∃ m < 11, f = openStackedName m := by
  rw [arms_eq] at h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  exact ⟨m, List.mem_range.mp hm, rfl⟩

/-- **The arms' caller is `verify_sub`.** -/
theorem os_callers : ∀ m < 11, Res.glCallers.lookup (openStackedName m) = some [fn_idx% «verify_sub»] := by
  decide +kernel

/-- **`level_queries`' callers are the arms.** -/
theorem lq_callers : ∀ e ∈ Whir.lqTable, Res.glCallers.lookup e.1 = some arms := by decide +kernel

theorem os_ne_main : ∀ m < 11, openStackedName m ≠ fn_idx% «main» := by decide +kernel

theorem lq_ne_main : ∀ e ∈ Whir.lqTable, e.1 ≠ fn_idx% «main» := by decide +kernel

/-- **A function's loop facts are its entry of `Data.loopsJ`**, read by its index. -/
theorem loopsJ_find {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) :
    Data.loopsJ (f - 1) = Res.loopFacts fn := by
  obtain ⟨j, hj⟩ := BytecodeLevel.idxOf_of_find hf
  obtain ⟨i, hji, hi, -, hfind, -⟩ := BytecodeLevel.fn_of_idx hj
  obtain rfl : fn = coreProgram[i] := Option.some.inj (hf.symm.trans hfind)
  obtain ⟨hjf, -, -⟩ := BytecodeLevel.idxOf_eq_some hj
  rw [show f - 1 = i by omega, Res.loopsJ_of (List.getElem?_eq_getElem hi)]

/-- **A function's loop flag is its entry of `Data.loopsJ`**, read by its index. -/
theorem loop_eq_loopsJ {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) :
    fn.loop = (Data.loopsJ (f - 1)).1 := by
  rw [loopsJ_find hf]; rfl

theorem os_notLoop : ∀ m < 11, (Data.loopsJ (openStackedName m - 1)).1 = false := by decide +kernel

theorem lq_notLoop : ∀ e ∈ Whir.lqTable, (Data.loopsJ (e.1 - 1)).1 = false := by decide +kernel

/-- **`verify_sub` calls an arm on `rate_sel` and its `tabs`.** -/
theorem vs_os_sites :
    Res.sitesB (fun f args _ ↦ !arms.contains f ||
      (args[0]? == some (.n (val% «verify_sub» "rate_sel")) &&
        args[7]? == some (.n (val% «verify_sub» "sumcheck_target~5")))) VerifySub.vsT = true := by
  decide +kernel

/-- `verify_sub`'s sections before its tail return nothing. -/
theorem vsPre_noRet : Stmt.noRetList (VerifySub.vsHeadT ++ (VerifySub.vsReadsT ++ (VerifySub.vsSizesT ++
    (VerifySub.vsPushT ++ (VerifySub.vsRootsT ++ (VerifySub.vsPlaceT ++ (VerifySub.vsOodT ++
      (VerifySub.vsBusGrindT ++ (VerifySub.vsFpwT ++ (VerifySub.vsCallsT ++ (VerifySub.vsMapsT ++
        (VerifySub.vsCtabT ++ VerifySub.vsLamT)))))))))))) = true := by
  decide +kernel

/-- **`verify_sub`'s `tabs` for `open_stacked`** is `g_squares·g^236`. -/
theorem vs_tabs {C : CallRel} {rd : Reader} {σ : Val} {rets : List E}
    (h : Stmt.HoldsList C rd σ VerifySub.vsT False (fun rs ↦ rs = rets)) :
    σ (.n (val% «verify_sub» "sumcheck_target~5")) =
      σ (.n (val% «verify_sub» "g_squares")) * gen ^ winTabAt := by
  rw [VerifySub.vsT_split] at h
  simp only [← List.append_assoc] at h
  rw [holdsList_append] at h
  simp only [List.append_assoc] at h
  have h := ((holdsList_noRet _ vsPre_noRet _ _).1 h).2
  rw [VerifySub.vsTailT] at h
  simp only [holdsList_append, VerifySub.vsTabsT, Stmt.HoldsList, Stmt.Holds, VerifySub.vsMul, VerifySub.vsConst,
    Atom.Holds] at h
  obtain ⟨-, -, -, c, m, -⟩ := h
  rw [m, c, VerifySub.vsWinWord_eq]

variable {r : Ref}

/-! ## Down from `verify_sub` -/

/-- **The rate and the tables pass down from `verify_sub`.** -/
theorem osQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read BytecodeLevel.H (honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T) (OsQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
    m hm σ bufs kids hJt
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = openStackedName m := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  -- the caller is `verify_sub`
  rcases gl_caller hfI hw hc (os_callers m hm) hcf with h | ⟨h, hl⟩
  swap
  · subst h
    rw [loop_eq_loopsJ hfI, os_notLoop m hm] at hl
    cases hl
  rw [List.mem_singleton] at h
  subst h
  obtain rfl : fnI = fn% «verify_sub» := Option.some.inj (hfI.symm.trans VerifySub.find_vs)
  -- its call's arguments
  have hs := Res.calls_sites (show Res.sitesB _ (fn% «verify_sub»).body = true by
    rw [VerifySub.vs_body]; exact vs_os_sites) hw c hc
  have hmem : arms.contains (openStackedName m) = true := by
    rw [arms_eq, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩
  simp only [hcf, hmem, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨fn', hfn', hps, -⟩ := Whir.osData_all m hm
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  have hget : ∀ k v, c.args[k]? = some v → k < 9 → σ (.n k) = σI v := fun k v hv hk ↦ by
    have := congrArg (fun l ↦ l[k]?) hpar
    simp only [hps, Whir.osParams, List.getElem?_map, hv, Option.map_some, List.getElem?_range hk] at this
    exact Option.some.inj this
  -- its body: the rate by the sizes, the tabs
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hfI
  rw [VerifySub.vs_body] at hb
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨-, hwin, hsplit⟩ := carryQ_all hr I hI _ σI bufsI kidsI hIt _ hfI (fn_idx% «verify_sub», 4, .tab)
    (by decide) rfl (.n (val% «verify_sub» "g_squares")) (by rw [VerifySub.vs_params]; rfl)
  obtain ⟨lir, hl1, hl4, h50⟩ : ∃ lir, 1 ≤ lir ∧ lir ≤ 4 ∧
      σI (.n (val% «verify_sub» "rate_sel")) = gen ^ (lir - 1) := by
    have h := hb
    rw [VerifySub.vsT_split, holdsList_append] at h
    obtain ⟨-, -, h⟩ := VerifySub.vsHeadT_holds h
    rw [holdsList_append] at h
    obtain ⟨-, -, -, h⟩ := VerifySub.vsReadsT_holds h
    rw [holdsList_append] at h
    obtain ⟨lir, -, hl1, hl4, -, h50, -⟩ :=
      VerifySub.vsSizesT_holds (by omega) r.img rfl (fun _ _ _ h ↦ Res.KidRel.rel h) h
    exact ⟨lir, hl1, hl4, h50⟩
  have ht : σ (.n Whir.osTabs) = σI (.n (val% «verify_sub» "g_squares")) * gen ^ winTabAt := by
    rw [hget 7 _ hs.2 (by norm_num), vs_tabs hb]
  refine ⟨⟨lir - 1, by omega, ?_⟩, ?_, ?_⟩
  · rw [hget 0 _ hs.1 (by norm_num), h50, Value.gen_pow_eq_ofK]
  · rw [ht]; exact winTabs_of_expWinTab hwin
  · rw [ht]; exact splitTabs_of_expSplitTab (rd := r.img.read) hsplit

/-- **The rate and the tables at every honest instance of an arm.** -/
theorem osQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, OsQ r J := by
  refine insts_all hr (osQ_step hr) fun J hroot m hm σ bufs kids hJt ↦ ?_
  exact absurd (hroot _ _ _ _ hJt) (os_ne_main m hm)

/-! ## Down from the arms -/

/-- **`LqQ` and `LqW` pass down from an arm of `open_stacked`.** -/
theorem lq_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read BytecodeLevel.H (honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
      (fun J ↦ LqQ r J ∧ LqW r J) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph _
  suffices H : ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ e ∈ Whir.lqTable, e.1 = f →
      (QueryRecsOk r.img.read (σ (.n 3)) e.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 ∧ SplitTabs r.img.read (σ (.n 5))) ∧
        QWins r.img.read (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) (σ (.n 3)) (gen ^ (e.2.1 - 1)) from
    ⟨fun f σ bufs kids hJt e he hef ↦ (H f σ bufs kids hJt e he hef).1,
      fun f σ bufs kids hJt e he hef ↦ (H f σ bufs kids hJt e he hef).2⟩
  intro f σ bufs kids hJt e he hef
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = e.1 := by rw [← hname, hJt, hef]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  -- the caller is an arm
  rcases gl_caller hfI hw hc (lq_callers e he) hcf with h | ⟨h, hl⟩
  swap
  · subst h
    rw [loop_eq_loopsJ hfI, lq_notLoop e he] at hl
    cases hl
  obtain ⟨m, hm, rfl⟩ := mem_arms h
  -- its rate, its tables, its body
  obtain ⟨⟨ri, hri, hR⟩, hwt, hst⟩ := osQ_all hr I hI m hm σI bufsI kidsI hIt
  obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
  obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hfI
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨hrec, hwin, h5⟩ := Arm.arm_lq_recs (by omega) r.img rfl
    (fun _ _ _ h ↦ Res.KidRel.rel h) hm hri hfI hR hwt hb
    hw hc he hcf
  -- the callee's parameters are the call's argument words
  obtain ⟨fn', hfn', hps, -⟩ := Whir.lqTable_ok e he
  rw [hef] at hfn'
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  have hget : ∀ k < 6, σ (.n k) = (c.args.map σI).getD k 0 := fun k hk ↦ by
    rw [← hpar, hps]
    simp [Whir.osParams, List.getD_eq_getElem?_getD, List.getElem?_range hk]
  rw [hget 3 (by norm_num), hget 5 (by norm_num), h5]
  exact ⟨⟨hrec, hst⟩, hwin⟩

theorem lq_all (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, LqQ r J ∧ LqW r J := by
  refine insts_all hr (lq_step hr) fun J hroot ↦ ⟨fun f σ bufs kids hJt e he hef ↦ ?_,
    fun f σ bufs kids hJt e he hef ↦ ?_⟩ <;>
  exact absurd (hef.trans (hroot _ _ _ _ hJt)) (lq_ne_main e he)

/-- **`LqQ` at every honest instance.** -/
theorem lqQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, LqQ r J :=
  fun J hJ ↦ (lq_all hr J hJ).1

/-- **`LqW` at every honest instance.** -/
theorem lqW_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, LqW r J :=
  fun J hJ ↦ (lq_all hr J hJ).2

end

end LeanVM.Guest.EndExec
