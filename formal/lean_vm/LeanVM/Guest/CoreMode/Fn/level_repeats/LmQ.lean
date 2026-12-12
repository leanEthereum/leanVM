/-
  LeanVM.Guest.CoreMode.Fn.level_repeats.LmQ

  The level's marks (`LmQ`), carried to every honest instance of `level_repeats` and of its loop.
-/

module

public import LeanVM.Guest.CoreMode.Fn.level_repeats.LmQDefs
import LeanVM.Guest.CoreMode.Fn.open_stacked.LqQ
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Whir.LqMarks
public import LeanVM.Guest.CoreMode.Fn.level_queries.Sem
public import LeanVM.Guest.B1.Whir.Facts
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrS
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.B1.Whir.HelperAll
import Clean.Circuit.Basic
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The level's marks at `level_repeats`' instances

`lmQ_all`: `LmQ` at every honest instance, carried down the tree in three kinds of step (`lmQ_step`).

* `level_queries` to `level_repeats`. Its callers are the entries of `lqTable` (`lrp_callers`). The caller's records
  decode positions and its tables are the split tables (`lqQ_all`), so where its body holds the level has its marks
  and `level_repeats`' arguments are `queries`, `g^R`, `g^(q - 1)` (`B1.Whir.lq_marks`), passed at its one site
  (`lq_lrp_sites`).
* `level_repeats` to its loop: the loop's entry passes `repeats_g`, `n_last`, `queries` (`lrp_loop_sites`).
* The loop to itself: its tail call keeps every parameter but the counter (`loop_tail`).

At the loop the counter lies below the bound, a fact of every honest instance of a loop helper (`loop_ctr_lt`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen)

public section

/-! ## The callers and the call sites -/

/-- **`level_repeats`' callers are the `level_queries` specializations, its loop's `level_repeats`.** -/
theorem lrp_callers :
    Res.glCallers.lookup (fn_idx% «level_repeats») = some (Whir.lqTable.map (·.1)) ∧
      Res.glCallers.lookup (fn_idx% «level_repeats_loop0») = some [fn_idx% «level_repeats»] := by
  decide +kernel

theorem lrp_loopsB : notLoopB (fn_idx% «level_repeats») = true ∧ loopB (fn_idx% «level_repeats_loop0») = true := by
  decide +kernel

theorem lrpLoop_eq : Whir.lrpLoop = fn_idx% «level_repeats_loop0» := by decide +kernel

/-- **`level_queries` calls `level_repeats` on its queries and the two values after `g^q`.** -/
theorem lq_lrp_sites : ∀ e ∈ Whir.lqTable,
    Res.sitesB (fun f args _ ↦ f != fn_idx% «level_repeats» ||
        args == CoreMode.Own.level_queries.lqLrpArgs e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.2.2.1)
      (Whir.lqBody e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.2) = true := by
  decide +kernel

/-- **`level_repeats` enters its loop on `repeats_g`, `n_last`, `queries`.** -/
theorem lrp_loop_sites :
    Res.sitesB (fun f args _ ↦ f != fn_idx% «level_repeats_loop0» || args == [.n 5, .n 1, .n 2, .n 0])
      (Whir.lrpBody Whir.lrpLoop) = true := by
  decide +kernel

theorem osParams3_eq : Whir.osParams 3 = [.n 0, .n 1, .n 2] := rfl

theorem osParams4_eq : Whir.osParams 4 = [.n 0, .n 1, .n 2, .n 3] := rfl

variable {r : Ref}

/-! ## Down the tree -/

/-- **The level's marks pass down**: from `level_queries` to `level_repeats`, from it to its loop, and from one
iteration to the next. -/
theorem lmQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read B2C.H (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T) (LmQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ _ hname hval hph hQI
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  have h23 : 23 ≤ r.κ := twentyThree_le_logMem _
  refine ⟨fun σ bufs kids hJt ↦ ?_, fun σ bufs kids hJt ↦ ?_⟩
  · -- `level_repeats`: its caller is a `level_queries` specialization
    obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
    have hcf : c.f = fn_idx% «level_repeats» := by rw [← hname, hJt]; rfl
    rcases gl_caller hfI hw hc lrp_callers.1 hcf with h | ⟨h, hl⟩
    swap
    · subst h
      rw [not_loop_of lrp_loopsB.1 hfI] at hl
      cases hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    -- the caller's records and tables, its body: the level's marks
    obtain ⟨hrec, hst⟩ := lqQ_all hr I hI e.1 σI bufsI kidsI hIt e he rfl
    obtain ⟨args, rets, hv⟩ := hr.instValid hI hIt
    obtain ⟨-, hb⟩ := Res.holds_of_valid Res.fs_pos hv hfI
    obtain ⟨R, hRn, hR, hlast, hM⟩ := Whir.lq_marks (by omega) (le_trans (by decide) h23) r.img rfl
      (fun _ _ _ h ↦ Res.KidRel.rel h) he hfI hb hrec hst
    obtain ⟨hq1, hq11⟩ := Whir.lq_queries he
    -- the call's arguments, the callee's parameters
    obtain ⟨fn', hfn', -, hbody⟩ := Whir.lqTable_ok e he
    obtain rfl : fnI = fn' := Option.some.inj (hfI.symm.trans hfn')
    have hs := Res.calls_sites (by rw [hbody]; exact lq_lrp_sites e he) hw c hc
    simp only [hcf, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hs
    obtain ⟨fnL, hfL, hpsL, -⟩ := Whir.lrp_fn.1
    obtain rfl : fn = fnL := Option.some.inj (hfn.symm.trans hfL)
    rw [hpsL, osParams3_eq, hs] at hpar
    simp only [CoreMode.Own.level_queries.lqLrpArgs, List.map_cons, List.map_nil, List.cons.injEq,
      and_true] at hpar
    obtain ⟨p0, p1, p2⟩ := hpar
    exact ⟨e.2.1, R, hq1, hq11, hRn, by rw [p1]; exact hR, by rw [p2]; exact hlast, by rw [p0]; exact hM⟩
  · -- the loop
    obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
    have hcf : c.f = fn_idx% «level_repeats_loop0» := by rw [← hname, hJt]; rfl
    obtain ⟨fnL, hfL, hpsL, -⟩ := Whir.lrp_fn.2
    rw [lrpLoop_eq] at hfL
    obtain rfl : fn = fnL := Option.some.inj (hfn.symm.trans hfL)
    rw [osParams4_eq] at hpsL
    obtain ⟨hlp, hend, hnc⟩ := loop_of lrp_loopsB.2 hfn
    -- the counter below the bound, at the callee
    suffices H : ∃ n R, 1 ≤ n ∧ n ≤ 2 ^ 11 ∧ R ≤ n ∧ σ (.n 1) = gen ^ R ∧ σ (.n 2) = gen ^ (n - 1) ∧
        LevelMarks r.img.read (σ (.n 3)) n R by
      obtain ⟨n, R, hn1, hn11, hRn, h1, h2, hM⟩ := H
      obtain ⟨d, hd, h0⟩ := loop_ctr_lt hr hJS hJt hfn hlp hend hpsL h1 (by omega)
      exact ⟨n, R, d, hn1, hn11, hd, hRn, h0, h1, h2, hM⟩
    rw [hpsL] at hpar
    rcases gl_caller hfI hw hc lrp_callers.2 hcf with h | ⟨h, hl⟩
    · -- `level_repeats`' entry
      rw [List.mem_singleton] at h
      subst h
      obtain ⟨fnR, hfR, -, hbR⟩ := Whir.lrp_fn.1
      obtain rfl : fnI = fnR := Option.some.inj (hfI.symm.trans hfR)
      have hs := Res.calls_sites (by rw [hbR]; exact lrp_loop_sites) hw c hc
      simp only [hcf, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hs
      rw [hs] at hpar
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
      obtain ⟨-, p1, p2, p3⟩ := hpar
      obtain ⟨n, R, hn1, hn11, hRn, h1, h2, hM⟩ := hQI.1 σI bufsI kidsI hIt
      exact ⟨n, R, hn1, hn11, hRn, by rw [p1, h1], by rw [p2, h2], by rw [p3]; exact hM⟩
    · -- the loop's tail call
      subst h
      obtain rfl : fnI = fn := Option.some.inj (hfI.symm.trans hfn)
      obtain ⟨q0, qrest, i0, hps, hargs, -, -⟩ := loop_tail hfI hlp hnc hw hh hci hcf
      rw [hpsL] at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      rw [hargs] at hpar
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpar
      obtain ⟨-, p1, p2, p3⟩ := hpar
      obtain ⟨n, R, d, hn1, hn11, -, hRn, -, h1, h2, hM⟩ := hQI.2 σI bufsI kidsI hIt
      exact ⟨n, R, hn1, hn11, hRn, by rw [p1, h1], by rw [p2, h2], by rw [p3]; exact hM⟩

/-- **The level's marks at every honest instance of `level_repeats` and of its loop.** -/
theorem lmQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, LmQ r J := by
  refine insts_all hr (lmQ_step hr) fun J hroot ↦ ⟨fun σ bufs kids hJt ↦ ?_, fun σ bufs kids hJt ↦ ?_⟩
  · exact absurd (hroot _ _ _ _ hJt) (by decide)
  · exact absurd (hroot _ _ _ _ hJt) (by decide)

end

end LeanVM.Guest.EndExec
