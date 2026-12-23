module

public import ProverAsm.Layout.FillJob.Jump.LookupKit

/-!
# `JUMP`'s row loop: the lookups' steps

The steps of the lookups' cuts (`cG`, `cZ`, `cT`, `cM`, `cI`, `node 8` to `52`): each walk ends at the next lookup's
cut, at a call (`clmul`, `OnceLock::initialize`, `F64::inv`) or at a panic (`stop_leaf`). The edges' ghosts are the
checks `lk_cX_n` and `st_cX` of `Jump.Walks`; the leaves' facts are `Jump.LookupKit`'s `to_G`, `to_Z` and `to_T`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Contract.Layout.FillJobJump (code)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block (leCond_eval gOf_svIs)

@[expose] public section

theorem loop_cG0 : LoopCut cG0 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ0 : LoopCut cZ0 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT0 : LoopCut cT0 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM0 : LoopCut cM0 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI0 : LoopCut cI0 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG1 : LoopCut cG1 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ1 : LoopCut cZ1 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT1 : LoopCut cT1 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM1 : LoopCut cM1 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI1 : LoopCut cI1 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG2 : LoopCut cG2 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ2 : LoopCut cZ2 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT2 : LoopCut cT2 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM2 : LoopCut cM2 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI2 : LoopCut cI2 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG3 : LoopCut cG3 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ3 : LoopCut cZ3 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT3 : LoopCut cT3 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM3 : LoopCut cM3 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI3 : LoopCut cI3 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG4 : LoopCut cG4 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ4 : LoopCut cZ4 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT4 : LoopCut cT4 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM4 : LoopCut cM4 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI4 : LoopCut cI4 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG5 : LoopCut cG5 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ5 : LoopCut cZ5 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT5 : LoopCut cT5 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM5 : LoopCut cM5 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI5 : LoopCut cI5 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG6 : LoopCut cG6 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ6 : LoopCut cZ6 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT6 : LoopCut cT6 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM6 : LoopCut cM6 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI6 : LoopCut cI6 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG7 : LoopCut cG7 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ7 : LoopCut cZ7 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT7 : LoopCut cT7 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM7 : LoopCut cM7 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI7 : LoopCut cI7 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cG8 : LoopCut cG8 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cZ8 : LoopCut cZ8 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cT8 : LoopCut cT8 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cM8 : LoopCut cM8 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cI8 : LoopCut cI8 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem zc_cZ0 : ZCut cZ0 := ⟨loop_cZ0, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT0 : TCut cT0 := ⟨loop_cT0, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG0 : GCut cG0 := ⟨loop_cG0, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ1 : ZCut cZ1 := ⟨loop_cZ1, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT1 : TCut cT1 := ⟨loop_cT1, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG1 : GCut cG1 := ⟨loop_cG1, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ2 : ZCut cZ2 := ⟨loop_cZ2, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT2 : TCut cT2 := ⟨loop_cT2, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG2 : GCut cG2 := ⟨loop_cG2, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ3 : ZCut cZ3 := ⟨loop_cZ3, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT3 : TCut cT3 := ⟨loop_cT3, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG3 : GCut cG3 := ⟨loop_cG3, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ4 : ZCut cZ4 := ⟨loop_cZ4, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT4 : TCut cT4 := ⟨loop_cT4, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG4 : GCut cG4 := ⟨loop_cG4, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ5 : ZCut cZ5 := ⟨loop_cZ5, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT5 : TCut cT5 := ⟨loop_cT5, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG5 : GCut cG5 := ⟨loop_cG5, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ6 : ZCut cZ6 := ⟨loop_cZ6, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT6 : TCut cT6 := ⟨loop_cT6, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG6 : GCut cG6 := ⟨loop_cG6, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ7 : ZCut cZ7 := ⟨loop_cZ7, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT7 : TCut cT7 := ⟨loop_cT7, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG7 : GCut cG7 := ⟨loop_cG7, rfl, rfl, by decide, by decide, by decide⟩
theorem zc_cZ8 : ZCut cZ8 := ⟨loop_cZ8, rfl, rfl, by decide, by decide, by decide⟩
theorem tc_cT8 : TCut cT8 := ⟨loop_cT8, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩
theorem gc_cG8 : GCut cG8 := ⟨loop_cG8, rfl, rfl, by decide, by decide, by decide⟩

section
variable [Host] {k : Nat} {J : Job}

/-- **`cI0`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI0 (hp : Placed code k) (hJ : Start J) : StepOk k J 12 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI0 (LkAt J 0 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 113).eval (cI0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 0) :=
    hPd (113, 0) (by decide)
  have h32 := idx_lt hRI 0
  obtain ⟨s0, s2, s3⟩ := st_cI0
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI0_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI0_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI0 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 0 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨9, _, to_Z (i := 0) hJ loop_cI0 zc_cZ0 hA hm hpc edge_cI0_cZ0_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨10, _, to_T (i := 0) hJ loop_cI0 tc_cT0 hA hm hpc edge_cI0_cT0_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI1`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI1 (hp : Placed code k) (hJ : Start J) : StepOk k J 17 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI1 (LkAt J 1 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 115).eval (cI1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have h32 := idx_lt hRI 1
  obtain ⟨s0, s2, s3⟩ := st_cI1
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI1_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI1_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cI1 zc_cZ1 hA hm hpc edge_cI1_cZ1_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cI1 tc_cT1 hA hm hpc edge_cI1_cT1_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI2`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI2 (hp : Placed code k) (hJ : Start J) : StepOk k J 22 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI2 (LkAt J 2 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 114).eval (cI2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have h32 := idx_lt hRI 2
  obtain ⟨s0, s2, s3⟩ := st_cI2
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI2_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI2_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI2 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cI2 zc_cZ2 hA hm hpc edge_cI2_cZ2_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cI2 tc_cT2 hA hm hpc edge_cI2_cT2_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI3`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI3 (hp : Placed code k) (hJ : Start J) : StepOk k J 27 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI3 (LkAt J 3 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 112).eval (cI3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have h32 := idx_lt hRI 3
  obtain ⟨s0, s2, s3⟩ := st_cI3
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI3_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI3_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI3 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cI3 zc_cZ3 hA hm hpc edge_cI3_cZ3_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cI3 tc_cT3 hA hm hpc edge_cI3_cT3_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI4`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI4 (hp : Placed code k) (hJ : Start J) : StepOk k J 32 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI4 (LkAt J 4 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 201).eval (cI4.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have h32 := idx_lt hRI 4
  obtain ⟨s0, s2, s3⟩ := st_cI4
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI4_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI4_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI4 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cI4 zc_cZ4 hA hm hpc edge_cI4_cZ4_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cI4 tc_cT4 hA hm hpc edge_cI4_cT4_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI5`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI5 (hp : Placed code k) (hJ : Start J) : StepOk k J 37 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI5 (LkAt J 5 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 113).eval (cI5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 5) :=
    hPd (113, 5) (by decide)
  have h32 := idx_lt hRI 5
  obtain ⟨s0, s2, s3⟩ := st_cI5
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI5_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI5_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI5 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 5 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨34, _, to_Z (i := 5) hJ loop_cI5 zc_cZ5 hA hm hpc edge_cI5_cZ5_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨35, _, to_T (i := 5) hJ loop_cI5 tc_cT5 hA hm hpc edge_cI5_cT5_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI6`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI6 (hp : Placed code k) (hJ : Start J) : StepOk k J 42 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI6 (LkAt J 6 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 113).eval (cI6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    hPd (113, 6) (by decide)
  have h32 := idx_lt hRI 6
  obtain ⟨s0, s2, s3⟩ := st_cI6
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI6_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI6_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI6 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cI6 zc_cZ6 hA hm hpc edge_cI6_cZ6_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cI6 tc_cT6 hA hm hpc edge_cI6_cT6_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI7`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI7 (hp : Placed code k) (hJ : Start J) : StepOk k J 47 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI7 (LkAt J 7 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 113).eval (cI7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    hPd (113, 7) (by decide)
  have h32 := idx_lt hRI 7
  obtain ⟨s0, s2, s3⟩ := st_cI7
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI7_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI7_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI7 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cI7 zc_cZ7 hA hm hpc edge_cI7_cZ7_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cI7 tc_cT7 hA hm hpc edge_cI7_cT7_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cI8`'s step**: past `OnceLock::initialize`, `TABLES.0`'s load or both tables' loads, or a panic. -/
theorem step_cI8 (hp : Placed code k) (hJ : Start J) : StepOk k J 52 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cI8 (LkAt J 8 .I) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hle, hb⟩ := hA.p
  have hix : (Sym.var 113).eval (cI8.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    hPd (113, 8) (by decide)
  have h32 := idx_lt hRI 8
  obtain ⟨s0, s2, s3⟩ := st_cI8
  obtain ⟨r1, x1, a1, w1⟩ := lk_cI8_1
  obtain ⟨r4, x4, a4, w4⟩ := lk_cI8_4
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wI8 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s0 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h), ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cI8 zc_cZ8 hA hm hpc edge_cI8_cZ8_1 r1 x1
      (List.mem_cons_self ..) a1 w1 (by decide) hRI hb hix hle h16
      (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r1 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, _, hpc⟩
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cI8 tc_cT8 hA hm hpc edge_cI8_cT8_4 r4 x4
      (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) a4 w4 (by decide) hRI hb hix
      (eval_hi16 hix h32) hle
      (done_ren hD (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (cells_ren hCl le_rfl (fun _ _ h => gOf_ren_at r4 h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r4 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r4 (by decide)) (by decide) (by decide)⟩)

/-- **`cG0`'s step**: lookup 0 done, lookup 1's first cut, or a panic. -/
theorem step_cG0 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 8 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG0 (LkAt J 0 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 1
  have h32' : J.idx j 1 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG0.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG0.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 115).eval (cG0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG0.envAt k g st.data) = J.gw j 0 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG0 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG0_0
    have hle : J.a.gpow.size ≤ J.idx j 1 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG0.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG0.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 1) hgi hSc hJ loop_cG0 rfl loop_cI1 rfl rfl hA hm hpc edge_cG0_cI1_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨17, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG0_2
    have hle : J.a.gpow.size ≤ J.idx j 1 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG0.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cG0 zc_cZ1 hA hm hpc edge_cG0_cZ1_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG0_5
    have hle : J.a.gpow.size ≤ J.idx j 1 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG0.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cG0 tc_cT1 hA hm hpc edge_cG0_cT1_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG0_6
    have hlt : J.idx j 1 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨13, _, to_G (i := 1) hJ loop_cG0 gc_cG1 hA hm hpc edge_cG0_cG1_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ0`'s step**: lookup 0 done, lookup 1's first cut, or a panic. -/
theorem step_cZ0 (hp : Placed code k) (hJ : Start J) : StepOk k J 9 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ0 (LkAt J 0 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 1
  have h32' : J.idx j 1 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ0.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ0.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 115).eval (cZ0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ0.envAt k g st.data) = J.gw j 0 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ0 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ0_0
    have hlt : J.idx j 1 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨13, _, to_G (i := 1) hJ loop_cZ0 gc_cG1 hA hm hpc edge_cZ0_cG1_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ0.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ0_3
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ0.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cZ0 zc_cZ1 hA hm hpc edge_cZ0_cZ1_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ0_6
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ0.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cZ0 tc_cT1 hA hm hpc edge_cZ0_cT1_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM0`'s step**: lookup 0 done, lookup 1's first cut, or a panic. -/
theorem step_cM0 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 11 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM0 (LkAt J 0 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 1
  have h32' : J.idx j 1 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM0.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM0.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 115).eval (cM0.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 1) :=
    hPd (115, 1) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM0.envAt k g st.data) = J.gw j 0 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM0 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM0_0
    have hlt : J.idx j 1 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨13, _, to_G (i := 1) hJ loop_cM0 gc_cG1 hA hm hpc edge_cM0_cG1_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM0_1
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM0.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM0.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 1) hgi hSc hJ loop_cM0 rfl loop_cI1 rfl rfl hA hm hpc edge_cM0_cI1_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨17, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM0_3
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM0.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 1 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨14, _, to_Z (i := 1) hJ loop_cM0 zc_cZ1 hA hm hpc edge_cM0_cZ1_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM0_6
    have hle : J.a.gpow.size ≤ J.idx j 1 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM0.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨15, _, to_T (i := 1) hJ loop_cM0 tc_cT1 hA hm hpc edge_cM0_cT1_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cG1`'s step**: lookup 1 done, lookup 2's first cut, or a panic. -/
theorem step_cG1 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 13 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG1 (LkAt J 1 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 2
  have h32' : J.idx j 2 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG1.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 114).eval (cG1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG1.envAt k g st.data) = J.gw j 1 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG1 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG1_0
    have hle : J.a.gpow.size ≤ J.idx j 2 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG1.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG1.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 2) hgi hSc hJ loop_cG1 rfl loop_cI2 rfl rfl hA hm hpc edge_cG1_cI2_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨22, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG1_2
    have hle : J.a.gpow.size ≤ J.idx j 2 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG1.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cG1 zc_cZ2 hA hm hpc edge_cG1_cZ2_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG1_5
    have hle : J.a.gpow.size ≤ J.idx j 2 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG1.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cG1 tc_cT2 hA hm hpc edge_cG1_cT2_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG1_6
    have hlt : J.idx j 2 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨18, _, to_G (i := 2) hJ loop_cG1 gc_cG2 hA hm hpc edge_cG1_cG2_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ1`'s step**: lookup 1 done, lookup 2's first cut, or a panic. -/
theorem step_cZ1 (hp : Placed code k) (hJ : Start J) : StepOk k J 14 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ1 (LkAt J 1 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 2
  have h32' : J.idx j 2 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ1.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 114).eval (cZ1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ1.envAt k g st.data) = J.gw j 1 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ1 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ1_0
    have hlt : J.idx j 2 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨18, _, to_G (i := 2) hJ loop_cZ1 gc_cG2 hA hm hpc edge_cZ1_cG2_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ1.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ1_3
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ1.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cZ1 zc_cZ2 hA hm hpc edge_cZ1_cZ2_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ1_6
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ1.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cZ1 tc_cT2 hA hm hpc edge_cZ1_cT2_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM1`'s step**: lookup 1 done, lookup 2's first cut, or a panic. -/
theorem step_cM1 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 16 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM1 (LkAt J 1 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 2
  have h32' : J.idx j 2 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM1.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM1.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 114).eval (cM1.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 2) :=
    hPd (114, 2) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM1.envAt k g st.data) = J.gw j 1 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM1 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM1_0
    have hlt : J.idx j 2 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨18, _, to_G (i := 2) hJ loop_cM1 gc_cG2 hA hm hpc edge_cM1_cG2_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM1_1
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM1.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM1.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 2) hgi hSc hJ loop_cM1 rfl loop_cI2 rfl rfl hA hm hpc edge_cM1_cI2_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨22, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM1_3
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM1.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 2 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨19, _, to_Z (i := 2) hJ loop_cM1 zc_cZ2 hA hm hpc edge_cM1_cZ2_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM1_6
    have hle : J.a.gpow.size ≤ J.idx j 2 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM1.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨20, _, to_T (i := 2) hJ loop_cM1 tc_cT2 hA hm hpc edge_cM1_cT2_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cG2`'s step**: lookup 2 done, lookup 3's first cut, or a panic. -/
theorem step_cG2 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 18 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG2 (LkAt J 2 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 3
  have h32' : J.idx j 3 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG2.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG2.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 112).eval (cG2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG2.envAt k g st.data) = J.gw j 2 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG2 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG2_0
    have hle : J.a.gpow.size ≤ J.idx j 3 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG2.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG2.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 3) hgi hSc hJ loop_cG2 rfl loop_cI3 rfl rfl hA hm hpc edge_cG2_cI3_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨27, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG2_2
    have hle : J.a.gpow.size ≤ J.idx j 3 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG2.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cG2 zc_cZ3 hA hm hpc edge_cG2_cZ3_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG2_5
    have hle : J.a.gpow.size ≤ J.idx j 3 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG2.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cG2 tc_cT3 hA hm hpc edge_cG2_cT3_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG2_6
    have hlt : J.idx j 3 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨23, _, to_G (i := 3) hJ loop_cG2 gc_cG3 hA hm hpc edge_cG2_cG3_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ2`'s step**: lookup 2 done, lookup 3's first cut, or a panic. -/
theorem step_cZ2 (hp : Placed code k) (hJ : Start J) : StepOk k J 19 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ2 (LkAt J 2 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 3
  have h32' : J.idx j 3 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ2.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ2.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 112).eval (cZ2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ2.envAt k g st.data) = J.gw j 2 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ2 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ2_0
    have hlt : J.idx j 3 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨23, _, to_G (i := 3) hJ loop_cZ2 gc_cG3 hA hm hpc edge_cZ2_cG3_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ2.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ2_3
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ2.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cZ2 zc_cZ3 hA hm hpc edge_cZ2_cZ3_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ2_6
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ2.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cZ2 tc_cT3 hA hm hpc edge_cZ2_cT3_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM2`'s step**: lookup 2 done, lookup 3's first cut, or a panic. -/
theorem step_cM2 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 21 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM2 (LkAt J 2 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 3
  have h32' : J.idx j 3 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM2.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM2.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 112).eval (cM2.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 3) :=
    hPd (112, 3) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM2.envAt k g st.data) = J.gw j 2 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM2 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM2_0
    have hlt : J.idx j 3 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨23, _, to_G (i := 3) hJ loop_cM2 gc_cG3 hA hm hpc edge_cM2_cG3_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM2_1
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM2.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM2.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 3) hgi hSc hJ loop_cM2 rfl loop_cI3 rfl rfl hA hm hpc edge_cM2_cI3_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨27, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM2_3
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM2.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 3 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨24, _, to_Z (i := 3) hJ loop_cM2 zc_cZ3 hA hm hpc edge_cM2_cZ3_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM2_6
    have hle : J.a.gpow.size ≤ J.idx j 3 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM2.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨25, _, to_T (i := 3) hJ loop_cM2 tc_cT3 hA hm hpc edge_cM2_cT3_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cG3`'s step**: lookup 3 done, lookup 4's first cut, or a panic. -/
theorem step_cG3 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 23 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG3 (LkAt J 3 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 4
  have h32' : J.idx j 4 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG3.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG3.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.var 201).eval (cG3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have hv : (Sym.load 13 0 8).eval (cG3.envAt k g st.data) = J.gw j 3 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG3
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG3 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG3_0
    have hle : J.a.gpow.size ≤ J.idx j 4 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG3.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG3.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 4) hgi hSc hJ loop_cG3 rfl loop_cI4 rfl rfl hA hm hpc edge_cG3_cI4_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨32, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG3_2
    have hle : J.a.gpow.size ≤ J.idx j 4 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG3.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cG3 zc_cZ4 hA hm hpc edge_cG3_cZ4_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r2 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG3_5
    have hle : J.a.gpow.size ≤ J.idx j 4 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG3.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cG3 tc_cT4 hA hm hpc edge_cG3_cT4_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r5 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG3_6
    have hlt : J.idx j 4 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨28, _, to_G (i := 4) hJ loop_cG3 gc_cG4 hA hm hpc edge_cG3_cG4_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (fun h => absurd rfl h.1),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ3`'s step**: lookup 3 done, lookup 4's first cut, or a panic. -/
theorem step_cZ3 (hp : Placed code k) (hJ : Start J) : StepOk k J 24 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ3 (LkAt J 3 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 4
  have h32' : J.idx j 4 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ3.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ3.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 201).eval (cZ3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have hv : (Sym.load 13 0 8).eval (cZ3.envAt k g st.data) = J.gw j 3 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ3
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ3 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ3_0
    have hlt : J.idx j 4 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨28, _, to_G (i := 4) hJ loop_cZ3 gc_cG4 hA hm hpc edge_cZ3_cG4_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun h => absurd rfl h.1),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ3.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ3_3
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ3.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cZ3 zc_cZ4 hA hm hpc edge_cZ3_cZ4_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ3_6
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ3.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cZ3 tc_cT4 hA hm hpc edge_cZ3_cT4_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM3`'s step**: lookup 3 done, lookup 4's first cut, or a panic. -/
theorem step_cM3 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 26 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM3 (LkAt J 3 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 4
  have h32' : J.idx j 4 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM3.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM3.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.var 201).eval (cM3.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 4) :=
    hPd (201, 4) (by decide)
  have hv : (redS (.var 100) (.var 102)).eval (cM3.envAt k g st.data) = J.gw j 3 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM3
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM3 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM3_0
    have hlt : J.idx j 4 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨28, _, to_G (i := 4) hJ loop_cM3 gc_cG4 hA hm hpc edge_cM3_cG4_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (fun h => absurd rfl h.1),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM3_1
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM3.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM3.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 4) hgi hSc hJ loop_cM3 rfl loop_cI4 rfl rfl hA hm hpc edge_cM3_cI4_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r1 h) (by decide))).mono fun _ h => h.elim (fun h => .inr ⟨32, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM3_3
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM3.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 4 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16 hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨29, _, to_Z (i := 4) hJ loop_cM3 zc_cZ4 hA hm hpc edge_cM3_cZ4_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r3 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM3_6
    have hle : J.a.gpow.size ≤ J.idx j 4 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM3.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨30, _, to_T (i := 4) hJ loop_cM3 tc_cT4 hA hm hpc edge_cM3_cT4_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16 hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_ren hPd (fun _ _ h => gOf_ren_at r6 h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cG5`'s step**: lookup 5 done, lookup 6's first cut, or a panic. -/
theorem step_cG5 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 33 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG5 (LkAt J 5 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 6
  have h32' : J.idx j 6 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG5.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.load 11 12 4).eval (cG5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    row_load loop_cG5.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cG5.envAt k g st.data) = J.gw j 5 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG5
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG5 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG5_0
    have hle : J.a.gpow.size ≤ J.idx j 6 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG5.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG5.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 6) hgi hSc hJ loop_cG5 rfl loop_cI6 rfl rfl hA hm hpc edge_cG5_cI6_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨42, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG5_2
    have hle : J.a.gpow.size ≤ J.idx j 6 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG5.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cG5 zc_cZ6 hA hm hpc edge_cG5_cZ6_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG5_5
    have hle : J.a.gpow.size ≤ J.idx j 6 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG5.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cG5 tc_cT6 hA hm hpc edge_cG5_cT6_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG5_6
    have hlt : J.idx j 6 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨38, _, to_G (i := 6) hJ loop_cG5 gc_cG6 hA hm hpc edge_cG5_cG6_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ5`'s step**: lookup 5 done, lookup 6's first cut, or a panic. -/
theorem step_cZ5 (hp : Placed code k) (hJ : Start J) : StepOk k J 34 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ5 (LkAt J 5 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 6
  have h32' : J.idx j 6 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ5.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 12 4).eval (cZ5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    row_load loop_cZ5.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cZ5.envAt k g st.data) = J.gw j 5 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ5
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ5 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ5_0
    have hlt : J.idx j 6 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨38, _, to_G (i := 6) hJ loop_cZ5 gc_cG6 hA hm hpc edge_cZ5_cG6_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ5.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ5_3
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ5.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cZ5 zc_cZ6 hA hm hpc edge_cZ5_cZ6_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ5_6
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ5.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cZ5 tc_cT6 hA hm hpc edge_cZ5_cT6_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM5`'s step**: lookup 5 done, lookup 6's first cut, or a panic. -/
theorem step_cM5 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 36 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM5 (LkAt J 5 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 6
  have h32' : J.idx j 6 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM5.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM5.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 12 4).eval (cM5.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 6) :=
    row_load loop_cM5.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.1
  have hv : (redS (.var 100) (.var 102)).eval (cM5.envAt k g st.data) = J.gw j 5 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM5
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM5 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM5_0
    have hlt : J.idx j 6 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨38, _, to_G (i := 6) hJ loop_cM5 gc_cG6 hA hm hpc edge_cM5_cG6_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM5_1
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM5.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM5.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 6) hgi hSc hJ loop_cM5 rfl loop_cI6 rfl rfl hA hm hpc edge_cM5_cI6_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_one ((gOf_svIs x1 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨42, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM5_3
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM5.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 6 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨39, _, to_Z (i := 6) hJ loop_cM5 zc_cZ6 hA hm hpc edge_cM5_cZ6_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM5_6
    have hle : J.a.gpow.size ≤ J.idx j 6 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM5.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨40, _, to_T (i := 6) hJ loop_cM5 tc_cT6 hA hm hpc edge_cM5_cT6_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cG6`'s step**: lookup 6 done, lookup 7's first cut, or a panic. -/
theorem step_cG6 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 38 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG6 (LkAt J 6 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 7
  have h32' : J.idx j 7 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG6.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG6.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.load 11 16 4).eval (cG6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    row_load loop_cG6.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cG6.envAt k g st.data) = J.gw j 6 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG6
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG6 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG6_0
    have hle : J.a.gpow.size ≤ J.idx j 7 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG6.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG6.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 7) hgi hSc hJ loop_cG6 rfl loop_cI7 rfl rfl hA hm hpc edge_cG6_cI7_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨47, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG6_2
    have hle : J.a.gpow.size ≤ J.idx j 7 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG6.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cG6 zc_cZ7 hA hm hpc edge_cG6_cZ7_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG6_5
    have hle : J.a.gpow.size ≤ J.idx j 7 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG6.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cG6 tc_cT7 hA hm hpc edge_cG6_cT7_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG6_6
    have hlt : J.idx j 7 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨43, _, to_G (i := 7) hJ loop_cG6 gc_cG7 hA hm hpc edge_cG6_cG7_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun _ => (gOf_ren_at r6 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ6`'s step**: lookup 6 done, lookup 7's first cut, or a panic. -/
theorem step_cZ6 (hp : Placed code k) (hJ : Start J) : StepOk k J 39 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ6 (LkAt J 6 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 7
  have h32' : J.idx j 7 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ6.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ6.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 16 4).eval (cZ6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    row_load loop_cZ6.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hv : (Sym.load 13 0 8).eval (cZ6.envAt k g st.data) = J.gw j 6 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ6
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ6 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ6_0
    have hlt : J.idx j 7 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨43, _, to_G (i := 7) hJ loop_cZ6 gc_cG7 hA hm hpc edge_cZ6_cG7_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ6.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ6_3
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ6.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cZ6 zc_cZ7 hA hm hpc edge_cZ6_cZ7_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ6_6
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ6.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cZ6 tc_cT7 hA hm hpc edge_cZ6_cT7_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM6`'s step**: lookup 6 done, lookup 7's first cut, or a panic. -/
theorem step_cM6 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 41 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM6 (LkAt J 6 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 7
  have h32' : J.idx j 7 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM6.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM6.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 16 4).eval (cM6.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 7) :=
    row_load loop_cM6.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.1
  have hv : (redS (.var 100) (.var 102)).eval (cM6.envAt k g st.data) = J.gw j 6 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM6
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM6 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM6_0
    have hlt : J.idx j 7 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨43, _, to_G (i := 7) hJ loop_cM6 gc_cG7 hA hm hpc edge_cM6_cG7_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun _ => (gOf_svIs x0 (by decide)).trans hsz'),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM6_1
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM6.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM6.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 7) hgi hSc hJ loop_cM6 rfl loop_cI7 rfl rfl hA hm hpc edge_cM6_cI7_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_one ((gOf_svIs x1 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨47, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM6_3
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM6.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 7 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨44, _, to_Z (i := 7) hJ loop_cM6 zc_cZ7 hA hm hpc edge_cM6_cZ7_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM6_6
    have hle : J.a.gpow.size ≤ J.idx j 7 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM6.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨45, _, to_T (i := 7) hJ loop_cM6 tc_cT7 hA hm hpc edge_cM6_cT7_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cG7`'s step**: lookup 7 done, lookup 8's first cut, or a panic. -/
theorem step_cG7 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 43 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG7 (LkAt J 7 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 8
  have h32' : J.idx j 8 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, -, hsz, hks, hksR⟩ := gpow_loads hJ loop_cG7.toRowCut rfl hA hC
  have hsz' : (Sym.var 100).eval (cG7.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hF.2 ⟨by decide, by decide⟩
  have hix : (Sym.load 11 20 4).eval (cG7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    row_load loop_cG7.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.2
  have hv : (Sym.load 13 0 8).eval (cG7.envAt k g st.data) = J.gw j 7 := load13 rfl hF.1
  obtain ⟨s1, s3, s4⟩ := st_cG7
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG7 ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s1 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s3 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      ?_, trivial⟩
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, rs, w⟩ := lk_cG7_0
    have hle : J.a.gpow.size ≤ J.idx j 8 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.1)
    have hun := unbuilt_leaf hJ loop_cG7.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cG7.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 8) hgi hSc hJ loop_cG7 rfl loop_cI8 rfl rfl hA hm hpc edge_cG7_cI8_0 r0 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨52, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r2, x2, a, w⟩ := lk_cG7_2
    have hle : J.a.gpow.size ≤ J.idx j 8 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1)
    have hb := (once_cond hJ loop_cG7.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cG7 zc_cZ8 hA hm hpc edge_cG7_cZ8_2
      r2 x2 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r2 h) (by decide)) ((gOf_svIs x2 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r2 h) (by decide))
        (pend_one ((gOf_svIs x2 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r2 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r5, x5, a, w⟩ := lk_cG7_5
    have hle : J.a.gpow.size ≤ J.idx j 8 := of_decide_eq_true ((leCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1)
    have hb := (once_cond hJ loop_cG7.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cG7 tc_cT8 hA hm hpc edge_cG7_cT8_5
      r5 x5 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r5 h) (by decide)) ((gOf_svIs x5 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r5 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r5 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cG7_6
    have hlt : J.idx j 8 < J.a.gpow.size := Nat.lt_of_not_le (of_decide_eq_false ((leCond_eval hsz' hix hsz h32').symm.trans hc.1))
    refine .done _ (.inr ⟨48, _, to_G (i := 8) hJ loop_cG7 gc_cG8 hA hm hpc edge_cG7_cG8_6
      r6 x6 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        (pend_one ((gOf_svIs x6 (by decide)).trans hix))
        (fun h => absurd h.2 (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cZ7`'s step**: lookup 7 done, lookup 8's first cut, or a panic. -/
theorem step_cZ7 (hp : Placed code k) (hJ : Start J) : StepOk k J 44 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ7 (LkAt J 7 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 8
  have h32' : J.idx j 8 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cZ7.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cZ7.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 20 4).eval (cZ7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    row_load loop_cZ7.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.2
  have hv : (Sym.load 13 0 8).eval (cZ7.envAt k g st.data) = J.gw j 7 := load13 rfl hF.1
  obtain ⟨s2, s4, s5⟩ := st_cZ7
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ7 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cZ7_0
    have hlt : J.idx j 8 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨48, _, to_G (i := 8) hJ loop_cZ7 gc_cG8 hA hm hpc edge_cZ7_cG8_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun h => absurd h.2 (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨_, hc, _⟩
    exact ((once_cond hJ loop_cZ7.toRowCut hC hc.1).2 rfl hF.2.1.2).elim
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cZ7_3
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cZ7.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cZ7 zc_cZ8 hA hm hpc edge_cZ7_cZ8_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cZ7_6
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cZ7.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cZ7 tc_cT8 hA hm hpc edge_cZ7_cT8_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

/-- **`cM7`'s step**: lookup 7 done, lookup 8's first cut, or a panic. -/
theorem step_cM7 (hp : Placed code k) (hJ : Start J) {Sc : Nat} (hgi : GPowInitSpec J.rt Sc)
    (hSc : Sc + 8 ≤ J.S) : StepOk k J 46 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM7 (LkAt J 7 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hC := hRI.1.1
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have h32 := idx_lt hRI 8
  have h32' : J.idx j 8 < 2 ^ 64 := by omega
  obtain ⟨gb, hgb, hl48, hsz, hks, hksR⟩ := gpow_loads hJ loop_cM7.toRowCut rfl hA hC
  have hsz' : (Sym.load 7 48 8).eval (cM7.envAt k g st.data) = BitVec.ofNat 64 J.a.gpow.size := hl48
  have hix : (Sym.load 11 20 4).eval (cM7.envAt k g st.data) = BitVec.ofNat 64 (J.idx j 8) :=
    row_load loop_cM7.toRowCut hJ rfl hA h22 hRI.1.2.2.2.2.2.2.2 (by decide) hRI.1.2.2.2.2.2.2.1.2.2.2.2.2
  have hv : (redS (.var 100) (.var 102)).eval (cM7.envAt k g st.data) = J.gw j 7 := redS_word hF
  obtain ⟨s2, s4, s5⟩ := st_cM7
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM7 ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_,
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s2 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_,
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s4 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      fun st' ⟨hm, _, hpc⟩ => (stop_leaf hp hA rfl hm s5 (.inr rfl) hpc).mono fun _ h => .inl (.inr h),
      ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r0, x0, a, w⟩ := lk_cM7_0
    have hlt : J.idx j 8 < J.a.gpow.size := of_decide_eq_true ((gtCond_eval hsz' hix hsz h32').symm.trans hc.1)
    refine .done _ (.inr ⟨48, _, to_G (i := 8) hJ loop_cM7 gc_cG8 hA hm hpc edge_cM7_cG8_0
      r0 x0 (by decide) a w (by decide) hRI hix hlt hgb hks hksR
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r0 h) (by decide)) ((gOf_svIs x0 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r0 h) (by decide))
        (pend_one ((gOf_svIs x0 (by decide)).trans hix))
        (fun h => absurd h.2 (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r0 (by decide)) (by decide) (by decide)⟩)
  · intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨r1, x1, rs, w⟩ := lk_cM7_1
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.1))
    have hun := unbuilt_leaf hJ loop_cM7.toRowCut hA hm (writesWithin_widen w le_rfl (by decide))
      ((once_cond hJ loop_cM7.toRowCut hC hc.1).2 rfl)
    exact (to_I (i := 8) hgi hSc hJ loop_cM7 rfl loop_cI8 rfl rfl hA hm hpc edge_cM7_cI8_1 r1 rs w
      (by decide) hRI hun hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r1 h) (by decide)) ((gOf_svIs x1 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r1 h) (by decide))
        (pend_one ((gOf_svIs x1 (by decide)).trans hix))).mono fun _ h => h.elim (fun h => .inr ⟨52, _, h,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r1 (by decide)) (by decide) (by decide)⟩) fun h => .inl (.inr h)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r3, x3, a, w⟩ := lk_cM7_3
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.1))
    have hb := (once_cond hJ loop_cM7.toRowCut hC hc.2.2.1).1 rfl
    have h16 : J.idx j 8 < 2 ^ 16 := of_decide_eq_true ((hi16_cond (eval_hi16L hix h32) h32).symm.trans hc.2.1)
    refine .done _ (.inr ⟨49, _, to_Z (i := 8) hJ loop_cM7 zc_cZ8 hA hm hpc edge_cM7_cZ8_3
      r3 x3 (by decide) a w (by decide) hRI hb hix hle h16
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r3 h) (by decide)) ((gOf_svIs x3 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r3 h) (by decide))
        (pend_one ((gOf_svIs x3 (by decide)).trans hix)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r3 (by decide)) (by decide) (by decide)⟩)
  · intro st' ⟨hm, hc, hpc⟩
    obtain ⟨r6, x6, a, w⟩ := lk_cM7_6
    have hle : J.a.gpow.size ≤ J.idx j 8 := Nat.le_of_not_lt (of_decide_eq_false ((gtCond_eval hsz' hix hsz h32').symm.trans hc.2.2.2.2.1))
    have hb := (once_cond hJ loop_cM7.toRowCut hC hc.2.2.2.1).1 rfl
    refine .done _ (.inr ⟨50, _, to_T (i := 8) hJ loop_cM7 tc_cT8 hA hm hpc edge_cM7_cT8_6
      r6 x6 (by decide) (by decide) a w (by decide) hRI hb hix (eval_hi16L hix h32) hle
        (done_succ (done_ren hD (fun _ _ h => gOf_ren_at r6 h) (by decide)) ((gOf_svIs x6 (by decide)).trans hv))
        (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r6 h) (by decide))
        pend_nil,
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r6 (by decide)) (by decide) (by decide)⟩)

end

end

end ProverAsm.Layout.FillJob.Jump
