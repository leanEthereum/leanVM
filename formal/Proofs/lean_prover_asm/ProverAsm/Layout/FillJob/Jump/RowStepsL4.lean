module

public import ProverAsm.Layout.FillJob.Jump.RowStepsO

/-!
# `JUMP`'s row loop: lookup 4's steps

After lookup 4 (`of`'s `g_at`, in its slot `48(%rsp)`) the walks of `cG4`, `cZ4` and `cM4` compute `od`'s cell's
index `fp + od` as a `u32` (`odS`): past the pages' count the cell is the zero cell and the walk goes on to the cell's
load (`cC3`, `to_C3`); else to the page's load (`cC2`, `to_C2`). The edges' ghosts are the checks `lk_cX4_n` of
`Jump.Walks`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (addU32)
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff)

@[expose] public section

/-- `fp + od` as a `u32`, the cell `od`'s index. -/
abbrev odS : Sym := .bin .add .W32 (.var 115) (.var 112)

/-- The test that `od`'s cell's page is past the pages' count. -/
abbrev pgS : SBool := .not (.cmp .ult .W64 (hi16L odS) (.load 6 16 8))

theorem loop_cC2 : LoopCut cC2 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩
theorem loop_cC3 : LoopCut cC3 := ⟨⟨rfl, rfl, rfl, by decide, by decide⟩, rfl, rfl, rfl, by decide, by decide⟩

/-- **`fp + od` as a `u32`** (`odS`), from `fp` and `od`, both `u32`s. -/
theorem eval_odS [Kraken.Labels] {env : Env} {x y : Nat} (h115 : env.vars 115 = BitVec.ofNat 64 x)
    (h112 : env.vars 112 = BitVec.ofNat 64 y) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    odS.eval env = BitVec.ofNat 64 (addU32 x y) := by
  have hx64 : x % 2 ^ 64 = x := Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))
  have hy64 : y % 2 ^ 64 = y := Nat.mod_eq_of_lt (Nat.lt_trans hy (by decide))
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, h115, h112, BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, addU32, hx64, hy64, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

section
variable [Host] {k : Nat} {J : Job}

/-- **Lookup 4's leaf at `od`'s cell's load, the zero cell** (`cC3`, the page past the pages' count), given the
ghosts it keeps (`R`, with `lkKeep`) and its ghosts: the slot `205` lookup 4's value `vS`, `od`'s index, the pages'
count. -/
theorem to_C3 (hJ : Start J) {A : Cut2} (hcA : LoopCut A) (h6 : A.rs[6]? = some (23, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + cC3.i)) (hok : edgeOk2 (mkσ edgeCap [] A cC3 S) A cC3 13 S dirtyAll = true)
    {R : List (Nat × Nat)} (hR : svIs (mkσ edgeCap [] A cC3 S) (ren R) = true) {vS : Sym}
    (hX : svIs (mkσ edgeCap [] A cC3 S) [(35, .label unwrittenCellLabel), (205, vS), (112, odS), (101, .load 6 16 8)] = true)
    (hal : alNew (mkσ edgeCap [] A cC3 S) cC3 = true) (hwb : writesWithin S [(0, 8, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (h115 : g 115 = BitVec.ofNat 64 (J.idx j 1)) (h112 : g 112 = BitVec.ofNat 64 (J.idx j 3))
    (hc : pgS.eval (A.envAt k g st.data) = true) (hv : vS.eval (A.envAt k g st.data) = J.gw j 4)
    (hD : Done J j 4 (gOf (mkσ edgeCap [] A cC3 S) (A.envAt k g st.data)))
    (hCl : Cells J j 1 (gOf (mkσ edgeCap [] A cC3 S) (A.envAt k g st.data)))
    (hPd : Pend J j (cPend 3) (gOf (mkσ edgeCap [] A cC3 S) (A.envAt k g st.data))) :
    At2 k J.m0 8 J.Out H0 cC3 (CAt J 3) (gOf (mkσ edgeCap [] A cC3 S) (A.envAt k g st.data)) st' := by
  set σ := mkσ edgeCap [] A cC3 S
  set E := A.envAt k g st.data
  have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have ek : ∀ x ∈ lkKeep, gOf σ E x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨pb, -, hsz, hsz64, -, -⟩ := pages_loads hJ hcA.toRowCut h6 hA hC
  have hod : odS.eval E = BitVec.ofNat 64 (J.cidx j 1) := eval_odS h115 h112 (idx_lt hRI 1) (idx_lt hRI 3)
  have hhi : (hi16L odS).eval E = BitVec.ofNat 64 (J.cidx j 1 / 2 ^ 16) :=
    eval_hi16L hod (Nat.mod_lt _ (by decide))
  have hc32 : J.cidx j 1 / 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hge : J.a.mem.pages.size ≤ J.cidx j 1 / 2 ^ 16 :=
    of_decide_eq_true ((notUlt_eval (b := .load 6 16 8) hhi hsz hc32 hsz64).symm.trans hc)
  have e35 : gOf σ E 35 = addrOf unwrittenCellLabel := 
    gOf_svIs hX (x := 35) (e := .label unwrittenCellLabel) (List.mem_cons_self ..)
  obtain ⟨hznw, hzrd, hzld⟩ := zero_leaf hJ hcA.toRowCut hA hm hwf h22 e35 hge
  refine row_next hcA.toRowCut rowCut_cC3 hA hm hpc hok hkp
    (fresh13 hJ rowCut_cC3 fr_cC3 rfl rfl (by decide) (by decide) hk' ((ek 17 (by decide)).trans h17)
      ((ek 22 (by decide)).trans h22) hznw hzrd)
    (aliases_lk hcA loop_cC3 hA hal (ek 33 (by decide)) (ek 200 (by decide)))
    (bounds_row hA hcA.bounds rfl hcA.r0 rfl hcA.r9 rfl (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide)))
    ⟨j, rowIn_leaf hJ hcA.toRowCut hA hm hwb hkp (rowG_ren hR hkR) hRI,
      done_succ hD ((gOf_svIs hX (x := 205) (e := vS)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hv), hCl, hPd,
      fun h => absurd h (by decide), fun _ => hzld,
      fun _ => (gOf_svIs hX (x := 101) (e := .load 6 16 8)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))).trans hsz⟩

/-- **Lookup 4's leaf at `od`'s cell's page's load** (`cC2`, the page below the pages' count), given the ghosts it
keeps (`R`, with `lkKeep`) and its ghosts: the slot `205` lookup 4's value `vS`, `od`'s index, the page's address,
the pages' count. -/
theorem to_C2 (hJ : Start J) {A : Cut2} (hcA : LoopCut A) (h6 : A.rs[6]? = some (23, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + cC2.i)) (hok : edgeOk2 (mkσ edgeCap [] A cC2 S) A cC2 13 S dirtyAll = true)
    {R : List (Nat × Nat)} (hR : svIs (mkσ edgeCap [] A cC2 S) (ren R) = true) {vS : Sym}
    (hX : svIs (mkσ edgeCap [] A cC2 S) [(35, .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16L odS) (.lit 8))),
      (205, vS), (112, odS), (101, .load 6 16 8)] = true)
    (hal : alNew (mkσ edgeCap [] A cC2 S) cC2 = true) (hwb : writesWithin S [(0, 8, bufOff + 8)] = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (h115 : g 115 = BitVec.ofNat 64 (J.idx j 1)) (h112 : g 112 = BitVec.ofNat 64 (J.idx j 3))
    (hc : pgS.eval (A.envAt k g st.data) = false) (hv : vS.eval (A.envAt k g st.data) = J.gw j 4)
    (hD : Done J j 4 (gOf (mkσ edgeCap [] A cC2 S) (A.envAt k g st.data)))
    (hCl : Cells J j 1 (gOf (mkσ edgeCap [] A cC2 S) (A.envAt k g st.data)))
    (hPd : Pend J j (cPend 2) (gOf (mkσ edgeCap [] A cC2 S) (A.envAt k g st.data))) :
    At2 k J.m0 8 J.Out H0 cC2 (CAt J 2) (gOf (mkσ edgeCap [] A cC2 S) (A.envAt k g st.data)) st' := by
  set σ := mkσ edgeCap [] A cC2 S
  set E := A.envAt k g st.data
  have hwf := writesWithin_widen hwb le_rfl (show bufOff + 8 ≤ frameSize + 8 by decide)
  have ek : ∀ x ∈ lkKeep, gOf σ E x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h22 : g 22 = addrOf gPowTablesLabel := hC.2.2 22 (by decide)
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨pb, hpb, hsz, hsz64, hpnw, hpg⟩ := pages_loads hJ hcA.toRowCut h6 hA hC
  have hod : odS.eval E = BitVec.ofNat 64 (J.cidx j 1) := eval_odS h115 h112 (idx_lt hRI 1) (idx_lt hRI 3)
  have hhi : (hi16L odS).eval E = BitVec.ofNat 64 (J.cidx j 1 / 2 ^ 16) :=
    eval_hi16L hod (Nat.mod_lt _ (by decide))
  have hc32 : J.cidx j 1 / 2 ^ 16 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  have hlt : J.cidx j 1 / 2 ^ 16 < J.a.mem.pages.size :=
    Nat.lt_of_not_le (of_decide_eq_false ((notUlt_eval (b := .load 6 16 8) hhi hsz hc32 hsz64).symm.trans hc))
  obtain ⟨hprd, hpby⟩ := hpg _ hlt
  have e35 : gOf σ E 35 = pb + BitVec.ofNat 64 (8 * (J.cidx j 1 / 2 ^ 16)) :=
    (gOf_svIs hX (x := 35) (e := .bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (hi16L odS) (.lit 8)))
      (List.mem_cons_self ..)).trans (eval_key hpb hhi)
  refine row_next hcA.toRowCut rowCut_cC2 hA hm hpc hok hkp
    (fresh13 hJ rowCut_cC2 (by decide) rfl rfl (by decide) (by decide) hk' ((ek 17 (by decide)).trans h17)
      ((ek 22 (by decide)).trans h22) (by rw [e35]; exact sub_noWrap hpnw (by decide) (by omega))
      (by rw [e35]; exact hprd))
    (aliases_lk hcA loop_cC2 hA hal (ek 33 (by decide)) (ek 200 (by decide)))
    (bounds_row hA hcA.bounds rfl hcA.r0 rfl hcA.r9 rfl (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide)))
    ⟨j, rowIn_leaf hJ hcA.toRowCut hA hm hwb hkp (rowG_ren hR hkR) hRI,
      done_succ hD ((gOf_svIs hX (x := 205) (e := vS)
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))).trans hv), hCl, hPd,
      fun _ => ⟨1, .inr (.inl ⟨rfl, (gOf_svIs hX (x := 112) (e := odS)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).trans hod⟩), rfl, hlt,
        ld_leaf hJ hcA.toRowCut hA hm hwf h22 e35 hprd hpby⟩,
      fun h => absurd h (by decide),
      fun _ => (gOf_svIs hX (x := 101) (e := .load 6 16 8)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))).trans hsz⟩

/-- **`cG4`'s step**: lookup 4 done, to `od`'s cell's load or its page's. -/
theorem step_cG4 (hp : Placed code k) (hJ : Start J) : StepOk k J 28 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cG4 (LkAt J 4 .G) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hv : (Sym.load 13 0 8).eval (cG4.envAt k g st.data) = J.gw j 4 := load13 rfl hF.1
  have h115 := hPd (115, 1) (by decide)
  have h112 := hPd (112, 3) (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG4 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨r, x, a, w⟩ := lk_cG4_0
    exact .done _ (.inr ⟨5, _, to_C3 hJ loop_cG4 rfl hA hm hpc edge_cG4_cC3_0 r x a w (by decide) hRI h115 h112
      hc.1 hv (done_ren hD (fun _ _ h => gOf_ren_at r h) (by decide))
      (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r (by decide))
        (by decide) (by decide)⟩)
  · obtain ⟨r, x, a, w⟩ := lk_cG4_1
    exact .done _ (.inr ⟨4, _, to_C2 hJ loop_cG4 rfl hA hm hpc edge_cG4_cC2_1 r x a w (by decide) hRI h115 h112
      hc.1 hv (done_ren hD (fun _ _ h => gOf_ren_at r h) (by decide))
      (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r (by decide))
        (by decide) (by decide)⟩)

/-- **`cZ4`'s step**: lookup 4 done, to `od`'s cell's load or its page's. -/
theorem step_cZ4 (hp : Placed code k) (hJ : Start J) : StepOk k J 29 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cZ4 (LkAt J 4 .Z) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hv : (Sym.load 13 0 8).eval (cZ4.envAt k g st.data) = J.gw j 4 := load13 rfl hF.1
  have h115 := hPd (115, 1) (by decide)
  have h112 := hPd (112, 3) (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wZ4 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨r, x, a, w⟩ := lk_cZ4_0
    exact .done _ (.inr ⟨5, _, to_C3 hJ loop_cZ4 rfl hA hm hpc edge_cZ4_cC3_0 r x a w (by decide) hRI h115 h112
      hc.1 hv (done_ren hD (fun _ _ h => gOf_ren_at r h) (by decide))
      (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r (by decide))
        (by decide) (by decide)⟩)
  · obtain ⟨r, x, a, w⟩ := lk_cZ4_1
    exact .done _ (.inr ⟨4, _, to_C2 hJ loop_cZ4 rfl hA hm hpc edge_cZ4_cC2_1 r x a w (by decide) hRI h115 h112
      hc.1 hv (done_ren hD (fun _ _ h => gOf_ren_at r h) (by decide))
      (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r (by decide))
        (by decide) (by decide)⟩)

/-- **`cM4`'s step**: lookup 4 done, to `od`'s cell's load or its page's. -/
theorem step_cM4 (hp : Placed code k) (hJ : Start J) : StepOk k J 31 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cM4 (LkAt J 4 .M) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hF⟩ := hA.p
  have hv : (redS (.var 100) (.var 102)).eval (cM4.envAt k g st.data) = J.gw j 4 := redS_word hF
  have h115 := hPd (115, 1) (by decide)
  have h112 := hPd (112, 3) (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM4 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨r, x, a, w⟩ := lk_cM4_0
    exact .done _ (.inr ⟨5, _, to_C3 hJ loop_cM4 rfl hA hm hpc edge_cM4_cC3_0 r x a w (by decide) hRI h115 h112
      hc.1 hv (done_ren hD (fun _ _ h => gOf_ren_at r h) (by decide))
      (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r (by decide))
        (by decide) (by decide)⟩)
  · obtain ⟨r, x, a, w⟩ := lk_cM4_1
    exact .done _ (.inr ⟨4, _, to_C2 hJ loop_cM4 rfl hA hm hpc edge_cM4_cC2_1 r x a w (by decide) hRI h115 h112
      hc.1 hv (done_ren hD (fun _ _ h => gOf_ren_at r h) (by decide))
      (cells_ren hCl (by decide) (fun _ _ h => gOf_ren_at r h) (by decide))
      (pend_ren hPd (fun _ _ h => gOf_ren_at r h) (by decide)),
      mu_lt_row (by decide) (.inl (by decide)) (by decide) (.inl (by decide)) (gOf_ren_at r (by decide))
        (by decide) (by decide)⟩)

end

end

end ProverAsm.Layout.FillJob.Jump
