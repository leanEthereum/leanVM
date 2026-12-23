module

public import ProverAsm.Layout.FillJob.Jump.RowStepsKit
public meta import ProverAsm.Layout.FillJob.Jump.RowStepsKit
public meta import ProverAsm.Layout.FillJob.Jump.Walks

/-!
# `JUMP`'s row loop: the steps of `Memory::cell`'s page loads

At a page's load (`cC0`, `cC2`, `cC4`, `node 2`, `4`, `6`) the page is `Memory`'s `pages[c / 2^16]`, nonzero, so the
cell is at the page plus `32 (c mod 2^16)` (`eval_cellS`), bytes the claims read whose low limb's word is `cw j k`;
the walk goes on to the cell's load (`cC1`, `cC3`, `cC5`). From `cC0` it also loads the row's `od` and `of` from its
`Op` into R12 and `16(%rsp)`.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)

@[expose] public section

theorem rowCut_cC0 : RowCut cC0 := ⟨rfl, rfl, rfl, by decide, by decide⟩
theorem rowCut_cC1 : RowCut cC1 := ⟨rfl, rfl, rfl, by decide, by decide⟩
theorem rowCut_cC2 : RowCut cC2 := ⟨rfl, rfl, rfl, by decide, by decide⟩
theorem rowCut_cC3 : RowCut cC3 := ⟨rfl, rfl, rfl, by decide, by decide⟩
theorem rowCut_cC4 : RowCut cC4 := ⟨rfl, rfl, rfl, by decide, by decide⟩
theorem rowCut_cC5 : RowCut cC5 := ⟨rfl, rfl, rfl, by decide, by decide⟩

/-! ## The edges' decidable facts -/

theorem sv_cC0 : svIs (mkσ [] cC0 cC1 wC0.S0) [(112, .load 12 8 4), (201, .load 12 12 4),
    (101, cellS (.var 101)), (35, cellS (.var 101))] = true := by heavy_decide
theorem kp_cC0 : svKeep (mkσ [] cC0 cC1 wC0.S0) (rowG ++ [200, 113, 114, 115]) = true := by heavy_decide
theorem keep_cC0 : keepOk (mkσ [] cC0 cC1 wC0.S0) = true := by heavy_decide
theorem wb_cC0 : writesWithin wC0.S0 [(0, 8, bufOff + 8)] = true := by heavy_decide
theorem al_cC0 : cC0.S.aliases.lookup (.var 200) = some (11, 0) := by heavy_decide

theorem sv_cC2 : svIs (mkσ [] cC2 cC3 wC2.S0) [(106, cellS (.var 112)), (35, cellS (.var 112))] = true := by
  heavy_decide
theorem kp_cC2 : svKeep (mkσ [] cC2 cC3 wC2.S0)
    (rowG ++ [200, 101, 112, 113, 114, 115, 201, 205, 206, 207, 208, 209, 228]) = true := by heavy_decide
theorem keep_cC2 : keepOk (mkσ [] cC2 cC3 wC2.S0) = true := by heavy_decide
theorem wb_cC2 : writesWithin wC2.S0 [(0, 8, bufOff + 8)] = true := by heavy_decide
theorem al_cC2 : cC2.S.aliases.lookup (.var 200) = some (11, 0) := by heavy_decide

theorem sv_cC4 : svIs (mkσ [] cC4 cC5 wC4.S0) [(101, cellS (.var 115)), (35, cellS (.var 115))] = true := by
  heavy_decide
theorem kp_cC4 : svKeep (mkσ [] cC4 cC5 wC4.S0)
    (rowG ++ [200, 112, 113, 114, 115, 201, 205, 206, 207, 208, 209, 227, 228]) = true := by heavy_decide
theorem keep_cC4 : keepOk (mkσ [] cC4 cC5 wC4.S0) = true := by heavy_decide
theorem wb_cC4 : writesWithin wC4.S0 [(0, 8, bufOff + 8)] = true := by heavy_decide
theorem al_cC4 : cC4.S.aliases.lookup (.var 200) = some (11, 0) := by heavy_decide

theorem fr_cC1 : ∀ r < cC1.rs.length, r ∉ cC1.ro → r = 0 ∨ r = 5 := by decide
theorem fr_cC3 : ∀ r < cC3.rs.length, r ∉ cC3.ro → r = 0 ∨ r = 5 := by decide
theorem fr_cC5 : ∀ r < cC5.rs.length, r ∉ cC5.ro → r = 0 ∨ r = 5 := by decide

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
theorem wf_of_wb {S : SState} (h : writesWithin S [(0, 8, bufOff + 8)] = true) :
    writesWithin S [(0, 8, frameSize + 8)] = true := by
  simp only [writesWithin, List.all_eq_true, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h ⊢
  exact fun w hw => ⟨⟨(h w hw).1.1, (h w hw).1.2⟩, by have := (h w hw).2; simp only [bufOff, frameSize] at this ⊢; omega⟩

/-- **`cC0`'s step**: to `cC1`, the cell's load. -/
theorem step_cC0 (hp : Placed code k) (hJ : Start J) : StepOk k J 2 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC0 (CAt J 0) g st at hA
  obtain ⟨j, hRI, -, -, hPd, hev, -, -⟩ := hA.p
  obtain ⟨cx, hcx, hcx0, hpgs, hLd⟩ := hev (by decide)
  obtain rfl : cx = 0 := hcx0
  have h101 : g 101 = BitVec.ofNat 64 (J.cidx j 0) := by
    rcases hcx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · cases h
    · cases h
  have hkg := hRI.1.1.2.2
  have h22 : g 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have hOp := hRI.1.2.2.2.2.2.2.2
  rw [hRI.2.2] at hOp
  obtain ⟨hmap48, -, -, -, hod, hof⟩ := hOp
  obtain ⟨hp0, hanw, hrd, hby⟩ := cell_facts hJ hpgs
  have hcell := eval_cellS (x := .var 101) (load13 (c := cC0) (k := k) rfl hLd) hp0 h101
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have ek := fun x (hx : x ∈ rowG ++ [200, 113, 114, 115]) => gOf_svKeep kp_cC0 hx (c := cC0) (kk := k) (g := g)
    (d := st.data)
  have e101 := (gOf_svIs sv_cC0 (x := 101) (e := cellS (.var 101)) (by decide)).trans hcell
  have e35 := (gOf_svIs sv_cC0 (x := 35) (e := cellS (.var 101)) (by decide)).trans hcell
  have e17 := gOf_keep keep_cC0 (c := cC0) (kk := k) (g := g) (d := st.data) (x := 17) (by decide)
  have e22 := gOf_keep keep_cC0 (c := cC0) (kk := k) (g := g) (d := st.data) (x := 22) (by decide)
  have e26 := gOf_keep keep_cC0 (c := cC0) (kk := k) (g := g) (d := st.data) (x := 26) (by decide)
  refine .done _ (.inr ⟨3, gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data), ?_,
    mu_lt_row (by decide) (by decide) (by decide) (by decide) (ek 27 (by decide)) (by decide) (by decide)⟩)
  refine row_next rowCut_cC0 rowCut_cC1 hA hm hpc edge_cC0_cC1_0 keep_cC0
    (fresh13 hJ rowCut_cC1 fr_cC1 rfl rfl (by decide) (by decide) hk' (e17.trans h17) (e22.trans h22)
      (by rw [e35]; exact hanw) (by rw [e35]; exact hrd))
    ?_ (bounds_row hA rfl rfl rfl rfl rfl rfl (ek 27 (by decide)) e17 e26) ?_
  · intro q hq
    simp only [show cC1.aliases = [(.var 200, 11, 0), (.var 101, 13, 0)] from rfl, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_keep hA (e := .var 200) (r := 11) (o := 0) al_cC0 rfl rfl (ek 33 (by decide))
        (by rw [eval_var_envAt, eval_var_envAt, ek 200 (by decide)])
    · exact alias_new (c := cC1) (r := 13) rfl (by rw [eval_var_envAt, e101, e35])
  refine ⟨j, rowIn_leaf hJ rowCut_cC0 hA hm wb_cC0 keep_cC0 (svKeep_sub kp_cC0) hRI,
    fun i hi => absurd hi (by simp), ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_, fun h => absurd h (by decide),
    fun _ => ld_leaf hJ rowCut_cC0 hA hm (wf_of_wb wb_cC0) h22 e35 hrd hby, fun h => absurd h (by decide)⟩
  intro q hq
  simp only [cPend, pend5, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · rw [ek 113 (by decide)]; exact hPd (113, 0) (by decide)
  · rw [ek 115 (by decide)]; exact hPd (115, 1) (by decide)
  · rw [ek 114 (by decide)]; exact hPd (114, 2) (by decide)
  · exact (gOf_svIs sv_cC0 (x := 112) (e := .load 12 8 4) (by decide)).trans
      (op4 rowCut_cC0 rfl (by decide) hA hmap48 (by decide) hod)
  · exact (gOf_svIs sv_cC0 (x := 201) (e := .load 12 12 4) (by decide)).trans
      (op4 rowCut_cC0 rfl (by decide) hA hmap48 (by decide) hof)

/-- **`cC2`'s step**: to `cC3`, `od`'s cell's load. -/
theorem step_cC2 (hp : Placed code k) (hJ : Start J) : StepOk k J 4 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC2 (CAt J 2) g st at hA
  obtain ⟨j, hRI, hD, hCl, hPd, hev, -, h101⟩ := hA.p
  obtain ⟨cx, hcx, hcx0, hpgs, hLd⟩ := hev (by decide)
  obtain rfl : cx = 1 := hcx0
  have h112 : g 112 = BitVec.ofNat 64 (J.cidx j 1) := by
    rcases hcx with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · cases h
    · exact h
    · cases h
  have hkg := hRI.1.1.2.2
  have h22 : g 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  obtain ⟨hp0, hanw, hrd, hby⟩ := cell_facts hJ hpgs
  have hcell := eval_cellS (x := .var 112) (load13 (c := cC2) (k := k) rfl hLd) hp0 h112
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have ek := fun x (hx : x ∈ rowG ++ [200, 101, 112, 113, 114, 115, 201, 205, 206, 207, 208, 209, 228]) =>
    gOf_svKeep kp_cC2 hx (c := cC2) (kk := k) (g := g) (d := st.data)
  have e106 := (gOf_svIs sv_cC2 (x := 106) (e := cellS (.var 112)) (by decide)).trans hcell
  have e35 := (gOf_svIs sv_cC2 (x := 35) (e := cellS (.var 112)) (by decide)).trans hcell
  have e17 := gOf_keep keep_cC2 (c := cC2) (kk := k) (g := g) (d := st.data) (x := 17) (by decide)
  have e22 := gOf_keep keep_cC2 (c := cC2) (kk := k) (g := g) (d := st.data) (x := 22) (by decide)
  have e26 := gOf_keep keep_cC2 (c := cC2) (kk := k) (g := g) (d := st.data) (x := 26) (by decide)
  refine .done _ (.inr ⟨5, gOf (mkσ [] cC2 cC3 wC2.S0) (cC2.envAt k g st.data), ?_,
    mu_lt_row (by decide) (by decide) (by decide) (by decide) (ek 27 (by decide)) (by decide) (by decide)⟩)
  refine row_next rowCut_cC2 rowCut_cC3 hA hm hpc edge_cC2_cC3_0 keep_cC2
    (fresh13 hJ rowCut_cC3 fr_cC3 rfl rfl (by decide) (by decide) hk' (e17.trans h17) (e22.trans h22)
      (by rw [e35]; exact hanw) (by rw [e35]; exact hrd))
    ?_ (bounds_row hA rfl rfl rfl rfl rfl rfl (ek 27 (by decide)) e17 e26) ?_
  · intro q hq
    simp only [show cC3.aliases = [(.var 200, 11, 0), (.var 106, 13, 0)] from rfl, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_keep hA (e := .var 200) (r := 11) (o := 0) al_cC2 rfl rfl (ek 33 (by decide))
        (by rw [eval_var_envAt, eval_var_envAt, ek 200 (by decide)])
    · exact alias_new (c := cC3) (r := 13) rfl (by rw [eval_var_envAt, e106, e35])
  refine ⟨j, rowIn_leaf hJ rowCut_cC2 hA hm wb_cC2 keep_cC2 (svKeep_sub kp_cC2) hRI, fun i hi => ?_,
    ⟨fun _ => by rw [ek 228 (by decide)]; exact hCl.1 (by decide), fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_, fun h => absurd h (by decide),
    fun _ => ld_leaf hJ rowCut_cC2 hA hm (wf_of_wb wb_cC2) h22 e35 hrd hby,
    fun _ => by rw [ek 101 (by decide)]; exact h101 rfl⟩
  · have hi5 : i < 5 := hi
    rw [ek (slotG i) (by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hD i hi
  · intro q hq
    simp only [cPend, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [ek 115 (by decide)]; exact hPd (115, 1) (by decide)
    · rw [ek 201 (by decide)]; exact hPd (201, 4) (by decide)

/-- **`cC4`'s step**: to `cC5`, `of`'s cell's load. -/
theorem step_cC4 (hp : Placed code k) (hJ : Start J) : StepOk k J 6 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC4 (CAt J 4) g st at hA
  obtain ⟨j, hRI, hD, hCl, -, hev, -, -⟩ := hA.p
  obtain ⟨cx, hcx, hcx0, hpgs, hLd⟩ := hev (by decide)
  obtain rfl : cx = 2 := hcx0
  have h115 : g 115 = BitVec.ofNat 64 (J.cidx j 2) := by
    rcases hcx with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · cases h
    · cases h
    · exact h
  have hkg := hRI.1.1.2.2
  have h22 : g 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  obtain ⟨hp0, hanw, hrd, hby⟩ := cell_facts hJ hpgs
  have hcell := eval_cellS (x := .var 115) (load13 (c := cC4) (k := k) rfl hLd) hp0 h115
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC4 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have ek := fun x (hx : x ∈ rowG ++ [200, 112, 113, 114, 115, 201, 205, 206, 207, 208, 209, 227, 228]) =>
    gOf_svKeep kp_cC4 hx (c := cC4) (kk := k) (g := g) (d := st.data)
  have e101 := (gOf_svIs sv_cC4 (x := 101) (e := cellS (.var 115)) (by decide)).trans hcell
  have e35 := (gOf_svIs sv_cC4 (x := 35) (e := cellS (.var 115)) (by decide)).trans hcell
  have e17 := gOf_keep keep_cC4 (c := cC4) (kk := k) (g := g) (d := st.data) (x := 17) (by decide)
  have e22 := gOf_keep keep_cC4 (c := cC4) (kk := k) (g := g) (d := st.data) (x := 22) (by decide)
  have e26 := gOf_keep keep_cC4 (c := cC4) (kk := k) (g := g) (d := st.data) (x := 26) (by decide)
  refine .done _ (.inr ⟨7, gOf (mkσ [] cC4 cC5 wC4.S0) (cC4.envAt k g st.data), ?_,
    mu_lt_row (by decide) (by decide) (by decide) (by decide) (ek 27 (by decide)) (by decide) (by decide)⟩)
  refine row_next rowCut_cC4 rowCut_cC5 hA hm hpc edge_cC4_cC5_0 keep_cC4
    (fresh13 hJ rowCut_cC5 fr_cC5 rfl rfl (by decide) (by decide) hk' (e17.trans h17) (e22.trans h22)
      (by rw [e35]; exact hanw) (by rw [e35]; exact hrd))
    ?_ (bounds_row hA rfl rfl rfl rfl rfl rfl (ek 27 (by decide)) e17 e26) ?_
  · intro q hq
    simp only [show cC5.aliases = [(.var 200, 11, 0), (.var 101, 13, 0)] from rfl, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact alias_keep hA (e := .var 200) (r := 11) (o := 0) al_cC4 rfl rfl (ek 33 (by decide))
        (by rw [eval_var_envAt, eval_var_envAt, ek 200 (by decide)])
    · exact alias_new (c := cC5) (r := 13) rfl (by rw [eval_var_envAt, e101, e35])
  refine ⟨j, rowIn_leaf hJ rowCut_cC4 hA hm wb_cC4 keep_cC4 (svKeep_sub kp_cC4) hRI, fun i hi => ?_,
    ⟨fun _ => by rw [ek 228 (by decide)]; exact hCl.1 (by decide),
      fun _ => by rw [ek 227 (by decide)]; exact hCl.2.1 (by decide), fun h => absurd h (by decide)⟩,
    fun q hq => absurd hq (by simp [cPend]), fun h => absurd h (by decide),
    fun _ => ld_leaf hJ rowCut_cC4 hA hm (wf_of_wb wb_cC4) h22 e35 hrd hby, fun h => absurd h (by decide)⟩
  have hi5 : i < 5 := hi
  rw [ek (slotG i) (by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide)]
  exact hD i hi

end

end

end ProverAsm.Layout.FillJob.Jump
