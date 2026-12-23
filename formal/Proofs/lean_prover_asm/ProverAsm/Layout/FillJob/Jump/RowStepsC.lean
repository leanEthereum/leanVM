module

public import ProverAsm.Layout.FillJob.Jump.RowStepsKit
public meta import ProverAsm.Layout.FillJob.Jump.RowStepsKit
public meta import ProverAsm.Layout.FillJob.Jump.Walks

/-!
# `JUMP`'s row loop: the steps of `Memory::cell`'s cuts

`step_cC0`: from the load of `oc`'s cell's page (`cC0`, `node 2`) to the load of the cell (`cC1`, `node 3`): the
page is `Memory`'s `pages[c / 2^16]`, nonzero, so the cell is at the page plus `32 (c mod 2^16)` (`eval_cellS`),
bytes the claims read whose low limb's word is `cw j 0`; the row's `od` and `of` from its `Op` into R12 and
`16(%rsp)`.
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

/-- The ghosts the edge from `cC0` to `cC1` gives. -/
theorem sv_cC0_cC1 : svIs (mkσ [] cC0 cC1 wC0.S0) [(27, .var 27), (33, .var 33), (34, .var 34), (200, .var 200),
    (220, .var 220), (225, .var 225), (229, .var 229), (113, .var 113), (114, .var 114), (115, .var 115),
    (112, .load 12 8 4), (201, .load 12 12 4), (101, cellS (.var 101)), (35, cellS (.var 101))] = true := by
  heavy_decide

theorem al_cC0_200 : cC0.S.aliases.lookup (.var 200) = some (11, 0) := by heavy_decide

theorem keep_cC0_cC1 : keepOk (mkσ [] cC0 cC1 wC0.S0) = true := by heavy_decide

theorem wr_cC0 : writesWithin wC0.S0 [(0, 8, bufOff + 8)] = true := by heavy_decide
theorem wf_cC0 : writesWithin wC0.S0 [(0, 8, frameSize + 8)] = true := by heavy_decide

section
variable [Host] {k : Nat} {J : Job}

/-- **`cC0`'s step**: to `cC1`, the cell's load. -/
theorem step_cC0 (hp : Placed code k) (hJ : Start J) : StepOk k J 2 := by
  intro g st hA
  change At2 k J.m0 8 J.Out H0 cC0 (CAt J 0) g st at hA
  obtain ⟨d0, hpre⟩ := hJ.pre
  obtain ⟨j, hRI, -, -, hPd, hev, -⟩ := hA.p
  obtain ⟨cx, hcx, hcx0, hpgs, hLd⟩ := hev (by decide)
  have hcx0' : cx = 0 := hcx0
  subst hcx0'
  have h101 : g 101 = BitVec.ofNat 64 (J.cidx j 0) := by
    rcases hcx with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · cases h
    · cases h
  obtain ⟨⟨hC, h27, hjl, h220, h225, hbuf, hrow, hOp⟩, h229, hprog⟩ := hRI
  have hkg := hC.2.2
  have h22 : g 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  -- the row's `Op`, a `JUMP`: `od` at 8 and `of` at 12, as at the start
  have hOp0 := hOp
  rw [hprog] at hOp
  obtain ⟨hmap48, -, -, -, hod, hof⟩ := hOp
  have hr12 : (cC0.regions g)[12]? = some (g 34, 48) := by rw [Cut.regions_get]; rfl
  have hop4 : ∀ o, o + 4 ≤ 48 → ∀ {v : Nat}, U32At J.m0.dmem (off (g 34) o) v →
      (Sym.load 12 o 4).eval (cC0.envAt k g st.data) = BitVec.ofNat 64 v := fun o ho v hv => by
    refine ProverAsm.Runtime.LibcWitness.load4_of_wordAt (wordAt_agree hv fun i hi => ?_)
    rw [Env.base_eq hr12, off_off]
    exact reg_same rowCut_cC0 hA hr12 (by decide) (by decide) (by decide) (by omega) (hmap48 _ (by omega))
  -- the cell's page and the cell
  obtain ⟨-, -, ⟨ma, -, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨-, -, hnz, hpnw, -⟩ := hcells.2.2.2.2 _ hpgs
  obtain ⟨-, -, hby⟩ := CellsAt.cell hcells hpgs
  obtain ⟨hby, hrd⟩ := BytesAt.of_restrictTo hby
  rw [length_wordBytes8] at hrd
  have hp0 : J.a.pages (J.cidx j 0 / 2 ^ 16) ≠ 0 := fun h => hnz (by rw [h]; rfl)
  have hr13 : (cC0.regions g)[13]? = some (g 35, 8) := by rw [Cut.regions_get]; rfl
  have hpg : (cC0.envAt k g st.data).load 13 0 8 = J.a.pages (J.cidx j 0 / 2 ^ 16) :=
    load8_of_bytes fun u hu => by rw [Env.base_eq hr13, Nat.zero_add]; exact hLd u hu
  have hcell : (cellS (.var 101)).eval (cC0.envAt k g st.data) =
      J.a.pages (J.cidx j 0 / 2 ^ 16) + BitVec.ofNat 64 (32 * (J.cidx j 0 % 2 ^ 16)) := eval_cellS hpg hp0 h101
  have hanw : NoWrap (J.a.pages (J.cidx j 0 / 2 ^ 16) + BitVec.ofNat 64 (32 * (J.cidx j 0 % 2 ^ 16))) 8 := by
    have h16 : J.cidx j 0 % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
    unfold NoWrap at hpnw ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 32 * (J.cidx j 0 % 2 ^ 16)) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  -- the leaf
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wC0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsv := sv_cC0_cC1
  have hkp := keep_cC0_cC1
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e27 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 27 = g 27 :=
    gOf_svIs sv_cC0_cC1 (x := 27) (e := .var 27) (by decide)
  have e33 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 33 = g 33 :=
    gOf_svIs sv_cC0_cC1 (x := 33) (e := .var 33) (by decide)
  have e34 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 34 = g 34 :=
    gOf_svIs sv_cC0_cC1 (x := 34) (e := .var 34) (by decide)
  have e200 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 200 = g 200 :=
    gOf_svIs sv_cC0_cC1 (x := 200) (e := .var 200) (by decide)
  have e220 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 220 = g 220 :=
    gOf_svIs sv_cC0_cC1 (x := 220) (e := .var 220) (by decide)
  have e225 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 225 = g 225 :=
    gOf_svIs sv_cC0_cC1 (x := 225) (e := .var 225) (by decide)
  have e229 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 229 = g 229 :=
    gOf_svIs sv_cC0_cC1 (x := 229) (e := .var 229) (by decide)
  have e113 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 113 = g 113 :=
    gOf_svIs sv_cC0_cC1 (x := 113) (e := .var 113) (by decide)
  have e114 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 114 = g 114 :=
    gOf_svIs sv_cC0_cC1 (x := 114) (e := .var 114) (by decide)
  have e115 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 115 = g 115 :=
    gOf_svIs sv_cC0_cC1 (x := 115) (e := .var 115) (by decide)
  have e112 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 112 = BitVec.ofNat 64 (J.idx j 3) :=
    (gOf_svIs sv_cC0_cC1 (x := 112) (e := .load 12 8 4) (by decide)).trans (hop4 8 (by decide) hod)
  have e201 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 201 = BitVec.ofNat 64 (J.idx j 4) :=
    (gOf_svIs sv_cC0_cC1 (x := 201) (e := .load 12 12 4) (by decide)).trans (hop4 12 (by decide) hof)
  have e101 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 101 =
      J.a.pages (J.cidx j 0 / 2 ^ 16) + BitVec.ofNat 64 (32 * (J.cidx j 0 % 2 ^ 16)) :=
    (gOf_svIs sv_cC0_cC1 (x := 101) (e := cellS (.var 101)) (by decide)).trans hcell
  have e35 : gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data) 35 =
      J.a.pages (J.cidx j 0 / 2 ^ 16) + BitVec.ofNat 64 (32 * (J.cidx j 0 % 2 ^ 16)) :=
    (gOf_svIs sv_cC0_cC1 (x := 35) (e := cellS (.var 101)) (by decide)).trans hcell
  have e17 := gOf_keep keep_cC0_cC1 (c := cC0) (kk := k) (g := g) (d := st.data) (x := 17) (by decide)
  have e22 := gOf_keep keep_cC0_cC1 (c := cC0) (kk := k) (g := g) (d := st.data) (x := 22) (by decide)
  have e26 := gOf_keep keep_cC0_cC1 (c := cC0) (kk := k) (g := g) (d := st.data) (x := 26) (by decide)
  have hrd' : ∀ i < 8, Rd J (J.a.pages (J.cidx j 0 / 2 ^ 16) + BitVec.ofNat 64 (32 * (J.cidx j 0 % 2 ^ 16)) +
      BitVec.ofNat 64 i) := fun i hi => .inr (hrd i hi)
  refine .done _ (.inr ⟨3, gOf (mkσ [] cC0 cC1 wC0.S0) (cC0.envAt k g st.data), ?_, ?_⟩)
  · show At2 k J.m0 8 J.Out H0 cC1 (CAt J 1) _ st'
    refine row_next rowCut_cC0 rowCut_cC1 hA hm hpc edge_cC0_cC1_0 keep_cC0_cC1 ?_ ?_
      (bounds_row hA rfl rfl rfl rfl rfl rfl e27 e17 e26) ?_
    · refine fresh_new rowCut_cC1 (by decide) fun r hr x n hx => ?_
      have hr13 : r = 13 := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        have : cC1.rs.length = 14 := rfl
        omega
      subst hr13
      have hx' : some (35, 8) = some (x, n) := hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx')
      obtain ⟨hmp, ha0, ha5, hout⟩ := new_reads hJ hk' hanw hrd'
      rw [e35, e17, h17, e22, h22]
      exact ⟨rfl, by decide, hmp, hanw, ha0, ha5, fun _ => hout, fun h => absurd h (by decide)⟩
    · intro q hq
      have hal : cC1.aliases = [(.var 200, 11, 0), (.var 101, 13, 0)] := rfl
      rw [hal] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_keep hA (e := .var 200) (r := 11) (o := 0) al_cC0_200 rfl rfl e33
          (by rw [eval_var_envAt, eval_var_envAt, e200])
      · exact alias_new (c := cC1) (r := 13) rfl (by rw [eval_var_envAt, e101, e35])
    · refine ⟨j, ⟨⟨common_leaf hJ rowCut_cC0 hA hm wf_cC0 hC fun x hx =>
          gOf_keep keep_cC0_cC1 (List.mem_cons_of_mem _ hx), by rw [e27]; exact h27, hjl, by rw [e220]; exact h220,
          by rw [e225]; exact h225, buf_leaf hJ rowCut_cC0 hA hm wr_cC0 hbuf, by rw [e33]; exact hrow,
          by rw [e34]; exact hOp0⟩, by rw [e229]; exact h229, hprog⟩,
        fun i hi => absurd hi (by simp), ⟨fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide)⟩, ?_, fun h => absurd h (by decide), fun _ => ?_⟩
      · intro q hq
        simp only [cPend, pend5, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · rw [e113]; exact hPd (113, 0) (by decide)
        · rw [e115]; exact hPd (115, 1) (by decide)
        · rw [e114]; exact hPd (114, 2) (by decide)
        · exact e112
        · exact e201
      · intro u hu
        rw [e35, rd_leaf hJ rowCut_cC0 hA hm wf_cC0 h22 (hrd' u hu), hby u (by rw [length_wordBytes8]; exact hu)]
        exact congrArg some (toBytes_getElem (J.a.mem.cell (J.cidx j 0)).word.c0 (u := u)
          (by rw [length_toBytes]; exact hu))
  · show μ J 3 _ st'.data < μ J 2 g st.data
    have hr3 : rank 3 = 2 := by decide
    have hr2 : rank 2 = 1 := by decide
    simp only [μ, hr3, hr2, e27]
    simp

end

end

end ProverAsm.Layout.FillJob.Jump
