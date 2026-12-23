module

public import ProverAsm.Layout.FillJob.Block.Deref.OpStep

/-!
# `DEREF`'s block closure: the cells' pages and the pointer cell

- `pgA_step`: at the pointer cell's page's load (`pgA`) the page's address, the pointer cell in it; then the local
  cell's page's load (`pgB`), or with that page past the pages the pointer cell's load (`celA`);
- `pgB_step`: at the local cell's page's load the page's address, then the pointer cell's load;
- `celA_step`: the pointer cell's low limb (ghost 70), the local cell in its page or `Cell::UNWRITTEN`, then the
  local cell's load (`celB`).

`op_loads`: the `Op`'s offsets and mode's byte, loaded at a cut whose region is the `Op`.
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Model.Witness.Tables (runRows Op)
open ProverAsm.Bus.X64.Coarsen (add64 ult64)
open ProverAsm.Layout.FillJob.Block (CellIn MaAt pageOr pageS_eval pageLt_eval pageWord_noWrap cellAddr_eval
  cellIn_pageOr)

@[expose] public section

section
variable [Host] {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The `Op`'s offsets and mode's byte**, loaded at a cut whose region `r` is the row's `Op`. -/
theorem op_loads (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) (hc : shape.IsCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {j : Nat} {a : BitVec 64} (hop : OpIn B j a) (hok : OpOk B j) {r : Nat}
    (hb : (c.envAt k g st.data).base r = a) :
    (c.envAt k g st.data).load r 4 4 = BitVec.ofNat 64 (opOf B j).1 ∧
      (c.envAt k g st.data).load r 8 4 = BitVec.ofNat 64 (opOf B j).2.1 ∧
      (c.envAt k g st.data).load r 12 4 = BitVec.ofNat 64 (opOf B j).2.2.1 ∧
      UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 ((c.envAt k g st.data).load r 1 1)) = modeG B j := by
  obtain ⟨hpcl, hopR⟩ := hop
  obtain ⟨hpc', x, y, z, md, h⟩ := hok
  have hg : B.a.prog.getD (row B j).pc default = B.a.prog[(row B j).pc] := by
    unfold Array.getD
    split
    · rfl
    · exact absurd hpcl ‹_›
  have ho : opOf B j = (x, y, z, md) := by
    unfold opOf
    rw [hg, h]
  rw [h] at hopR
  obtain ⟨hx, hy, hz⟩ := OpAt.derefOffs hopR
  have w : ∀ {o n v : Nat}, WordAt (restrictTo B.m0.dmem B.a.reads) (a + BitVec.ofNat 64 o) n v → n ≤ 8 →
      (c.envAt k g st.data).load r o n = BitVec.ofNat 64 v := fun hw hn =>
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt hn (by rw [hb]; exact wordAt_cut hpre hS8 hc hA hw)
  rw [modeG, ho, w hx (by decide), w hy (by decide), w hz (by decide), w (OpAt.modeWord hopR) (by decide),
    byte_eval (UInt8.toNat_lt _)]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

section
variable [Host] {k : Nat} {B : Blk}

/-- **The pointer cell's page's load**: the local cell's page's load, or the pointer cell's load. -/
theorem pgA_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgA (AtPgA B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨
      ∃ g', (At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgB
        (AtPgB B) g' st' ∨
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA (AtCelA B) g' st') ∧
        g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hro, hopI, e54, hma, e83, hA', e84, e77⟩ := hA.p
  obtain ⟨hrow, hra, eRow, hok, e38, e55, e56⟩ := hro
  have hc : shape.IsCut pgA = true := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPgA ⟨trivial, trivial, trivial⟩ ?_
  obtain ⟨e0, e1⟩ := by simpa only [Bool.and_eq_true] using wPgA_edges
  obtain ⟨f0, f1⟩ := by simpa only [Bool.and_eq_true] using wPgA_frame
  replace f0 := fo f0
  replace f1 := fo f1
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := pgA.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt shape ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  obtain ⟨lo1, lo2, lo3, lm⟩ := op_loads hpre hS8 hc hA hopI hok (r := 7) rfl
  -- the memory and the page
  obtain ⟨-, -, ⟨ma, hmaR, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  have hma' : g 59 = ma := usize_unique (UsizeAt.of_restrictTo hma).1 (UsizeAt.of_restrictTo hmaR).1
  have hcells' := hcells
  obtain ⟨-, -, ⟨cap, -, hbufR, hcntR, -⟩, hnwbuf, hpages⟩ := hcells'
  have hsz : B.a.mem.pages.size < 2 ^ 64 := hcntR.1
  have lbuf : E.load 8 8 8 = B.a.pagesBuf := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 59) (n := 32) rfl
      (by rw [hma']; exact usize_cut hpre hS8 hc hA hbufR), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpw := hpages _ hA'
  have l9 : E.load 9 0 8 = B.a.pages (cellA B j / 2 ^ 16) := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 84) (n := 8) rfl
      (by rw [e84, show off B.a.pagesBuf (8 * (cellA B j / 2 ^ 16)) + BitVec.ofNat 64 0 =
          off B.a.pagesBuf (8 * (cellA B j / 2 ^ 16)) from BitVec.add_zero _]
          exact usize_cut hpre hS8 hc hA hpw.2.1),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpo : pageOr B (cellA B j / 2 ^ 16) = B.a.pages (cellA B j / 2 ^ 16) := by simp only [pageOr, hA', ite_true]
  -- the pointer cell
  have e86 : (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.load 9 0 8) (.load 9 0 8)) (.lit 0)) (.label unwrittenCellLabel)
      (.bin .add .W64 (.load 9 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 83)) (.lit 5)))).eval E =
      if pageOr B (cellA B j / 2 ^ 16) = 0 then addrOf unwrittenCellLabel
        else pageOr B (cellA B j / 2 ^ 16) + BitVec.ofNat 64 (32 * (cellA B j % 2 ^ 16)) := by
    rw [cellAddr_eval E (.var 83) e83, show (Sym.load 9 0 8).eval E = E.load 9 0 8 from rfl, l9, hpo]
  have hcA := cellIn_pageOr hpre hcells (cellA B j)
  rw [← e86] at hcA
  -- the local cell's page, as the walk tests it
  have h77 : g 77 = BitVec.ofNat 64 B.a.mem.pages.size := by
    apply BitVec.eq_of_toNat_eq; rw [e77, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
  have pgt : CmpOp.apply .ult .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g 55)
      (E.load 7 12 4))) (BitVec.ofNat 64 16)) (g 77) = decide (cellB B j / 2 ^ 16 < B.a.mem.pages.size) := by
    rw [e55, lo3, h77, pageS_eval, pageLt_eval (by have := Block.addU32_lt (row B j).fp (opOf B j).2.2.1; omega) hsz]
  have hrowF : ∀ {d : MachineData}, BufAt d.dmem (B.bufA shape) (B.bufAt shape j) →
      ∀ (g' : Nat → BitVec 64), g' 26 = g 26 → g' 27 = g 27 → g' 36 = g 36 → RowF shape B j g' d :=
    fun hb g' a26 a27 a36 => ⟨by rw [a26]; exact hrow.1, hrow.2.1, a27.trans hrow.2.2.1,
      by rw [a36]; exact hrow.2.2.2.1, hb⟩
  have h0' : ∀ (c : Cut2), c.rs.take 1 = [(17, 4176)] → ∀ g' : Nat → BitVec 64, g' 17 = g 17 →
      (c.regions g')[0]? = some (Fragment.fragBase B.m0, shape.fs) := fun c hc g' a17 => by
    rw [Cut.regions_get]
    have : c.rs[0]? = some (17, 4176) := by
      rw [← List.getElem?_take_of_lt (show 0 < 1 by decide), hc]; rfl
    rw [this, Option.map_some, a17, hfb]
    rfl
  have h5' : ∀ (c : Cut2), c.rs[5]? = some (22, 56) → ∀ g' : Nat → BitVec 64, g' 22 = g 22 →
      (c.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := fun c hc g' a22 => by
    rw [Cut.regions_get, hc, Option.map_some, a22, g22]
  refine ⟨fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, trivial⟩
  · -- the local cell's page past the pages: the pointer cell's load
    have hB' : ¬ cellB B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := c1
      simp only [SBool.eval, Sym.eval] at this
      rw [show E.vars 55 = g 55 from rfl, show E.vars 77 = g 77 from rfl, pgt] at this
      simpa using this
    set g' := gOf σPgA_0 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hc' : shape.IsCut celA = true := by decide
    refine .done _ (.inr ⟨g', .inr (hA.next (B := celA) hm hpc (σ := σPgA_0) (p := 7) (lim := dirtyAll) e0
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) (h0' celA rfl g' rfl) (h5' celA rfl g' rfl)
        fun b n hb => by
          have hb' : (some (g' 86, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact ⟨by decide, hcA.2.1, hcA.2.2⟩)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f0, j,
        ⟨hrowF (buf_leaf hpre hc hA hrow.2.2.2.2 hm f0) g' rfl rfl rfl,
          rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f0 h, eRow, hok, e38, e55, e56⟩,
        by show E.load 7 8 4 = _; exact lo2, by show E.load 7 12 4 = _; exact lo3, lm, hcA,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g 55) (E.load 7 12 4)) = _
          rw [e55, lo3, Block.cellIx_eval],
        by
          show (0 : BitVec 64) = pageOr B _
          unfold pageOr
          split
          · exact absurd ‹_› hB'
          · rfl⟩), rfl⟩)
    · -- the aliases: the row, the pointer cell
      simp only [celA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl
      · show g 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact eRow
      · show g' 86 = g' 86 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · simp only [celA, jB, List.mem_singleton] at hq
      subst hq
      exact hj32
  · -- the local cell's page's load
    have hB' : cellB B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := c1
      simp only [SBool.eval, Sym.eval] at this
      rw [show E.vars 55 = g 55 from rfl, show E.vars 77 = g 77 from rfl, pgt] at this
      simpa using this
    set g' := gOf σPgA_1 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hpwB := hpages _ hB'
    have e85 : g' 85 = off B.a.pagesBuf (8 * (cellB B j / 2 ^ 16)) := by
      show BinOp.apply .add .W64 (E.load 8 8 8) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
        (BinOp.apply .add .W64 (g 55) (E.load 7 12 4))) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 8)) = _
      rw [e55, lo3, pageS_eval, lbuf, add64, mul64, mul8_eq]
    have hc' : shape.IsCut pgB = true := by decide
    refine .done _ (.inr ⟨g', .inl (hA.next (B := pgB) hm hpc (σ := σPgA_1) (p := 9) (lim := dirtyAll) e1
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) (h0' pgB rfl g' rfl) (h5' pgB rfl g' rfl)
        fun b n hb => by
          have hb' : (some (g' 85, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          rw [e85]
          exact ⟨by decide, pageWord_noWrap hnwbuf hB', fun i hi => .inr ((UsizeAt.of_restrictTo hpwB.2.1).2 i hi)⟩)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f1, j,
        ⟨hrowF (buf_leaf hpre hc hA hrow.2.2.2.2 hm f1) g' rfl rfl rfl,
          rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f1 h, eRow, hok, e38, e55, e56⟩,
        hopI, e54, by show E.load 7 12 4 = _; exact lo3, hcA,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g 55) (E.load 7 12 4)) = _
          rw [e55, lo3, Block.cellIx_eval],
        hB', e85⟩), rfl⟩)
    · -- the aliases: the row, the `Op`, the page's word
      simp only [pgB, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl | rfl
      · show g 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact eRow
      · show g 54 = g 25 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact e54
      · show BinOp.apply .add .W64 (g' 79) (BinOp.apply .mul .W64 (g' 81) (BitVec.ofNat 64 8)) = g' 85 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        rfl
    · simp only [pgB, jB, List.mem_singleton] at hq
      subst hq
      exact hj32

/-- **The local cell's page's load**: the pointer cell's load. -/
theorem pgB_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgB (AtPgB B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨
      ∃ g', At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA (AtCelA B) g' st' ∧
        g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hro, hopI, e54, e58, hcA, e88, hB', e85⟩ := hA.p
  obtain ⟨hrow, hra, eRow, hok, e38, e55, e56⟩ := hro
  have hc : shape.IsCut pgB = true := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPgB ⟨trivial, trivial⟩ ?_
  have f0 := fo wPgB_frame
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := pgB.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt shape ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  obtain ⟨-, lo2, -, lm⟩ := op_loads hpre hS8 hc hA hopI hok (r := 7) rfl
  obtain ⟨-, -, ⟨ma, hmaR, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨-, -, -, -, hpages⟩ := hcells
  have hpw := hpages _ hB'
  have l9 : E.load 9 0 8 = B.a.pages (cellB B j / 2 ^ 16) := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 85) (n := 8) rfl
      (by rw [e85, show off B.a.pagesBuf (8 * (cellB B j / 2 ^ 16)) + BitVec.ofNat 64 0 =
          off B.a.pagesBuf (8 * (cellB B j / 2 ^ 16)) from BitVec.add_zero _]
          exact usize_cut hpre hS8 hc hA hpw.2.1),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set g' := gOf σPgB_0 E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hc' : shape.IsCut celA = true := by decide
  have h0' : (celA.regions g')[0]? = some (Fragment.fragBase B.m0, shape.fs) := by
    show some (g 17, 4176) = _
    rw [hfb]
    rfl
  have h5' : (celA.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g 22, 56) = _
    rw [g22]
  refine .done _ (.inr ⟨g', hA.next (B := celA) hm hpc (σ := σPgB_0) (p := 7) (lim := dirtyAll) wPgB_edges
    (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5'
      fun b n hb => by
        have hb' : (some (g 86, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact ⟨by decide, hcA.2.1, hcA.2.2⟩)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
      fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f0, j,
      ⟨⟨by show (g 26).toNat = j; exact hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1,
          buf_leaf hpre hc hA hrow.2.2.2.2 hm f0⟩,
        rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f0 h, eRow, hok, e38, e55, e56⟩,
      by show E.load 7 8 4 = _; exact lo2, e58, lm, hcA, e88,
      by show E.load 9 0 8 = pageOr B _; rw [l9]; simp only [pageOr, hB', ite_true]⟩, rfl⟩)
  · simp only [celA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
    rcases hq with rfl | rfl
    · show g 90 = g 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      exact eRow
    · show g 86 = g 86 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · simp only [celA, jB, List.mem_singleton] at hq
    subst hq
    exact hj32

/-- **The pointer cell's load**: its low limb, then the local cell's load. -/
theorem celA_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA (AtCelA B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨
      ∃ g', At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celB (AtCelB B) g' st' ∧
        g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hro, e57, e58, e91, hcA, e88, e89⟩ := hA.p
  obtain ⟨hrow, hra, eRow, hok, e38, e55, e56⟩ := hro
  have hc : shape.IsCut celA = true := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCelA ⟨trivial, trivial⟩ ?_
  have f0 := fo wCelA_frame
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := celA.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt shape ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  obtain ⟨-, -, ⟨ma, hmaR, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  have e87 : (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var 89) (.var 89)) (.lit 0)) (.label unwrittenCellLabel)
      (.bin .add .W64 (.var 89) (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 88)) (.lit 5)))).eval E =
      if pageOr B (cellB B j / 2 ^ 16) = 0 then addrOf unwrittenCellLabel
        else pageOr B (cellB B j / 2 ^ 16) + BitVec.ofNat 64 (32 * (cellB B j % 2 ^ 16)) := by
    rw [cellAddr_eval E (.var 88) e88]
    show (if g 89 = 0 then _ else g 89 + _) = _
    rw [e89]
  have hcB := cellIn_pageOr hpre hcells (cellB B j)
  rw [← e87] at hcB
  have l70 : E.load 7 0 8 = kWord ((cellW B (cellA B j)).limb 0) :=
    Block.cellIn_limb hpre hS8 hc hA hcA (r := 7) rfl 0
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set g' := gOf σCelA_0 E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hc' : shape.IsCut celB = true := by decide
  have h0' : (celB.regions g')[0]? = some (Fragment.fragBase B.m0, shape.fs) := by
    show some (g 17, 4176) = _
    rw [hfb]
    rfl
  have h5' : (celB.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g 22, 56) = _
    rw [g22]
  refine .done _ (.inr ⟨g', hA.next (B := celB) hm hpc (σ := σCelA_0) (p := 7) (lim := dirtyAll) wCelA_edges
    (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5'
      fun b n hb => by
        have hb' : (some (g' 87, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact ⟨by decide, hcB.2.1, hcB.2.2⟩)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
      fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f0, j,
      ⟨⟨by show (g 26).toNat = j; exact hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1,
          buf_leaf hpre hc hA hrow.2.2.2.2 hm f0⟩,
        rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f0 h, eRow, hok, e38, e55, e56⟩,
      e57, e58, e91, hcB, l70⟩, rfl⟩)
  · simp only [celB, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
    rcases hq with rfl | rfl
    · show g 90 = g 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      exact eRow
    · show g' 87 = g' 87 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · simp only [celB, jB, List.mem_singleton] at hq
    subst hq
    exact hj32

end

end

end ProverAsm.Layout.FillJob.Block.Deref
