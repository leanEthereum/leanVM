module

public import ProverAsm.Layout.FillJob.Block.Arith.OpStep

/-!
# `Arith`'s block closure: the two cells

`pgA_step`: from the first cell's page's load (`pgA`) the first cell's word (its page's cell), then the second cell's
page's load (`pgB`) or, its page past the pages, the first cell's load (`celA`). `pgB_step`: from the second cell's
page's load, the first cell's load. `celA_step`: the first cell's limbs, the second cell's word (its page's cell or
`Cell::UNWRITTEN`), the second cell's load (`celB`).
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Model.Witness.Tables (runRows ternaryOperands)
open ProverAsm.Bus.X64.Coarsen (add64)
open ProverAsm.Layout.FillJob.Block (MaAt pageOr pageOr_lt pageOr_ge pageCond_eval pageS_eval pageWord_noWrap
  cellAddr_eval cellIn_pageOr cellIn_limb load4_cut load8_cut cellIx_eval)

@[expose] public section

/-- **The row's `Op`'s operands** in its bytes, an `XOR` or a `MUL` at `a`. -/
theorem opOk_tern [Kraken.Labels] {isXor : Bool} {B : Blk} {j : Nat} {a : BitVec 64} (hok : OpOk isXor B j)
    (hin : OpIn isXor B j a) :
    U32At (restrictTo B.m0.dmem B.a.reads) (off a 4) (ops isXor B j).1 ∧
      U32At (restrictTo B.m0.dmem B.a.reads) (off a 8) (ops isXor B j).2.1 ∧
      U32At (restrictTo B.m0.dmem B.a.reads) (off a 12) (ops isXor B j).2.2 := by
  obtain ⟨hpcl, x, y, z, hop⟩ := hok
  obtain ⟨_, hopR⟩ := hin
  have hgetD : B.a.prog.getD (row isXor B j).pc default = B.a.prog[(row isXor B j).pc] := by
    unfold Array.getD
    split
    · rfl
    · exact absurd hpcl ‹_›
  have ho : ops isXor B j = (x, y, z) := by
    show ternaryOperands (B.a.prog.getD (row isXor B j).pc default) = _
    rw [hgetD]
    rcases hop with h | h <;> rw [h] <;> rfl
  rw [ho]
  exact Block.OpAt.tern hopR hop

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool}

/-- **The first cell's page's load**: the second cell's page's load, or the first cell's load. -/
theorem pgA_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgA
      (AtPgA isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      (At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgB
        (AtPgB isXor B) g' st' ∨
      At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA
        (AtCelA isXor B) g' st') ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, ⟨hrow, hra, g90, hok, e38, e55, e56⟩, hin, e54, hma, e83, hpA, e84, e77⟩ := hA.p
  have hc : (shape isXor).IsCut pgA = true := by cases isXor <;> decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPgA ⟨trivial, trivial, trivial⟩ ?_
  obtain ⟨e0, e1⟩ := by simpa only [Bool.and_eq_true] using wPgA_edges
  obtain ⟨f0, f1⟩ := by simpa only [Bool.and_eq_true] using wPgA_frame
  replace f0 := fo (isXor := isXor) f0
  replace f1 := fo (isXor := isXor) f1
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := pgA.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt (shape isXor) ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  -- the memory, its pages, the first cell's page
  obtain ⟨-, -, ⟨ma, hmaR, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  have hcells' := hcells
  obtain ⟨-, -, ⟨cap, -, hbufR, hcntR, -⟩, hnwbuf, hpages⟩ := hcells'
  have g59 : g 59 = ma := usize_unique (UsizeAt.of_restrictTo hma).1 (UsizeAt.of_restrictTo hmaR).1
  have hsz : B.a.mem.pages.size < 2 ^ 64 := hcntR.1
  have lbuf : E.load 8 8 8 = B.a.pagesBuf := load8_cut hpre hS8 hc hA (r := 8) (n := 32) (by show some (g 59, 32) = _; rw [g59]) hbufR
  have hpw := hpages _ hpA
  have lpg : E.load 9 0 8 = B.a.pages (cellA isXor B j / 2 ^ 16) :=
    load8_cut hpre hS8 hc hA (r := 9) (n := 8) (by show some (g 84, 8) = _; rw [e84]) (by
      rw [show off (off B.a.pagesBuf (8 * (cellA isXor B j / 2 ^ 16))) 0 =
        off B.a.pagesBuf (8 * (cellA isXor B j / 2 ^ 16)) from BitVec.add_zero _]
      exact hpw.2.1)
  -- the `Op`'s `b` and `c`
  obtain ⟨-, hb, hcR⟩ := opOk_tern hok hin
  have lb : E.load 7 8 4 = BitVec.ofNat 64 (ops isXor B j).2.1 := load4_cut hpre hS8 hc hA rfl hb
  have lc : E.load 7 12 4 = BitVec.ofNat 64 (ops isXor B j).2.2 := load4_cut hpre hS8 hc hA rfl hcR
  have e77' : g 77 = BitVec.ofNat 64 B.a.mem.pages.size :=
    BitVec.eq_of_toNat_eq (by rw [e77, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz])
  have hcond := pageCond_eval (env := E) (a := .var 55) (b := .load 7 8 4) (c := .var 77) e55 lb e77' hsz
  -- the first cell
  have e86 : (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.load 9 0 8) (.load 9 0 8)) (.lit 0))
      (.label unwrittenCellLabel) (.bin .add .W64 (.load 9 0 8)
        (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 83)) (.lit 5)))).eval E =
      if pageOr B (cellA isXor B j / 2 ^ 16) = 0 then addrOf unwrittenCellLabel
      else pageOr B (cellA isXor B j / 2 ^ 16) + BitVec.ofNat 64 (32 * (cellA isXor B j % 2 ^ 16)) := by
    rw [cellAddr_eval E (.var 83) e83]
    show (if E.load 9 0 8 = 0 then _ else E.load 9 0 8 + _) = _
    rw [lpg, pageOr_lt hpA]
  have hcA := cellIn_pageOr (sh := shape isXor) hpre hcells (cellA isXor B j)
  rw [← e86] at hcA
  have e88 : UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g 55) (E.load 7 8 4)) =
      BitVec.ofNat 64 (cellB isXor B j) := by
    rw [e55, lb, cellIx_eval]
  have h0' : ∀ (c : Cut2), c.rs[0]? = some (17, 4192) → ∀ g' : Nat → BitVec 64, g' 17 = g 17 →
      (c.regions g')[0]? = some (Fragment.fragBase B.m0, (shape isXor).fs) := fun c hc g' a17 => by
    rw [Cut.regions_get, hc, Option.map_some, a17, hfb]
    cases isXor <;> rfl
  have h5' : ∀ (c : Cut2), c.rs[5]? = some (22, 56) → ∀ g' : Nat → BitVec 64, g' 22 = g 22 →
      (c.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := fun c hc g' a22 => by
    rw [Cut.regions_get, hc, Option.map_some, a22, g22]
  refine ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, trivial⟩
  · -- the second cell past the pages: the first cell's load
    have hB' : ¬ cellB isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := hcond.symm.trans c0
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using this
    set g' := gOf σPgA_0 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hc' : (shape isXor).IsCut celA = true := by cases isXor <;> decide
    refine .done _ ⟨g', .inr (hA.next (B := celA) hm hpc (σ := σPgA_0) (p := 7) (lim := dirtyAll) e0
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
        ⟨⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, buf_leaf hpre hc hA hrow.2.2.2.2 hm f0⟩,
          rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f0 h, g90, hok, e38, e55, e56⟩,
        lb, lc, hcA, e88, by show BitVec.ofNat 64 0 = _; rw [pageOr_ge hB']; rfl⟩), rfl⟩
    · simp only [celA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl
      · show g 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact g90
      · show g' 86 = g' 86 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · simp only [celA, jB, List.mem_singleton] at hq
      subst hq
      exact hj32
  · -- the second cell's page's load
    have hB' : cellB isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := hcond.symm.trans c1
      simpa only [Bool.not_eq_false', decide_eq_true_eq] using this
    set g' := gOf σPgA_1 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hpwB := hpages _ hB'
    have e85 : g' 85 = off B.a.pagesBuf (8 * (cellB isXor B j / 2 ^ 16)) := by
      show BinOp.apply .add .W64 (E.load 8 8 8) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32
        (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g 55) (E.load 7 8 4))) (BitVec.ofNat 64 16))
        (BitVec.ofNat 64 8)) = _
      rw [lbuf, e55, lb, pageS_eval, add64, mul64, mul8_eq]
    have hc' : (shape isXor).IsCut pgB = true := by cases isXor <;> decide
    refine .done _ ⟨g', .inl (hA.next (B := pgB) hm hpc (σ := σPgA_1) (p := 9) (lim := dirtyAll) e1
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
        ⟨⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, buf_leaf hpre hc hA hrow.2.2.2.2 hm f1⟩,
          rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f1 h, g90, hok, e38, e55, e56⟩,
        hin, e54, lb, hcA, e88, hB', e85⟩), rfl⟩
    · simp only [pgB, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl | rfl
      · show g 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact g90
      · show g 54 = g 25 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact e54
      · show BinOp.apply .add .W64 (g' 79) (BinOp.apply .mul .W64 (g' 81) (BitVec.ofNat 64 8)) =
          g' 85 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        rfl
    · simp only [pgB, jB, List.mem_singleton] at hq
      subst hq
      exact hj32

/-- **The second cell's page's load**: the first cell's load. -/
theorem pgB_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgB
      (AtPgB isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA
        (AtCelA isXor B) g' st' ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, ⟨hrow, hra, g90, hok, e38, e55, e56⟩, hin, e54, e57, hcA, e88, hpB, e85⟩ := hA.p
  have hc : (shape isXor).IsCut pgB = true := by cases isXor <;> decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPgB ⟨trivial, trivial⟩ ?_
  have e0 := wPgB_edges
  have f0 := fo (isXor := isXor) wPgB_frame
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := pgB.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt (shape isXor) ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  obtain ⟨-, -, ⟨ma, -, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨-, -, -, -, hpages⟩ := hcells
  have lpg : E.load 9 0 8 = B.a.pages (cellB isXor B j / 2 ^ 16) :=
    load8_cut hpre hS8 hc hA (r := 9) (n := 8) (by show some (g 85, 8) = _; rw [e85]) (by
      rw [show off (off B.a.pagesBuf (8 * (cellB isXor B j / 2 ^ 16))) 0 =
        off B.a.pagesBuf (8 * (cellB isXor B j / 2 ^ 16)) from BitVec.add_zero _]
      exact (hpages _ hpB).2.1)
  obtain ⟨-, -, hcR⟩ := opOk_tern hok hin
  have lc : E.load 7 12 4 = BitVec.ofNat 64 (ops isXor B j).2.2 := load4_cut hpre hS8 hc hA rfl hcR
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set g' := gOf σPgB_0 E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hc' : (shape isXor).IsCut celA = true := by cases isXor <;> decide
  have h0' : (celA.regions g')[0]? = some (Fragment.fragBase B.m0, (shape isXor).fs) := by
    show some (g 17, 4192) = _
    rw [hfb]
    cases isXor <;> rfl
  have h5' : (celA.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g 22, 56) = _
    rw [g22]
  refine .done _ ⟨g', hA.next (B := celA) hm hpc (σ := σPgB_0) (p := 7) (lim := dirtyAll) e0
    (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5' fun b n hb => by
      have hb' : (some (g 86, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, hcA.2.1, hcA.2.2⟩)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
      fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f0, j,
      ⟨⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, buf_leaf hpre hc hA hrow.2.2.2.2 hm f0⟩,
        rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f0 h, g90, hok, e38, e55, e56⟩,
      e57, lc, hcA, e88, by show E.load 9 0 8 = _; rw [lpg, pageOr_lt hpB]⟩, rfl⟩
  · simp only [celA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
    rcases hq with rfl | rfl
    · show g 90 = g 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      exact g90
    · show g 86 = g 86 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · simp only [celA, jB, List.mem_singleton] at hq
    subst hq
    exact hj32

/-- **The first cell's load**: its limbs, then the second cell's load. -/
theorem celA_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA
      (AtCelA isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celB
        (AtCelB isXor B) g' st' ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, ⟨hrow, hra, g90, hok, e38, e55, e56⟩, e57, e58, hcA, e88, e89⟩ := hA.p
  have hc : (shape isXor).IsCut celA = true := by cases isXor <;> decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCelA ⟨trivial, trivial⟩ ?_
  have e0 := wCelA_edges
  have f0 := fo (isXor := isXor) wCelA_frame
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := celA.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt (shape isXor) ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  obtain ⟨-, -, ⟨ma, -, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  have e87 : (Sym.ite (.cmp .eq .W64 (.bin .and .W64 (.var 89) (.var 89)) (.lit 0))
      (.label unwrittenCellLabel) (.bin .add .W64 (.var 89)
        (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 88)) (.lit 5)))).eval E =
      if pageOr B (cellB isXor B j / 2 ^ 16) = 0 then addrOf unwrittenCellLabel
      else pageOr B (cellB isXor B j / 2 ^ 16) + BitVec.ofNat 64 (32 * (cellB isXor B j % 2 ^ 16)) := by
    rw [cellAddr_eval E (.var 88) e88]
    show (if g 89 = 0 then _ else g 89 + _) = _
    rw [e89]
  have hcB := cellIn_pageOr (sh := shape isXor) hpre hcells (cellB isXor B j)
  rw [← e87] at hcB
  have l : ∀ i : Fin 3, E.load 7 (8 * i.val) 8 = kWord ((cellW B (cellA isXor B j)).limb i) := fun i =>
    cellIn_limb hpre hS8 hc hA hcA (r := 7) rfl i
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set g' := gOf σCelA_0 E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hc' : (shape isXor).IsCut celB = true := by cases isXor <;> decide
  have h0' : (celB.regions g')[0]? = some (Fragment.fragBase B.m0, (shape isXor).fs) := by
    show some (g 17, 4192) = _
    rw [hfb]
    cases isXor <;> rfl
  have h5' : (celB.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g 22, 56) = _
    rw [g22]
  refine .done _ ⟨g', hA.next (B := celB) hm hpc (σ := σCelA_0) (p := 7) (lim := dirtyAll) e0
    (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5' fun b n hb => by
      have hb' : (some (g' 87, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨by decide, hcB.2.1, hcB.2.2⟩)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
      fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f0, j,
      ⟨⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, buf_leaf hpre hc hA hrow.2.2.2.2 hm f0⟩,
        rowAt_agree hra fun q h => reads_move hpre hS8 hc hA hm f0 h, g90, hok, e38, e55, e56⟩,
      e57, e58, hcB, l 0, l 1, l 2⟩, rfl⟩
  · simp only [celB, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
    rcases hq with rfl | rfl
    · show g 90 = g 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      exact g90
    · show g' 87 = g' 87 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  · simp only [celB, jB, List.mem_singleton] at hq
    subst hq
    exact hj32

end

end

end ProverAsm.Layout.FillJob.Block.Arith
