module

public import ProverAsm.Layout.FillJob.Block.Arith.Row

/-!
# `Arith`'s block closure: the `Op`'s tag check

`op_step`: from the `Op`'s tag check (`opC`, `AtOp`) a panic for a tag neither `XOR`'s nor `MUL`'s; else the `Op` is
one of them (`OpOk`), its operands `a`, `b`, `c`, and the cells `fp + a`, `fp + b` (`u32` sums) begin: the first
cell's page's load (`pgA`, its page among the memory's pages), else the second's (`pgB`), else both cells
`Cell::UNWRITTEN` and the first cell's load (`celA`).

The facts past the check (`RowOp`): the row, its `Op` an `XOR` or a `MUL`, its `pc` (ghost 38), `fp` (55), `a` (56).
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Model.Witness.Tables (runRows ternaryOperands)
open ProverAsm.Bus.X64.Coarsen (add64 ult64)
open ProverAsm.Layout.FillJob.Block (MaAt pageOr addU32_lt pageS_eval pageLt_eval pageWord_noWrap)

@[expose] public section

section
variable [Kraken.Labels] (isXor : Bool) (B : Blk)

/-- **The row's facts past its `Op`'s tag check**: the row, its address stored (ghost 90), its `Op` an `XOR` or a
`MUL`, its `pc` (38), `fp` (55), `a` (56). -/
def RowOp (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RowF (shape isXor) B j g d ∧ RowAt isXor B j (g 23) d ∧ g 90 = g 23 ∧ OpOk isXor B j ∧
    g 38 = BitVec.ofNat 64 (row isXor B j).pc ∧ g 55 = BitVec.ofNat 64 (row isXor B j).fp ∧
    g 56 = BitVec.ofNat 64 (ops isXor B j).1

/-- **At the first cell's page's load** (`pgA`): the `Op` (region 7), the memory (8), the first cell `fp + a`
(ghost 83), its page among the pages, its word's address (84, region 9), the pages' count (77). -/
def AtPgA (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ Com (shape isXor) B d ∧ ∃ j, RowOp isXor B j g d ∧ OpIn isXor B j (g 25) ∧ g 54 = g 25 ∧
    MaAt B (g 59) ∧ g 83 = BitVec.ofNat 64 (cellA isXor B j) ∧ cellA isXor B j / 2 ^ 16 < B.a.mem.pages.size ∧
    g 84 = off B.a.pagesBuf (8 * (cellA isXor B j / 2 ^ 16)) ∧ (g 77).toNat = B.a.mem.pages.size

/-- **At the second cell's page's load** (`pgB`): the `Op`, `b` (57), the first cell's word (86), the second cell
`fp + b` (88), its page among the pages, its word's address (85, region 9). -/
def AtPgB (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ Com (shape isXor) B d ∧ ∃ j, RowOp isXor B j g d ∧ OpIn isXor B j (g 25) ∧ g 54 = g 25 ∧
    g 57 = BitVec.ofNat 64 (ops isXor B j).2.1 ∧ CellIn (shape isXor) B (cellA isXor B j) (g 86) ∧
    g 88 = BitVec.ofNat 64 (cellB isXor B j) ∧ cellB isXor B j / 2 ^ 16 < B.a.mem.pages.size ∧
    g 85 = off B.a.pagesBuf (8 * (cellB isXor B j / 2 ^ 16))

/-- **At the first cell's load** (`celA`): `b`, `c` (57, 58), the first cell's word (86, region 7), the second
cell (88) and its page's address or `0` (89). -/
def AtCelA (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ Com (shape isXor) B d ∧ ∃ j, RowOp isXor B j g d ∧
    g 57 = BitVec.ofNat 64 (ops isXor B j).2.1 ∧ g 58 = BitVec.ofNat 64 (ops isXor B j).2.2 ∧
    CellIn (shape isXor) B (cellA isXor B j) (g 86) ∧ g 88 = BitVec.ofNat 64 (cellB isXor B j) ∧
    g 89 = pageOr B (cellB isXor B j / 2 ^ 16)

/-- **At the second cell's load** (`celB`): the second cell's word (87, region 7), the first's limbs (70 … 72). -/
def AtCelB (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ Com (shape isXor) B d ∧ ∃ j, RowOp isXor B j g d ∧
    g 57 = BitVec.ofNat 64 (ops isXor B j).2.1 ∧ g 58 = BitVec.ofNat 64 (ops isXor B j).2.2 ∧
    CellIn (shape isXor) B (cellB isXor B j) (g 87) ∧ g 70 = kWord ((cellW B (cellA isXor B j)).limb 0) ∧
    g 71 = kWord ((cellW B (cellA isXor B j)).limb 1) ∧ g 72 = kWord ((cellW B (cellA isXor B j)).limb 2)

end

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool}

/-- **The `Op`'s tag check**: a stop, the first cell's page's load, the second's, or the first cell's load. -/
theorem op_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) opC
      (AtOp isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done (shape isXor) B k ProverAsm.Contract.Layout.FillJobArith.arithTl st' ∨
      ∃ g', (At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgA
        (AtPgA isXor B) g' st' ∨
      At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgB
        (AtPgB isXor B) g' st' ∨
      At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA
        (AtCelA isXor B) g' st') ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hrow, hra, eRow, e38, e54, hpcl, hopR⟩ := hA.p
  have hc : (shape isXor).IsCut opC = true := by cases isXor <;> decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOp ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  obtain ⟨⟨e1, e2⟩, e3⟩ := by simpa only [Bool.and_eq_true] using wOp_edges
  obtain ⟨⟨⟨-, f1⟩, f2⟩, f3⟩ := by simpa only [Bool.and_eq_true] using wOp_frame
  replace f1 := fo (isXor := isXor) f1
  replace f2 := fo (isXor := isXor) f2
  replace f3 := fo (isXor := isXor) f3
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := opC.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt (shape isXor) ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  -- the `Op`: its tag and offsets
  have hT : WordAt E.mem0 (E.base 7 + BitVec.ofNat 64 0) 1 (Block.opTag B.a.prog[(row isXor B j).pc]) := by
    rw [show E.base 7 = g 25 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordAt_cut hpre hS8 hc hA (Block.OpAt.tagWord hopR)
  have hgetD : B.a.prog.getD (row isXor B j).pc default = B.a.prog[(row isXor B j).pc] := by
    unfold Array.getD
    split
    · rfl
    · exact absurd hpcl ‹_›
  have hops : ∀ {x y z : Nat}, (B.a.prog[(row isXor B j).pc] = .xor x y z ∨ B.a.prog[(row isXor B j).pc] = .mul x y z) →
      ops isXor B j = (x, y, z) := fun h => by
    show ternaryOperands (B.a.prog.getD (row isXor B j).pc default) = _
    rw [hgetD]
    rcases h with h | h <;> rw [h] <;> rfl
  have hloads : ∀ {x y z : Nat}, (B.a.prog[(row isXor B j).pc] = .xor x y z ∨ B.a.prog[(row isXor B j).pc] = .mul x y z) →
      E.load 7 4 4 = BitVec.ofNat 64 x ∧ E.load 7 8 4 = BitVec.ofNat 64 y ∧ E.load 7 12 4 = BitVec.ofNat 64 z :=
    fun h => by
      obtain ⟨hx, hy, hz⟩ := Block.OpAt.tern hopR h
      exact ⟨ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_cut hpre hS8 hc hA hx),
        ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_cut hpre hS8 hc hA hy),
        ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_cut hpre hS8 hc hA hz)⟩
  -- the row's `fp`
  have lfp : E.load 6 4 4 = BitVec.ofNat 64 (row isXor B j).fp :=
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) hra.1.2.1
  -- the memory
  obtain ⟨-, -, ⟨ma, hmaR, hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  have hcells' := hcells
  obtain ⟨-, -, ⟨cap, -, hbufR, hcntR, -⟩, hnwbuf, hpages⟩ := hcells'
  have hl32 : E.load 3 32 8 = ma := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl
      (by rw [g20]; exact usize_cut hpre hS8 hc hA hmaR), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have g59 : g 59 = ma := by
    have hal := hA.m.aliases (.load 3 32 8) 8 0 (by rfl)
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    exact hal.symm.trans hl32
  have hsz : B.a.mem.pages.size < 2 ^ 64 := hcntR.1
  have lcnt : E.load 8 16 8 = BitVec.ofNat 64 B.a.mem.pages.size :=
    ProverAsm.Bus.X64.Coarsen.load_usize (b := g 59) (n := 32) rfl (by rw [g59]; exact usize_cut hpre hS8 hc hA hcntR)
  have lbuf : E.load 8 8 8 = B.a.pagesBuf := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 59) (n := 32) rfl
      (by rw [g59]; exact usize_cut hpre hS8 hc hA hbufR), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the cells' pages, as the walk tests them
  have pc : ∀ (o : Sym) (y : Nat), o.eval E = BitVec.ofNat 64 y →
      (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.bin .add .W64 (.load 6 4 4) o)) (.lit 16))
        (.load 8 16 8))).eval E = !decide (ProverAsm.Model.Witness.Tables.addU32 (row isXor B j).fp y / 2 ^ 16 <
          B.a.mem.pages.size) := fun o y ho => by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (E.load 6 4 4) (o.eval E))) (BitVec.ofNat 64 16)) (E.load 8 16 8)) = _
    rw [lfp, ho, lcnt, pageS_eval, pageLt_eval (by have := addU32_lt (row isXor B j).fp y; omega) hsz]
  have tag : ∀ {b : Bool}, (SBool.not (.cmp .ult .W8 (.load 7 0 1) (.lit 2))).eval E = false →
      ∃ x y z, B.a.prog[(row isXor B j).pc] = .xor x y z ∨ B.a.prog[(row isXor B j).pc] = .mul x y z :=
    fun h => Block.arith_of_tag hT (by simpa only [SBool.eval, Sym.eval, Bool.not_eq_false'] using h)
  -- what every leaf keeps
  have hrowF : ∀ {d : MachineData}, BufAt d.dmem (B.bufA (shape isXor)) (B.bufAt (shape isXor) j) →
      ∀ (g' : Nat → BitVec 64), g' 26 = g 26 → g' 27 = g 27 → g' 36 = g 36 → RowF (shape isXor) B j g' d :=
    fun hb g' a26 a27 a36 => ⟨by rw [a26]; exact hrow.1, hrow.2.1, a27.trans hrow.2.2.1,
      by rw [a36]; exact hrow.2.2.2.1, hb⟩
  have h0' : ∀ (c : Cut2), c.rs.take 1 = [(17, 4192)] → ∀ g' : Nat → BitVec 64, g' 17 = g 17 →
      (c.regions g')[0]? = some (Fragment.fragBase B.m0, (shape isXor).fs) := fun c hc g' a17 => by
    rw [Cut.regions_get]
    have : c.rs[0]? = some (17, 4192) := by
      rw [← List.getElem?_take_of_lt (show 0 < 1 by decide), hc]; rfl
    rw [this, Option.map_some, a17, hfb]
    cases isXor <;> rfl
  have h5' : ∀ (c : Cut2), c.rs[5]? = some (22, 56) → ∀ g' : Nat → BitVec 64, g' 22 = g 22 →
      (c.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := fun c hc g' a22 => by
    rw [Cut.regions_get, hc, Option.map_some, a22, g22]
  have hrowAt : ∀ {d : MachineData}, (∀ q, B.a.reads q → d.dmem.get? q = st.data.dmem.get? q) →
      RowAt isXor B j (g 23) d := fun h => rowAt_agree hra h
  have h90 : BinOp.apply .add .W64 (g 37) (BinOp.apply .mul .W64 (g 51) (BitVec.ofNat 64 8)) = g 23 := by
    rw [add64, mul64]; exact eRow
  refine ⟨fun st' h => (stop_leaf (by cases isXor <;> decide) hc hA h.1 wOp_stops (fun _ => stop_site hp (by decide))
      h.2.2).mono fun _ h => .inl (.inr h),
    fun st' ⟨hm, ⟨c1, c2, c3, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, c2, c3, _⟩, hpc⟩ => ?_,
    fun st' ⟨hm, ⟨c1, c2, _⟩, hpc⟩ => ?_, trivial⟩
  · -- both cells past the pages: the first cell's load (`Cell::UNWRITTEN`)
    obtain ⟨x, y, z, hop⟩ := tag (b := true) c3
    have hok : OpOk isXor B j := ⟨hpcl, x, y, z, hop⟩
    obtain ⟨la, lb, lc⟩ := hloads hop
    have ho := hops hop
    have hA' : ¬ cellA isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 4 4) x la).symm.trans c2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [cellA, ho]; exact this
    have hB' : ¬ cellB isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 8 4) y lb).symm.trans c1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [cellB, ho]; exact this
    set g' := gOf σOp_1 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hcA : CellIn (shape isXor) B (cellA isXor B j) (g' 86) :=
      Block.cellIn_unwritten hpre (by omega)
    have hc' : (shape isXor).IsCut celA = true := by cases isXor <;> decide
    refine .done _ (.inr ⟨g', .inr (.inr (hA.next (B := celA) hm hpc (σ := σOp_1) (p := 7) (lim := dirtyAll) e1
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) (h0' celA rfl g' rfl) (h5' celA rfl g' rfl)
        fun b n hb => by
          have hb' : (some (g' 86, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          exact ⟨by decide, hcA.2.1, hcA.2.2⟩)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f1, j,
        ⟨hrowF (buf_leaf hpre hc hA hrow.2.2.2.2 hm f1) g' rfl rfl rfl,
          hrowAt fun q h => reads_move hpre hS8 hc hA hm f1 h, h90, hok, e38,
          by show E.load 6 4 4 = _; exact lfp, by show E.load 7 4 4 = _; rw [la, ho]⟩,
        by show E.load 7 8 4 = _; rw [lb, ho], by show E.load 7 12 4 = _; rw [lc, ho], hcA,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 8 4)) = _
          rw [lfp, lb, Block.cellIx_eval, cellB, ho],
        by
          show (0 : BitVec 64) = pageOr B _
          unfold pageOr
          split
          · exact absurd ‹_› hB'
          · rfl⟩)), rfl⟩)
    · -- the aliases: the row, the first cell
      simp only [celA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl
      · show g' 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact h90
      · show g' 86 = g' 86 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    · simp only [celA, jB, List.mem_singleton] at hq
      subst hq
      exact hj32
  · -- the first cell past the pages, the second's page's load
    obtain ⟨x, y, z, hop⟩ := tag (b := true) c3
    have hok : OpOk isXor B j := ⟨hpcl, x, y, z, hop⟩
    obtain ⟨la, lb, -⟩ := hloads hop
    have ho := hops hop
    have hA' : ¬ cellA isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 4 4) x la).symm.trans c2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [cellA, ho]; exact this
    have hB' : cellB isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 8 4) y lb).symm.trans c1; simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      rw [cellB, ho]; exact this
    set g' := gOf σOp_2 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hcA : CellIn (shape isXor) B (cellA isXor B j) (g' 86) :=
      Block.cellIn_unwritten hpre (by omega)
    have hpw := hpages _ hB'
    have e85 : g' 85 = off B.a.pagesBuf (8 * (cellB isXor B j / 2 ^ 16)) := by
      show BinOp.apply .add .W64 (E.load 8 8 8) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
        (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 8 4))) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 8)) = _
      rw [lfp, lb, pageS_eval, lbuf, add64, mul64, mul8_eq, cellB, ho]
    have hc' : (shape isXor).IsCut pgB = true := by cases isXor <;> decide
    refine .done _ (.inr ⟨g', .inr (.inl (hA.next (B := pgB) hm hpc (σ := σOp_2) (p := 9) (lim := dirtyAll) e2
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) (h0' pgB rfl g' rfl) (h5' pgB rfl g' rfl)
        fun b n hb => by
          have hb' : (some (g' 85, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          rw [e85]
          exact ⟨by decide, pageWord_noWrap hnwbuf hB', fun i hi => .inr ((UsizeAt.of_restrictTo hpw.2.1).2 i hi)⟩)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f2, j,
        ⟨hrowF (buf_leaf hpre hc hA hrow.2.2.2.2 hm f2) g' rfl rfl rfl,
          hrowAt fun q h => reads_move hpre hS8 hc hA hm f2 h, h90, hok, e38,
          by show E.load 6 4 4 = _; exact lfp, by show E.load 7 4 4 = _; rw [la, ho]⟩,
        ⟨hpcl, hopR⟩, e54, by show E.load 7 8 4 = _; rw [lb, ho], hcA,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 8 4)) = _
          rw [lfp, lb, Block.cellIx_eval, cellB, ho],
        hB', e85⟩)), rfl⟩)
    · -- the aliases: the row, the `Op`, the page's word
      simp only [pgB, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl | rfl
      · show g' 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact h90
      · show g 54 = g 25 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact e54
      · show BinOp.apply .add .W64 (g' 79) (BinOp.apply .mul .W64 (g' 81) (BitVec.ofNat 64 8)) = g' 85 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        rfl
    · simp only [pgB, jB, List.mem_singleton] at hq
      subst hq
      exact hj32
  · -- the first cell's page's load
    obtain ⟨x, y, z, hop⟩ := tag (b := true) c2
    have hok : OpOk isXor B j := ⟨hpcl, x, y, z, hop⟩
    obtain ⟨la, -, -⟩ := hloads hop
    have ho := hops hop
    have hA' : cellA isXor B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 4 4) x la).symm.trans c1; simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      rw [cellA, ho]; exact this
    set g' := gOf σOp_3 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hpw := hpages _ hA'
    have e84 : g' 84 = off B.a.pagesBuf (8 * (cellA isXor B j / 2 ^ 16)) := by
      show BinOp.apply .add .W64 (E.load 8 8 8) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
        (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 4 4))) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 8)) = _
      rw [lfp, la, pageS_eval, lbuf, add64, mul64, mul8_eq, cellA, ho]
    have hc' : (shape isXor).IsCut pgA = true := by cases isXor <;> decide
    refine .done _ (.inr ⟨g', .inl (hA.next (B := pgA) hm hpc (σ := σOp_3) (p := 9) (lim := dirtyAll) e3
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) (h0' pgA rfl g' rfl) (h5' pgA rfl g' rfl)
        fun b n hb => by
          have hb' : (some (g' 84, 8) : Option (BitVec 64 × Nat)) = some (b, n) := hb
          simp only [Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          rw [e84]
          exact ⟨by decide, pageWord_noWrap hnwbuf hA', fun i hi => .inr ((UsizeAt.of_restrictTo hpw.2.1).2 i hi)⟩)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
        fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f3, j,
        ⟨hrowF (buf_leaf hpre hc hA hrow.2.2.2.2 hm f3) g' rfl rfl rfl,
          hrowAt fun q h => reads_move hpre hS8 hc hA hm f3 h, h90, hok, e38,
          by show E.load 6 4 4 = _; exact lfp, by show E.load 7 4 4 = _; rw [la, ho]⟩,
        ⟨hpcl, hopR⟩, e54, by show MaAt B (g 59); rw [g59]; exact hmaR,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 4 4)) = _
          rw [lfp, la, Block.cellIx_eval, cellA, ho],
        hA', e84, by show (E.load 8 16 8).toNat = _; rw [lcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]⟩), rfl⟩)
    · -- the aliases: the row, the `Op`, the memory, the page's word
      simp only [pgA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show g' 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact h90
      · show g 54 = g 25 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact e54
      · show E.load 3 32 8 = g 59 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, hl32, g59]
      · show BinOp.apply .add .W64 (g' 79) (BinOp.apply .mul .W64 (g' 80) (BitVec.ofNat 64 8)) = g' 84 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        rfl
    · simp only [pgA, jB, List.mem_singleton] at hq
      subst hq
      exact hj32

end

end

end ProverAsm.Layout.FillJob.Block.Arith
