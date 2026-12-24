module

public import ProverAsm.Layout.FillJob.Block.Deref.Row

/-!
# `DEREF`'s block closure: the `Op`'s tag check

`op_step`: from the `Op`'s tag check (`opC`, `AtOp`) a panic for a tag not `DEREF`'s; else the `Op` is a `Deref`
(`OpOk`), its offsets `o1`, `o2`, `o3` and mode, and the cells `fp + o1` (the pointer) and `fp + o3` (the local
cell) begin: the pointer cell's page's load (`pgA`, its page among the memory's pages), else the local cell's
(`pgB`), else both cells `Cell::UNWRITTEN` and the pointer cell's load (`celA`).

The facts past the check (`RowOp`): the row, its `Op` a `Deref`, its `pc` (ghost 38), `fp` (55), `o1` (56).
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel unwrittenCellLabel)
open ProverAsm.Model.Witness.Tables (runRows Op)
open ProverAsm.Bus.X64.Coarsen (add64 ult64)
open ProverAsm.Layout.FillJob.Block (CellIn MaAt pageOr pageS_eval pageLt_eval pageWord_noWrap)

@[expose] public section

/-! ## The `Op` -/

/-- **A `Deref`'s mode byte** at `1`. -/
theorem OpAt.modeWord {d : DataMem} {a : BitVec 64} {o1 o2 o3 : Nat} {mode : LeanVM.Semantics.DerefMode}
    (h : OpAt d a (.deref o1 o2 o3 mode)) :
    ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 1) 1 (derefModeByte mode).toNat := by
  obtain ⟨-, -, hb, -⟩ := h
  have hb1 : BytesAt d (a + BitVec.ofNat 64 1) [derefModeByte mode] := fun i hi => by
    obtain rfl : i = 0 := by simpa using hi
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hb 1 (by simp)
  exact ⟨fun i hi => by rw [hb1 i (by simpa using hi)]; rfl, Block.wordOf_one hb1⟩

/-- **A `Deref`'s offsets** at `4`, `8`, `12`. -/
theorem OpAt.derefOffs {d : DataMem} {a : BitVec 64} {o1 o2 o3 : Nat} {mode : LeanVM.Semantics.DerefMode}
    (h : OpAt d a (.deref o1 o2 o3 mode)) :
    U32At d (off a 4) o1 ∧ U32At d (off a 8) o2 ∧ U32At d (off a 12) o3 := by
  obtain ⟨-, -, -, h4, h8, h12⟩ := h
  exact ⟨h4, h8, h12⟩

/-- **A byte, zero-extended then truncated** (`movzbl`, `movb`), is itself. -/
theorem byte_eval {b : Nat} (hb : b < 256) :
    UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

/-! ## The facts -/

section
variable [Kraken.Labels] (B : Blk)

/-- **The row's facts past its `Op`'s tag check**: the row, its address stored (ghost 90), its `Op` a `Deref`, its
`pc` (38), `fp` (55), `o1` (56). -/
def RowOp (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RowF shape B j g d ∧ RowAt B j (g 23) d ∧ g 90 = g 23 ∧ OpOk B j ∧
    g 38 = BitVec.ofNat 64 (row B j).pc ∧ g 55 = BitVec.ofNat 64 (row B j).fp ∧
    g 56 = BitVec.ofNat 64 (opOf B j).1

/-- The mode's byte, as ghost 91 holds it. -/
abbrev modeG (B : Blk) (j : Nat) : BitVec 64 := BitVec.ofNat 64 (derefModeByte (opOf B j).2.2.2).toNat

/-- **At the pointer cell's page's load** (`pgA`): the `Op` (region 7), the memory (8), the pointer cell `fp + o1`
(ghost 83), its page among the pages, its word's address (84, region 9), the pages' count (77). -/
def AtPgA (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ Com shape B d ∧ ∃ j, RowOp B j g d ∧ OpIn B j (g 25) ∧ g 54 = g 25 ∧
    MaAt B (g 59) ∧ g 83 = BitVec.ofNat 64 (cellA B j) ∧ cellA B j / 2 ^ 16 < B.a.mem.pages.size ∧
    g 84 = off B.a.pagesBuf (8 * (cellA B j / 2 ^ 16)) ∧ (g 77).toNat = B.a.mem.pages.size

/-- **At the local cell's page's load** (`pgB`): the `Op`, `o3` (58), the pointer cell's word (86), the local cell
`fp + o3` (88), its page among the pages, its word's address (85, region 9). -/
def AtPgB (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ Com shape B d ∧ ∃ j, RowOp B j g d ∧ OpIn B j (g 25) ∧ g 54 = g 25 ∧
    g 58 = BitVec.ofNat 64 (opOf B j).2.2.1 ∧ CellIn shape B (cellA B j) (g 86) ∧
    g 88 = BitVec.ofNat 64 (cellB B j) ∧ cellB B j / 2 ^ 16 < B.a.mem.pages.size ∧
    g 85 = off B.a.pagesBuf (8 * (cellB B j / 2 ^ 16))

/-- **At the pointer cell's load** (`celA`): `o2`, `o3` (57, 58), the mode's byte (91), the pointer cell's word (86,
region 7), the local cell (88) and its page's address or `0` (89). -/
def AtCelA (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ Com shape B d ∧ ∃ j, RowOp B j g d ∧
    g 57 = BitVec.ofNat 64 (opOf B j).2.1 ∧ g 58 = BitVec.ofNat 64 (opOf B j).2.2.1 ∧ g 91 = modeG B j ∧
    CellIn shape B (cellA B j) (g 86) ∧ g 88 = BitVec.ofNat 64 (cellB B j) ∧
    g 89 = pageOr B (cellB B j / 2 ^ 16)

/-- **At the local cell's load** (`celB`): the local cell's word (87, region 7), the pointer cell's low limb (70). -/
def AtCelB (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh shape B g ∧ Com shape B d ∧ ∃ j, RowOp B j g d ∧
    g 57 = BitVec.ofNat 64 (opOf B j).2.1 ∧ g 58 = BitVec.ofNat 64 (opOf B j).2.2.1 ∧ g 91 = modeG B j ∧
    CellIn shape B (cellB B j) (g 87) ∧ g 70 = kWord ((cellW B (cellA B j)).limb 0)

end

section
variable [Host] {k : Nat} {B : Blk}

/-- **The `Op`'s tag check**: a stop, the pointer cell's page's load, the local cell's, or the pointer cell's load. -/
theorem op_step (hp : Placed code k) (hpre : B.Pre shape) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) opC (AtOp B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done shape B k ProverAsm.Contract.Layout.FillPieces.derefTl st' ∨
      ∃ g', (At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgA
        (AtPgA B) g' st' ∨
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) pgB (AtPgB B) g' st' ∨
      At2 k B.m0 8 (OutB B.S shape.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) celA (AtCelA B) g' st') ∧
        g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hrow, hra, eRow, e38, e54, hpcl, hopR⟩ := hA.p
  have hc : shape.IsCut opC = true := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOp ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  obtain ⟨⟨e1, e2⟩, e3⟩ := by simpa only [Bool.and_eq_true] using wOp_edges
  obtain ⟨⟨⟨-, f1⟩, f2⟩, f3⟩ := by simpa only [Bool.and_eq_true] using wOp_frame
  replace f1 := fo f1
  replace f2 := fo f2
  replace f3 := fo f3
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  set E := opC.envAt k g st.data with hE
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hj32 : (g 26).toNat < 32 := by
    have := hrow.1
    have := hrow.2.1
    have : B.cnt shape ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega
  -- the `Op`: its tag, offsets and mode
  have hT : WordAt E.mem0 (E.base 7 + BitVec.ofNat 64 0) 1 (Block.opTag B.a.prog[(row B j).pc]) := by
    rw [show E.base 7 = g 25 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact wordAt_cut hpre hS8 hc hA (Block.OpAt.tagWord hopR)
  have hgetD : B.a.prog.getD (row B j).pc default = B.a.prog[(row B j).pc] := by
    unfold Array.getD
    split
    · rfl
    · exact absurd hpcl ‹_›
  have hops : ∀ {x y z : Nat} {md : LeanVM.Semantics.DerefMode},
      B.a.prog[(row B j).pc] = .deref x y z md → opOf B j = (x, y, z, md) := fun h => by
    unfold opOf
    rw [hgetD, h]
  have hloads : ∀ {x y z : Nat} {md : LeanVM.Semantics.DerefMode}, B.a.prog[(row B j).pc] = .deref x y z md →
      E.load 7 4 4 = BitVec.ofNat 64 x ∧ E.load 7 8 4 = BitVec.ofNat 64 y ∧ E.load 7 12 4 = BitVec.ofNat 64 z ∧
        UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (E.load 7 1 1)) =
          BitVec.ofNat 64 (derefModeByte md).toNat :=
    fun h => by
      have hop := hopR
      rw [h] at hop
      obtain ⟨hx, hy, hz⟩ := OpAt.derefOffs hop
      refine ⟨ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_cut hpre hS8 hc hA hx),
        ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_cut hpre hS8 hc hA hy),
        ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (wordAt_cut hpre hS8 hc hA hz), ?_⟩
      rw [ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide)
        (wordAt_cut hpre hS8 hc hA (OpAt.modeWord hop)), byte_eval (UInt8.toNat_lt _)]
  -- the row's `fp`
  have lfp : E.load 6 4 4 = BitVec.ofNat 64 (row B j).fp :=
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
        (.load 8 16 8))).eval E = !decide (ProverAsm.Model.Witness.Tables.addU32 (row B j).fp y / 2 ^ 16 <
          B.a.mem.pages.size) := fun o y ho => by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (E.load 6 4 4) (o.eval E))) (BitVec.ofNat 64 16)) (E.load 8 16 8)) = _
    rw [lfp, ho, lcnt, pageS_eval, pageLt_eval (by have := Block.addU32_lt (row B j).fp y; omega) hsz]
  have tag : (SBool.not (.cmp .eq .W8 (.load 7 0 1) (.lit 3))).eval E = false →
      ∃ x y z md, B.a.prog[(row B j).pc] = .deref x y z md :=
    fun h => Block.deref_of_tag hT (by simpa only [SBool.eval, Sym.eval, Bool.not_eq_false'] using h)
  -- what every leaf keeps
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
  have hrowAt : ∀ {d : MachineData}, (∀ q, B.a.reads q → d.dmem.get? q = st.data.dmem.get? q) →
      RowAt B j (g 23) d := fun h => rowAt_agree hra h
  refine ⟨fun st' h => (stop_leaf (by decide) hc hA h.1 wOp_stops (fun _ => stop_site hp (by decide))
      h.2.2).mono fun _ h => .inl (.inr h),
    fun st' ⟨hm, ⟨c1, c2, c3, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c1, c2, c3, _⟩, hpc⟩ => ?_,
    fun st' ⟨hm, ⟨c1, c2, _⟩, hpc⟩ => ?_, trivial⟩
  · -- both cells past the pages: the pointer cell's load (`Cell::UNWRITTEN`)
    obtain ⟨x, y, z, md, hop⟩ := tag c3
    have hok : OpOk B j := ⟨hpcl, x, y, z, md, hop⟩
    obtain ⟨la, lb, lc, lm⟩ := hloads hop
    have ho := hops hop
    have hA' : ¬ cellA B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 4 4) x la).symm.trans c2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [cellA, ho]; exact this
    have hB' : ¬ cellB B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 12 4) z lc).symm.trans c1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [cellB, ho]; exact this
    set g' := gOf σOp_1 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hcA : CellIn shape B (cellA B j) (g' 86) := Block.cellIn_unwritten hpre (by omega)
    have hc' : shape.IsCut celA = true := by decide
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
          hrowAt fun q h => reads_move hpre hS8 hc hA hm f1 h, eRow, hok, e38,
          by show E.load 6 4 4 = _; exact lfp, by show E.load 7 4 4 = _; rw [la, ho]⟩,
        by show E.load 7 8 4 = _; rw [lb, ho], by show E.load 7 12 4 = _; rw [lc, ho],
        by show UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (E.load 7 1 1)) = _; rw [lm, modeG, ho], hcA,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 12 4)) = _
          rw [lfp, lc, Block.cellIx_eval, cellB, ho],
        by
          show (0 : BitVec 64) = pageOr B _
          unfold pageOr
          split
          · exact absurd ‹_› hB'
          · rfl⟩)), rfl⟩)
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
  · -- the pointer cell past the pages, the local cell's page's load
    obtain ⟨x, y, z, md, hop⟩ := tag c3
    have hok : OpOk B j := ⟨hpcl, x, y, z, md, hop⟩
    obtain ⟨la, -, lc, -⟩ := hloads hop
    have ho := hops hop
    have hA' : ¬ cellA B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 4 4) x la).symm.trans c2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [cellA, ho]; exact this
    have hB' : cellB B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 12 4) z lc).symm.trans c1; simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      rw [cellB, ho]; exact this
    set g' := gOf σOp_2 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hcA : CellIn shape B (cellA B j) (g' 86) := Block.cellIn_unwritten hpre (by omega)
    have hpw := hpages _ hB'
    have e85 : g' 85 = off B.a.pagesBuf (8 * (cellB B j / 2 ^ 16)) := by
      show BinOp.apply .add .W64 (E.load 8 8 8) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
        (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 12 4))) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 8)) = _
      rw [lfp, lc, pageS_eval, lbuf, add64, mul64, mul8_eq, cellB, ho]
    have hc' : shape.IsCut pgB = true := by decide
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
          hrowAt fun q h => reads_move hpre hS8 hc hA hm f2 h, eRow, hok, e38,
          by show E.load 6 4 4 = _; exact lfp, by show E.load 7 4 4 = _; rw [la, ho]⟩,
        ⟨hpcl, hopR⟩, e54, by show E.load 7 12 4 = _; rw [lc, ho], hcA,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 12 4)) = _
          rw [lfp, lc, Block.cellIx_eval, cellB, ho],
        hB', e85⟩)), rfl⟩)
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
  · -- the pointer cell's page's load
    obtain ⟨x, y, z, md, hop⟩ := tag c2
    have hok : OpOk B j := ⟨hpcl, x, y, z, md, hop⟩
    obtain ⟨la, -, -, -⟩ := hloads hop
    have ho := hops hop
    have hA' : cellA B j / 2 ^ 16 < B.a.mem.pages.size := by
      have := (pc (.load 7 4 4) x la).symm.trans c1; simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      rw [cellA, ho]; exact this
    set g' := gOf σOp_3 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hpw := hpages _ hA'
    have e84 : g' 84 = off B.a.pagesBuf (8 * (cellA B j / 2 ^ 16)) := by
      show BinOp.apply .add .W64 (E.load 8 8 8) (BinOp.apply .mul .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32
        (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 4 4))) (BitVec.ofNat 64 16)) (BitVec.ofNat 64 8)) = _
      rw [lfp, la, pageS_eval, lbuf, add64, mul64, mul8_eq, cellA, ho]
    have hc' : shape.IsCut pgA = true := by decide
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
          hrowAt fun q h => reads_move hpre hS8 hc hA hm f3 h, eRow, hok, e38,
          by show E.load 6 4 4 = _; exact lfp, by show E.load 7 4 4 = _; rw [la, ho]⟩,
        ⟨hpcl, hopR⟩, e54, by show MaAt B (g 59); rw [g59]; exact hmaR,
        by
          show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (E.load 6 4 4) (E.load 7 4 4)) = _
          rw [lfp, la, Block.cellIx_eval, cellA, ho],
        hA', e84, by show (E.load 8 16 8).toNat = _; rw [lcnt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]⟩), rfl⟩)
    · -- the aliases: the row, the `Op`, the memory, the page's word
      simp only [pgA, rowAl, List.mem_cons, List.not_mem_nil, or_false, List.cons_append, List.nil_append] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show g 90 = g 23 + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
        exact eRow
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

end ProverAsm.Layout.FillJob.Block.Deref
