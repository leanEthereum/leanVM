module

public import ProverAsm.Layout.FillJob.Block.Arith.Loop
public import ProverAsm.Layout.FillJob.Block.Cell
public import ProverAsm.Layout.FillJob.Block.Set.Row

/-!
# `Arith`'s block closure: the row's load

`row_step`: from the row's load (`rowC`, `AtRow`) the row's `pc` (a panic past the program) and the `Op`'s tag
check (`opC`, `AtOp`); the program's `Op` at the row's `pc` and the memory's 32 bytes (`ctx`'s word at `32`) new
read-only regions of read bytes.
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)
open ProverAsm.Layout.FillJob.Block.Set (opOff_eq)

@[expose] public section

/-- The row's address as the walks compute it: the chunk's buffer (ghost 37) plus `8 · 3 (i mod 2^14)` (51). -/
abbrev rowAddr (g : Nat → BitVec 64) : BitVec 64 := g 37 + g 51 * BitVec.ofNat 64 8

/-- **The row's `Op`** at `a`: the row's `pc` below the program's length, the `Op` there, its 48 bytes read. -/
def OpIn (isXor : Bool) (B : Blk) (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  ∃ h : (row isXor B j).pc < B.a.prog.size, OpAt d.dmem a B.a.prog[(row isXor B j).pc] ∧
    ∀ i < 48, B.a.reads (a + BitVec.ofNat 64 i)

/-- **The facts at the `Op`'s tag check** (`opC`): the row (region 6), its address, its `pc` (ghost 38), the `Op`
(region 7, ghost 25 = 54). -/
def AtOp [Kraken.Labels] (isXor : Bool) (B : Blk) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ Com (shape isXor) B d ∧ ∃ j, RowF (shape isXor) B j g d ∧ RowAt isXor B j (g 23) d ∧
    rowAddr g = g 23 ∧ g 38 = BitVec.ofNat 64 (row isXor B j).pc ∧ g 54 = g 25 ∧ OpIn isXor B j (g 25) d

section
variable [Kraken.Labels] {isXor : Bool} {B : Blk}

omit [Kraken.Labels] in
/-- **The row at a leaf** from a cut, the row's bytes unchanged. -/
theorem rowAt_agree {j : Nat} {a : BitVec 64} {d d' : MachineData} (h : RowAt isXor B j a d)
    (hrd : ∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) : RowAt isXor B j a d' :=
  ⟨Block.U6At.agree h.1 fun i hi => hrd _ (h.2.2 i hi), h.2.1, h.2.2⟩

/-- **The memory's 32 bytes** (`Memory` at `ma`, its address `ctx`'s word at `32`): read, not wrapping. -/
theorem cells_reads {y : FillEnv} {d0 d : DataMem} (h : FillInv (.arith isXor) y B.a d0 d) :
    ∃ ma : BitVec 64, UsizeAt (restrictTo d B.a.reads) (off y.ctx 32) ma.toNat ∧
      CellsAt (restrictTo d B.a.reads) ma B.a.mem B.a.pages B.a.pagesBuf ∧
      ∀ i < 32, B.a.reads (ma + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, ⟨ma, hmaR, hcells⟩, -⟩ := FillInv.ctxAt_reads h
  refine ⟨ma, hmaR, hcells, fun i hi => ?_⟩
  obtain ⟨-, hlen, hvec, -⟩ := hcells
  rcases Nat.lt_or_ge i 24 with h24 | h24
  · exact vecAt_restrict hvec h24
  · have := (UsizeAt.of_restrictTo hlen).2 (i - 24) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega] at this

end

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool}

/-- **The row's load**: a stop, or the `Op`'s tag check. -/
theorem row_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) rowC
      (AtRow isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done (shape isXor) B k ProverAsm.Contract.Layout.FillJobArith.arithTl st' ∨
      ∃ g', At2 k B.m0 8 (OutB B.S (shape isXor).frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) opC
        (AtOp isXor B) g' st' ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hrow, hra⟩ := hA.p
  have hc : (shape isXor).IsCut rowC = true := by cases isXor <;> decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRow ⟨trivial, trivial, trivial⟩ ?_
  have r0 := wRow_stops
  refine ⟨fun st' h => (stop_leaf (by cases isXor <;> decide) hc hA h.1 r0 (fun _ => stop_site hp (by decide))
      h.2.2).mono fun _ h => .inl (.inr h),
    fun st' ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  obtain ⟨hsr, hnwR, hrR⟩ := hra
  set E := rowC.envAt k g st.data with hE
  set g' := gOf σRow_1 E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  obtain ⟨-, f1⟩ := by simpa only [Bool.and_eq_true] using wRow_frame
  replace f1 := fo (isXor := isXor) f1
  -- the program and the memory, in the restricted memory
  obtain ⟨-, -, -, -, ⟨pb, hpbR, hlenR, hops⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
  obtain ⟨ma, hmaR, -, hmaRd⟩ := cells_reads (B := B) hpre.2.1
  have hcm : (shape isXor).kind = .arith isXor := rfl
  have hpbE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 56) pb.toNat := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hpbR
  have hlenE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 64) B.a.prog.size := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hlenR
  have hmaE : UsizeAt st.data.dmem (g 20 + BitVec.ofNat 64 32) ma.toNat := by
    rw [g20]; exact usize_cut hpre hS8 hc hA hmaR
  have hl56 : E.load 3 56 8 = pb := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hpbE, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hl32 : E.load 3 32 8 = ma := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hmaE, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hl64 : E.load 3 64 8 = BitVec.ofNat 64 B.a.prog.size :=
    ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hlenE
  have hpc64 : (row isXor B j).pc < 2 ^ 64 := by
    rw [← hsr.1.2]; exact ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (by decide)
  have hl70 : E.load 7 0 4 = BitVec.ofNat 64 (row isXor B j).pc := by
    refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
    rw [show E.base 7 = g 23 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hsr.1
  have hlen64 : B.a.prog.size < 2 ^ 64 := hlenR.1
  have hpcl : (row isXor B j).pc < B.a.prog.size := by
    have := hc1.1
    simp only [SBool.eval, Sym.eval, ult64, eq64, hl64, hl70, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at this
    obtain ⟨h1, h2⟩ := this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt (by omega)] at h1
    have : B.a.prog.size ≠ (row isXor B j).pc := fun h => h2 (by rw [h])
    omega
  have hopR := hops (row isXor B j).pc hpcl
  have e25 : g' 25 = off pb (48 * (row isXor B j).pc) := by
    show BinOp.apply .add .W64 (E.load 3 56 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.load 7 0 4)
      (BinOp.apply .mul .W64 (E.load 7 0 4) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [add64, hl56, hl70, opOff_eq]
  have e59 : g' 59 = ma := hl32
  have e54 : g' 54 = g' 25 := rfl
  have eRow : rowAddr g' = g 23 := by
    have hal := hA.m.aliases rowA 7 0 (by rfl)
    rw [show E.base 7 = g 23 from rfl, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show g 37 + g 51 * BitVec.ofNat 64 8 = BinOp.apply .add .W64 (g 37) (BinOp.apply .mul .W64 (g 51) (BitVec.ofNat 64 8))
    rw [add64, mul64]
  have hopReads : ∀ i < 48, B.a.reads (off pb (48 * (row isXor B j).pc) + BitVec.ofNat 64 i) := fun i hi =>
    mem_of_restrictTo (hopR.1 i hi)
  have h0' : (opC.regions g')[0]? = some (Fragment.fragBase B.m0, (shape isXor).fs) := by
    show some (g 17, 4192) = _
    rw [hfb]
    cases isXor <;> rfl
  have h5' : (opC.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g 22, 56) = _
    rw [g22]
  have hrd : ∀ r, 7 ≤ r → ∀ b n, (opC.regions g')[r]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions (shape isXor).kind B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro r hr b n hb
    have hr9 : r < 9 := regions_lt (B := opC.toCut) hb
    rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl
    · have hb' : (some (g' 25, 48) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [e25]
      exact ⟨by decide, hopR.2.1, fun i hi => .inr (hopReads i hi)⟩
    · have hb' : (some (g' 59, 32) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [e59]
      obtain ⟨-, -, ⟨ma', hmaR', hcells⟩, -⟩ := FillInv.ctxAt_reads hpre.2.1
      have : ma' = ma := usize_unique (UsizeAt.of_restrictTo hmaR').1 (UsizeAt.of_restrictTo hmaR).1
      subst this
      exact ⟨by decide, hcells.1, fun i hi => .inr (hmaRd i hi)⟩
  -- the `Op` at the leaf
  have hopD : OpAt st'.data.dmem (off pb (48 * (row isXor B j).pc)) B.a.prog[(row isXor B j).pc] := by
    obtain ⟨-, -, -, -, ⟨pb', hpb', -, hops'⟩, -⟩ := ctx_leaf hpre hS8 hc hA hm f1
    have hpbD := usize_leaf' hpre hS8 hc hA hm f1 hpbR
    rw [usize_unique hpbD hpb']
    exact hops' _ hpcl
  have hc' : (shape isXor).IsCut opC = true := by cases isXor <;> decide
  refine .done _ (.inr ⟨g', hA.next (B := opC) hm hpc (σ := σRow_1) (p := 7) (lim := dirtyAll) wRow_edges
    (fresh_readsN hpre hS8 hk (fun r h1 h2 => by
        have : r < 9 := h2
        rcases (by omega : r = 7 ∨ r = 8) with rfl | rfl <;> decide)
      (fun r _ _ => by simp [opC]) (by decide) h0' h5' hrd)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h
      fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f1, j,
      ⟨hrow.1, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1, buf_leaf hpre hc hA hrow.2.2.2.2 hm f1⟩,
      rowAt_agree ⟨hsr, hnwR, hrR⟩ (fun q h => reads_move hpre hS8 hc hA hm f1 h), eRow,
      by show g' 38 = _; exact hl70, e54,
      ⟨hpcl, by show OpAt _ (g' 25) _; rw [e25]; exact hopD,
        by show ∀ i < 48, B.a.reads (g' 25 + BitVec.ofNat 64 i); rw [e25]; exact hopReads⟩⟩, rfl⟩)
  · -- the aliases: the row, the `Op` twice, the memory
    simp only [opC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · show BinOp.apply .add .W64 (g' 37) (BinOp.apply .mul .W64 (g' 51) (BitVec.ofNat 64 8)) =
        g 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, add64, mul64]
      exact eRow
    · show BinOp.apply .add .W64 (g' 52) (g' 53) = g' 25 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show g' 54 = g' 25 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      exact e54
    · have hmaD : UsizeAt st'.data.dmem (g 20 + BitVec.ofNat 64 32) ma.toNat := by
        rw [g20]; exact usize_leaf' hpre hS8 hc hA hm f1 hmaR
      show (opC.envAt k g' st'.data).load 3 32 8 = g' 59 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, e59,
        ProverAsm.Bus.X64.Coarsen.load_usize (b := g 20) (n := 96) rfl hmaD, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
  · -- `j < 32`
    simp only [opC, jB, List.mem_singleton] at hq
    subst hq
    show (g 26).toNat < 32
    have := hrow.1
    have := hrow.2.1
    have : B.cnt (shape isXor) ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
    omega

end

end

end ProverAsm.Layout.FillJob.Block.Arith
