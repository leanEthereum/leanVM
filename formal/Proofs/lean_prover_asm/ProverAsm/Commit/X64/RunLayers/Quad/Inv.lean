module

public import ProverAsm.Commit.X64.RunLayers.Quad.Calls
public import ProverAsm.Commit.X64.RunLayers.Lone.Inv
public import ProverAsm.Commit.X64.RunLayers.Loop

/-!
# The radix-4 closure: the block's invariant and the loop's facts

The block is `QuadArgs.shape`: four slabs of `q` rows of `n` words, group `r < q` the rows `r`,
`q + r`, `2q + r`, `3q + r`. At the loop's cuts it holds `a.shape.Rows d0 d j c` (`RunLayers/Rows`);
`a.shape.Rows d0 d q 0` is `QuadPost`'s block (`Shape.Rows.post`).

From the loop on, the block is outer memory and the heap (`OutB`, `HB`); the closure's ends are
`Fin`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The block as outer memory -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The source's facts, when there is one. -/
theorem src_some (h : QuadPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) :
    p ≠ 0 ∧ NoWrap p (8 * len) ∧ len = a.bufLen ∧
      Mapped m0.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      OffStack m0 S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  rw [hs] at hm
  exact hm

omit [Host] in
instance : Blocks QuadPre QuadArgs.blk QuadArgs.be QuadArgs.shape QuadArgs.src where
  blk_eq _ := rfl
  be_eq _ := rfl
  in_none a hs := by simp [QuadArgs.shape, QuadArgs.inPtr, QuadArgs.blk, hs]
  in_some a _ _ hs := by simp [QuadArgs.shape, QuadArgs.inPtr, hs]
  src_ok {S a m p len} h hs := by
    obtain ⟨hp0, hnw, hlen, hm, ho, hap⟩ := src_some h hs
    obtain ⟨-, -, -, -, -, -, -, hb, -⟩ := pre_nums h
    refine ⟨hp0, hnw, ?_, hm, ho, hap⟩
    rw [hlen, QuadArgs.shape_start, QuadArgs.start]
    rw [Nat.add_mul, Nat.one_mul] at hb
    exact hb

/-- The outer memory from the loop on: the stack below the frame and the block. -/
abbrev OutB (S : Nat) (a : QuadArgs) (m0 : MachineData) : BitVec 64 → Prop :=
  OutBlk 680 S a.blk (8 * a.be) m0

/-- The heap from the loop on: the block. -/
abbrev HB (a : QuadArgs) : (Nat → BitVec 64) → BitVec 64 → Prop := HBlk a.blk (8 * a.be)

/-- The closure's ends: the return with `QuadPost`, or a stop entry. -/
def Fin (S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ QuadPost S a m0 st.data) ∨ AtStop st

end

/-! ## The loop's facts -/

section
variable [Host]

/-- The three twiddles, in ghosts `29` to `31`. -/
def TwG (a : QuadArgs) (g : Nat → BitVec 64) : Prop :=
  g 29 = (twiddleOf a.N a.layer a.gb).lane.toBitVec ∧
    g 30 = (twiddleOf a.N (a.layer + 1) (2 * a.gb)).lane.toBitVec ∧
    g 31 = (twiddleOf a.N (a.layer + 1) (2 * a.gb + 1)).lane.toBitVec

/-- Group `i`'s rows: its index (`41`), its rows in the block (`42` to `45`), its first row in the
source (`46`), or `0` without one; the source's others in the frame at `584(%rsp)` to `600(%rsp)`. -/
def GrpG (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop :=
  g 41 = BitVec.ofNat 64 i ∧ g 42 = a.shape.row 0 i ∧ g 43 = a.shape.row 1 i ∧ g 44 = a.shape.row 2 i ∧
    g 45 = a.shape.row 3 i ∧
    match a.src with
    | none => g 46 = 0
    | some (p, _) => g 46 = a.shape.srow p 0 i ∧ ∀ s, 1 ≤ s → s < 4 →
        wordOf d.dmem (fBase 680 m0 + BitVec.ofNat 64 (584 + 8 * s)) 8 = (a.shape.srow p s i).toNat

/-- **The loop's facts**: `P11`, the twiddles, `quarter` and `num_ntts`, which is not zero (the
setup's division by it). -/
def QL (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P11 S a m0 g d ∧ TwG a g ∧ g 55 = BitVec.ofNat 64 a.q ∧ g 56 = BitVec.ofNat 64 a.n ∧ 0 < a.n

/-- **The loop's head** (`c193`): group `i < q` next, the groups before it done. -/
def P193 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  QL S a m0 g d ∧ ∃ i < a.q, GrpG a m0 g d i ∧ a.shape.Rows m0.dmem d.dmem i 0

/-- **The return's block** (`c1431`): every group done. -/
def P1431 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ a.shape.Rows m0.dmem d.dmem a.q 0

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
