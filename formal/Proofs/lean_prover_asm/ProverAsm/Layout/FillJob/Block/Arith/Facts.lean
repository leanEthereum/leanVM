module

public import ProverAsm.Layout.FillJob.Block.Site
public import ProverAsm.Layout.FillJob.Block.Arith.Cuts
public import ProverAsm.Layout.FillJob.Block.Row24

/-!
# `Arith`'s block closure: the facts at its cuts

The block (`Blk`) of `Arith`'s trampoline for `XOR` (`isXor`) or `MUL`: its rows `32 t + j` of the table's trace
rows (`rowsOf`), each row's `Op` an `XOR` or a `MUL` of operands `a`, `b`, `c` (`ops`), the two read cells `fp + a`
and `fp + b` (`u32` sums), the nine sites' indices `pc`, `fp`, `a`, `b`, `c`, `ra`, `rb`, `rc`, `bytecode_read`
(`xOf`).

A row's facts before site `s` (`TF`): the row (region 6, ghost 23, its address stored at `16(%rsp)`, ghost 90), its
`Op`, `fp`, `a`, `b`, `c` (ghosts 55 … 58), the cells' limbs (70 … 75), the values of the sites before `s` (60 …
67, `kWord (g_at x)`), site `s`'s index (38, but at sites 2 … 5, whose indices are 55 … 58).
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows Xrow Op ternaryOperands addU32)
open ProverAsm.Layout.FillJob.Block (Blk Sites)

@[expose] public section

/-- The table's trace rows. -/
def rowsOf (isXor : Bool) (a : FillArgs) : Array Xrow := if isXor then a.trace.xor else a.trace.mul

/-- The block's row `j`. -/
abbrev row (isXor : Bool) (B : Blk) (j : Nat) : Xrow := (rowsOf isXor B.a).getD (B.start + j) default

/-- The row's `Op`'s operands. -/
abbrev ops (isXor : Bool) (B : Blk) (j : Nat) : Nat × Nat × Nat :=
  ternaryOperands (B.a.prog.getD (row isXor B j).pc default)

/-- Site `s`'s index of row `j`. -/
def xOf (isXor : Bool) (B : Blk) (j : Nat) : Nat → Nat
  | 1 => (row isXor B j).pc
  | 2 => (row isXor B j).fp
  | 3 => (ops isXor B j).1
  | 4 => (ops isXor B j).2.1
  | 5 => (ops isXor B j).2.2
  | 6 => (row isXor B j).ra
  | 7 => (row isXor B j).rb
  | 8 => (row isXor B j).rc
  | _ => (row isXor B j).bytecodeRead

/-- The ghost holding site `s`'s value, `s ≤ 8` (site 9's is no cut's). -/
def valG (s : Nat) : Nat := 59 + s

/-- The word of the memory's cell `c`. -/
abbrev cellW (B : Blk) (c : Nat) : LeanVM.Parameters.E := (B.a.mem.cell c).word

/-- The first read cell, `fp + a`, and the second, `fp + b`. -/
abbrev cellA (isXor : Bool) (B : Blk) (j : Nat) : Nat := addU32 (row isXor B j).fp (ops isXor B j).1
abbrev cellB (isXor : Bool) (B : Blk) (j : Nat) : Nat := addU32 (row isXor B j).fp (ops isXor B j).2.1

/-- The row's `Op`: below the program's length, an `XOR` or a `MUL`. -/
def OpOk (isXor : Bool) (B : Blk) (j : Nat) : Prop :=
  ∃ h : (row isXor B j).pc < B.a.prog.size, ∃ a b c, B.a.prog[(row isXor B j).pc] = .xor a b c ∨
    B.a.prog[(row isXor B j).pc] = .mul a b c

section
variable [Kraken.Labels] (isXor : Bool) (B : Blk)

/-- **The row** at `a`, row `j` of the block: its 24 bytes are bytes the claims read, not wrapping. -/
def RowAt (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  XrowAt d.dmem a (row isXor B j) ∧ NoWrap a 24 ∧ ∀ i < 24, B.a.reads (a + BitVec.ofNat 64 i)

/-- **A row's facts before site `s`.** -/
def TF (j s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 90 = g 23 ∧ RowAt isXor B j (g 23) d ∧ OpOk isXor B j ∧
    g 55 = BitVec.ofNat 64 (row isXor B j).fp ∧ g 56 = BitVec.ofNat 64 (ops isXor B j).1 ∧
    g 57 = BitVec.ofNat 64 (ops isXor B j).2.1 ∧ g 58 = BitVec.ofNat 64 (ops isXor B j).2.2 ∧
    g 70 = kWord ((cellW B (cellA isXor B j)).limb 0) ∧ g 71 = kWord ((cellW B (cellA isXor B j)).limb 1) ∧
    g 72 = kWord ((cellW B (cellA isXor B j)).limb 2) ∧ g 73 = kWord ((cellW B (cellB isXor B j)).limb 0) ∧
    g 74 = kWord ((cellW B (cellB isXor B j)).limb 1) ∧ g 75 = kWord ((cellW B (cellB isXor B j)).limb 2) ∧
    (∀ s' < min s 9, 1 ≤ s' → g (valG s') = kWord ((B.a.ctx (.arith isXor)).gAt (xOf isXor B j s'))) ∧
    ((s = 1 ∨ 6 ≤ s) → g 38 = BitVec.ofNat 64 (xOf isXor B j s))

end

/-- The ghosts `TF` reads. -/
def tfKeep : List Nat := [23, 38, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 73, 74, 75, 90]

/-- **`Arith`'s sites.** -/
def sites [Kraken.Labels] (isXor : Bool) : Sites where
  TF := TF isXor
  x := fun B j s => xOf isXor B j s
  last := 9
  keep := tfKeep
  move := by
    intro B j s g g' d d' h hg hrd
    have e : ∀ x ∈ tfKeep, g' x = g x := hg
    obtain ⟨g90, ⟨hx, hnw, hr⟩, hop, g55, g56, g57, g58, g70, g71, g72, g73, g74, g75, hv, g38⟩ := h
    refine ⟨by rw [e 90 (by decide), e 23 (by decide)]; exact g90,
      by rw [e 23 (by decide)]; exact ⟨Block.U6At.agree hx fun i hi => hrd _ (hr i hi), hnw, hr⟩, hop,
      (e 55 (by decide)).trans g55, (e 56 (by decide)).trans g56, (e 57 (by decide)).trans g57,
      (e 58 (by decide)).trans g58, (e 70 (by decide)).trans g70, (e 71 (by decide)).trans g71,
      (e 72 (by decide)).trans g72, (e 73 (by decide)).trans g73, (e 74 (by decide)).trans g74,
      (e 75 (by decide)).trans g75, fun s' hs' h1 => ?_, fun h => (e 38 (by decide)).trans (g38 h)⟩
    have hv' : valG s' ∈ tfKeep := by
      have : s' < 9 := Nat.lt_of_lt_of_le hs' (Nat.min_le_right _ _)
      rcases (by omega : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [e _ hv']
    exact hv s' hs' h1

end

end ProverAsm.Layout.FillJob.Block.Arith
