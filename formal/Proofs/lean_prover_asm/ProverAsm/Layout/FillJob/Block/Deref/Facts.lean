module

public import ProverAsm.Layout.FillJob.Block.Site
public import ProverAsm.Layout.FillJob.Block.Deref.Cuts
public import ProverAsm.Layout.FillJob.Block.Row24

/-!
# `DEREF`'s block closure: the facts at its cuts

The block (`Blk`) of `DEREF`'s trampoline: its rows `32 t + j` of the trace's `DEREF` rows, each row's `Op` a
`Deref` of offsets `o1`, `o2`, `o3` and a mode (`ops`, `mode`), the pointer cell `fp + o1` and the local cell
`fp + o3` (`u32` sums), the nine sites' indices `pc`, `fp`, `o1`, `o2`, `o3`, `r1`, `r2`, `r3`, `bytecode_read`
(`xOf`).

A row's facts before site `s` (`TF`): the row (region 6, ghost 23, its address stored at `24(%rsp)`, ghost 90), its
`Op`, `fp`, `o1`, `o2`, `o3` (ghosts 55 … 58), the mode's byte (91), the pointer cell's low limb (70) and the local
cell's limbs (73 … 75), the values of the sites before `s` (60 … 67, `kWord (g_at x)`), site `s`'s index (38, but at
sites 2 … 5, whose indices are 55 … 58).
-/

namespace ProverAsm.Layout.FillJob.Block.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows Drow Op addU32)
open ProverAsm.Layout.FillJob.Block (Blk Sites)

@[expose] public section

/-- The block's row `j`. -/
abbrev row (B : Blk) (j : Nat) : Drow := B.a.trace.deref.getD (B.start + j) default

/-- The row's `Op`'s offsets and mode, zero and `Cell` for another `Op` (as `derefRow`). -/
def opOf (B : Blk) (j : Nat) : Nat × Nat × Nat × LeanVM.Semantics.DerefMode :=
  match B.a.prog.getD (row B j).pc default with
  | .deref o1 o2 o3 mode => (o1, o2, o3, mode)
  | _ => (0, 0, 0, .cell)

/-- Site `s`'s index of row `j`. -/
def xOf (B : Blk) (j : Nat) : Nat → Nat
  | 1 => (row B j).pc
  | 2 => (row B j).fp
  | 3 => (opOf B j).1
  | 4 => (opOf B j).2.1
  | 5 => (opOf B j).2.2.1
  | 6 => (row B j).r1
  | 7 => (row B j).r2
  | 8 => (row B j).r3
  | _ => (row B j).bytecodeRead

/-- The ghost holding site `s`'s value, `s ≤ 8` (site 9's is no cut's). -/
def valG (s : Nat) : Nat := 59 + s

/-- The word of the memory's cell `c`. -/
abbrev cellW (B : Blk) (c : Nat) : LeanVM.Parameters.E := (B.a.mem.cell c).word

/-- The pointer cell, `fp + o1`, and the local cell, `fp + o3`. -/
abbrev cellA (B : Blk) (j : Nat) : Nat := addU32 (row B j).fp (opOf B j).1
abbrev cellB (B : Blk) (j : Nat) : Nat := addU32 (row B j).fp (opOf B j).2.2.1

/-- The row's `Op`: below the program's length, a `Deref`. -/
def OpOk (B : Blk) (j : Nat) : Prop :=
  ∃ h : (row B j).pc < B.a.prog.size, ∃ o1 o2 o3 mode, B.a.prog[(row B j).pc] = .deref o1 o2 o3 mode

/-- **The row's `Op`'s offsets and mode**, its `Op` the program's `Deref` at its `pc`. -/
theorem opOf_eq {B : Blk} {j o1 o2 o3 : Nat} {md : LeanVM.Semantics.DerefMode} (hpc : (row B j).pc < B.a.prog.size)
    (h : B.a.prog[(row B j).pc] = .deref o1 o2 o3 md) : opOf B j = (o1, o2, o3, md) := by
  have hg : B.a.prog.getD (row B j).pc default = B.a.prog[(row B j).pc] := by
    unfold Array.getD
    split
    · rfl
    · exact absurd hpc ‹_›
  unfold opOf
  rw [hg, h]

section
variable [Kraken.Labels] (B : Blk)

/-- **The row** at `a`, row `j` of the block: its 24 bytes are bytes the claims read, not wrapping. -/
def RowAt (j : Nat) (a : BitVec 64) (d : MachineData) : Prop :=
  DrowAt d.dmem a (row B j) ∧ NoWrap a 24 ∧ ∀ i < 24, B.a.reads (a + BitVec.ofNat 64 i)

/-- **A row's facts before site `s`.** -/
def TF (j s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 90 = g 23 ∧ RowAt B j (g 23) d ∧ OpOk B j ∧
    g 55 = BitVec.ofNat 64 (row B j).fp ∧ g 56 = BitVec.ofNat 64 (opOf B j).1 ∧
    g 57 = BitVec.ofNat 64 (opOf B j).2.1 ∧ g 58 = BitVec.ofNat 64 (opOf B j).2.2.1 ∧
    g 91 = BitVec.ofNat 64 (derefModeByte (opOf B j).2.2.2).toNat ∧
    g 70 = kWord ((cellW B (cellA B j)).limb 0) ∧ g 73 = kWord ((cellW B (cellB B j)).limb 0) ∧
    g 74 = kWord ((cellW B (cellB B j)).limb 1) ∧ g 75 = kWord ((cellW B (cellB B j)).limb 2) ∧
    (∀ s' < min s 9, 1 ≤ s' → g (valG s') = kWord ((B.a.ctx .deref).gAt (xOf B j s'))) ∧
    ((s = 1 ∨ 6 ≤ s) → g 38 = BitVec.ofNat 64 (xOf B j s))

end

/-- The ghosts `TF` reads. -/
def tfKeep : List Nat := [23, 38, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 70, 73, 74, 75, 90, 91]

/-- **`DEREF`'s sites.** -/
def sites [Kraken.Labels] : Sites where
  TF := TF
  x := xOf
  last := 9
  keep := tfKeep
  move := by
    intro B j s g g' d d' h hg hrd
    have e : ∀ x ∈ tfKeep, g' x = g x := hg
    obtain ⟨g90, ⟨hx, hnw, hr⟩, hop, g55, g56, g57, g58, g91, g70, g73, g74, g75, hv, g38⟩ := h
    refine ⟨by rw [e 90 (by decide), e 23 (by decide)]; exact g90,
      by rw [e 23 (by decide)]; exact ⟨Block.U6At.agree hx fun i hi => hrd _ (hr i hi), hnw, hr⟩, hop,
      (e 55 (by decide)).trans g55, (e 56 (by decide)).trans g56, (e 57 (by decide)).trans g57,
      (e 58 (by decide)).trans g58, (e 91 (by decide)).trans g91, (e 70 (by decide)).trans g70,
      (e 73 (by decide)).trans g73, (e 74 (by decide)).trans g74, (e 75 (by decide)).trans g75,
      fun s' hs' h1 => ?_, fun h => (e 38 (by decide)).trans (g38 h)⟩
    have hv' : valG s' ∈ tfKeep := by
      have : s' < 9 := Nat.lt_of_lt_of_le hs' (Nat.min_le_right _ _)
      rcases (by omega : s' = 1 ∨ s' = 2 ∨ s' = 3 ∨ s' = 4 ∨ s' = 5 ∨ s' = 6 ∨ s' = 7 ∨ s' = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [e _ hv']
    exact hv s' hs' h1

end

end ProverAsm.Layout.FillJob.Block.Deref
