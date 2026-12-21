module

public import NativeRustcVmArm.Spec.Bus

/-! Named input and output regions of the cubic `accumulate_side` call. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)

public section

abbrev nA (m : MachineData) : Nat := (stackArg m 8).toNat
abbrev fpsA (m : MachineData) : Array EW := (accArgs m).1
abbrev wA (m : MachineData) : Array EW := (accArgs m).2.1
abbrev betaA (m : MachineData) : EW := (accArgs m).2.2.1
abbrev ptA (m : MachineData) : Array EW := (accArgs m).2.2.2.1
abbrev treeA (m : MachineData) : EW := (accArgs m).2.2.2.2

/-- The blocks with the heights and row counts read from the layout. -/
abbrev BA (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block) : Array BusBlockW :=
  (bl.map (blockW L.tableLogHeights rows)).toArray

@[expose] def written (m : MachineData) : List (BitVec 64 × Nat) :=
  [(m.regs.X0.toBitVec, 32), (m.regs.X1.toBitVec, formsBytes), (m.regs.X2.toBitVec, formBufBytes)]

@[expose] def inputs (m : MachineData) (n : Nat) : List (BitVec 64 × Nat) :=
  [(m.regs.X4.toBitVec, 16 * n), (m.regs.X6.toBitVec, layoutBytes),
    (m.regs.X7.toBitVec, busLayoutBytes), (m.regs.SP.toBitVec, 64),
    ((stackArg m 16).toBitVec, 24 * (stackArg m 24).toNat),
    ((stackArg m 32).toBitVec, 24), ((stackArg m 40).toBitVec, 24 * (stackArg m 48).toNat),
    ((stackArg m 56).toBitVec, 24)] ++
  (if (stackArg m 8).toNat = 0 then [] else [((stackArg m 0).toBitVec, 24 * nA m)])

section
variable [Kraken.Labels]

structure Pre (L : LayoutW) (rows : Array Nat) (bl : List NativeRustcVm.Data.Block)
    (Fm : Array (Array FormW)) (SL : BusLayoutW) (m : MachineData) : Prop where
  stack : StackOk m accumulateSideStack
  rodata : RodataAt m accumulateSideStack
  side : m.regs.X3.toNat < 3
  forms : FormsAt m.dmem m.regs.X1.toBitVec Fm
  blen : 1 ≤ bl.length
  count : m.regs.X5.toNat = bl.length
  bown : ∀ x ∈ bl, x.owner < nTables ∧ x.tuple < NativeRustcVm.Data.tuples.length
  blocks : NativeRustcVm.BytesAt m.dmem m.regs.X4.toBitVec
    (bl.flatMap NativeRustcVm.Data.Block.bytes)
  lay : LayoutWAt m.dmem m.regs.X6.toBitVec L
  rows_size : rows.size = nTables
  rowsW : NativeRustcVm.WordsAt m.dmem (off m.regs.X6.toBitVec 80) (rows.toList.map Nat.toUInt64)
  sl : BusLayoutWAt m.dmem m.regs.X7.toBitVec SL
  sl_size : SL.tables.size = bl.length
  pn : (stackArg m 48).toNat < 64
  fits : SideFits Fm m.regs.X3.toNat (BA L rows bl) SL (fpsA m) (wA m) (betaA m) (ptA m)
    (treeA m)
  outputApart : (written m).Pairwise (fun x y ↦ Apart x.1 x.2 y.1 y.2)
  outputOk : ∀ x ∈ written m, InOk m x.1 x.2 accumulateSideStack ∧ RodataApart x.1 x.2
  inputOk : ∀ x ∈ inputs m bl.length, InOk m x.1 x.2 accumulateSideStack ∧
    ∀ y ∈ written m, Apart x.1 x.2 y.1 y.2

theorem pre_of {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
    {Fm : Array (Array FormW)} {SL : BusLayoutW} {m : MachineData}
    (h : AccumulateSidePre L rows bl Fm SL m) : Pre L rows bl Fm SL m := by
  obtain ⟨hs, hr, hside, hf, hb, hc, hown, hblocks, hl, hrows, hrw, hsl,
    hsize, hpn, hfit, hapart, hout, hin⟩ := h
  exact ⟨hs, hr, hside, hf, hb, hc, hown, hblocks, hl, hrows, hrw, hsl,
    hsize, hpn, hfit, hapart, hout, hin⟩

end
end

end NativeRustcVmArm.Bus.AccumulateSide
