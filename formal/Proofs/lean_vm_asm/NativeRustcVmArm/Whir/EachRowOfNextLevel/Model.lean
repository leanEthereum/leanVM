module

public import NativeRustcVmArm.Spec.Whir
public meta import NativeRustcVm.Whir.Rep

/-! The continuing iterator visits queries in order, updating the running sum and the next
power of λ after every authenticated leaf. An unavailable leaf stops the iterator. -/

namespace NativeRustcVmArm.Whir.EachRowOfNextLevel

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm (ewOf)

@[expose] public section

abbrev qsOf (m : MachineData) := wordSlice m m.regs.X1.toBitVec m.regs.X2.toNat
abbrev alphasOf (m : MachineData) := slice m m.regs.X4 m.regs.X5
abbrev bat (m : MachineData) := (eachRowEnv m 0).toBitVec
abbrev pow (m : MachineData) := (eachRowEnv m 1).toBitVec
abbrev lam (m : MachineData) := (eachRowEnv m 2).toBitVec
abbrev lambdaOf (m : MachineData) := ewOf m.dmem (lam m)
abbrev folded (m : MachineData) (words : Array UInt64) := foldRow (lanesOf m.regs.X0.toNat words) (alphasOf m)

/-- The order of the machine's two updates: add the current power times the row, then advance
that power. -/
def rowStep (m : MachineData) (acc : EW × EW) (words : Array UInt64) : EW × EW :=
  (acc.1 + acc.2 * folded m words, acc.2 * lambdaOf m)

/-- Finish the iterator starting with the `j`th query and with the supplied accumulator. -/
def remaining (rows : RowsW) (m : MachineData) (j : Nat) (acc : EW × EW) : Option (EW × EW) :=
  (((qsOf m).toList.drop j).mapM rows.leaf).map (·.foldl (rowStep m) acc)

end

public section

variable {m : MachineData} {rows : RowsW}

theorem qs_size : (qsOf m).size = m.regs.X2.toNat := by simp [wordSlice]

theorem remaining_succ {j : Nat} (h : j < (qsOf m).size) (acc : EW × EW) :
    remaining rows m j acc = (rows.leaf (qsOf m)[j]).bind
      (fun ws ↦ remaining rows m (j + 1) (rowStep m acc ws)) := by
  have hl : j < (qsOf m).toList.length := by simpa using h
  unfold remaining
  rw [List.drop_eq_getElem_cons hl, List.mapM_cons, Array.getElem_toList]
  cases rows.leaf (qsOf m)[j] <;> cases ((qsOf m).toList.drop (j + 1)).mapM rows.leaf <;> rfl

theorem remaining_end (j : Nat) (h : (qsOf m).size ≤ j) (acc : EW × EW) :
    remaining rows m j acc = some acc := by
  unfold remaining
  rw [List.drop_of_length_le (by simpa using h)]
  rfl

theorem remaining_start : remaining rows m 0 (0, 1) =
    ((qsOf m).mapM rows.leaf).map (fun words ↦ words.foldl (rowStep m) (0, 1)) := by
  rw [Array.mapM_eq_mapM_toList, remaining, List.drop_zero]
  cases (qsOf m).toList.mapM rows.leaf <;> simp

theorem remaining_tag : (remaining rows m 0 (0, 1)).isSome = ((qsOf m).mapM rows.leaf).isSome := by
  rw [remaining_start]; exact Option.isSome_map

theorem remaining_value {b w : EW} (h : remaining rows m 0 (0, 1) = some (b, w))
    {words : Array (Array UInt64)} (hw : (qsOf m).mapM rows.leaf = some words) :
    b = batchedOf m.regs.X0.toNat (alphasOf m) words (lambdaOf m) := by
  rw [remaining_start, hw] at h
  exact (congrArg Prod.fst (Option.some.inj h)).symm

theorem lanes_bound {ws : Array UInt64} (h : ws.size ≤ NativeRustcVm.Transcript.maxLeafWords) (j : Nat) :
    (lanesOf j ws).size ≤ NativeRustcVm.Whir.laneCap := by
  unfold lanesOf
  split
  · have hl : NativeRustcVm.Transcript.maxLeafWords = NativeRustcVm.Whir.laneCap := by native_decide
    simpa only [Array.size_map, Array.size_reverse, hl] using h
  · simp only [extRow, Array.size_map, Array.size_range]
    change ws.size ≤ 64 at h
    change ws.size / 3 ≤ 64
    omega

end
end NativeRustcVmArm.Whir.EachRowOfNextLevel
