module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Defs
public import NativeRustcVm.KeccakGkr.Open
public import NativeRustcVmX64.Rodata

/-! # The padded input-window table and the prefix computed by the outer loop -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 NativeRustcVm NativeRustcVm.Transcript NativeRustcVmX64.Transcript
open NativeVm.Model NativeVm.Math.Keccak LeanVM.Protocol.Verifier

@[expose] public section

abbrev tableA [Labels] (v : Nat) : BitVec 64 := off inputWindowsRegion.addr (64 * v)
def firstWindow (v : Nat) : Window := (inputWordWindows v).headD default
def secondWindow (v : Nat) : Window := (inputWordWindows v)[1]?.getD default
def twoWindows (v : Nat) : Bool := v == iwW58 || v == iwW66

def scale (gamma : EW) (rho slots : Array EW) (v : Nat) (w : Window) : EW :=
  (gamma * rho.getD v 0) * slots.getD w.slot 0

def rowPrefix (gamma : EW) (rho slots row : Array EW) (v : Nat) : Array EW :=
  wordsPrefix row v inputWordWindows (·.fromBit) (scale gamma rho slots)

def advance (gamma : EW) (rho slots row : Array EW) (v : Nat) (w : Window) : Array EW :=
  windowPrefix row w.fromBit w.toBit w.len (scale gamma rho slots v w)

end

public section

theorem wordCount : keccakInputWords = 21 := rfl

theorem windows_shape : ∀ v < 21, inputWordWindows v =
    if twoWindows v then [firstWindow v, secondWindow v] else [firstWindow v] := by
  decide +kernel
theorem wnd_fit : ∀ v < 21,
    let good := fun w : Window ↦ w.slot < 64 ∧ 0 < w.len ∧ w.fromBit + w.len ≤ 64 ∧ w.toBit + w.len ≤ 64
    good (firstWindow v) ∧ (twoWindows v = true → good (secondWindow v)) := by
  decide +kernel

theorem first_to : ∀ v < 21, (firstWindow v).toBit = 0 := by decide +kernel
theorem second_from : ∀ v < 21, twoWindows v = true → (secondWindow v).fromBit = 0 := by decide +kernel

theorem second_test : ∀ v < 21,
    decide ((18446744073709551599#64 + BitVec.ofNat 64 v).toNat < (18446744073709551614#64).toNat) =
      !twoWindows v := by decide +kernel

private theorem table_get : ∀ v < 21, ∀ j < 8,
    Data.keccakInputWindows[8 * v + j]?.getD 0 =
      ((Data.windowWords (firstWindow v)) ++ (Data.windowWords (secondWindow v)))[j]?.getD 0 := by
  decide +kernel

private theorem table_len : Data.keccakInputWindows.length = 168 := by decide +kernel

/-- The selected entry holds both windows, with an all-zero padded second window when absent. -/
theorem table_at [Labels] {m : MachineData} (h : InputWindowsAt m) {v : Nat} (hv : v < 21) :
    WordsAt m.dmem (tableA v) (Data.windowWords (firstWindow v) ++ Data.windowWords (secondWindow v)) := by
  apply NativeRustcVm.wordsAt_iff.mpr
  intro j hj
  have hj8 : j < 8 := by simpa [Data.windowWords] using hj
  have hi : 8 * v + j < Data.keccakInputWindows.length := by rw [table_len]; omega
  have hw := (show WordsAt m.dmem inputWindowsRegion.addr Data.keccakInputWindows from h).getElem hi
  have he := table_get v hv j hj8
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some] at he
  rw [he, show 8 * (8 * v + j) = 64 * v + 8 * j by omega] at hw
  simpa only [tableA, off_add] using hw

theorem advance_size (gamma : EW) (rho slots row : Array EW) (v : Nat) (w : Window) :
    (advance gamma rho slots row v w).size = row.size := windowPrefix_size ..

theorem prefix_size (gamma : EW) (rho slots row : Array EW) (v : Nat) :
    (rowPrefix gamma rho slots row v).size = row.size := wordsPrefix_size ..

theorem prefix_succ (gamma : EW) (rho slots row : Array EW) {v : Nat} (hv : v < 21) :
    let p := rowPrefix gamma rho slots row v
    let p' := advance gamma rho slots p v (firstWindow v)
    rowPrefix gamma rho slots row (v + 1) =
      if twoWindows v then advance gamma rho slots p' v (secondWindow v) else p' := by
  unfold rowPrefix
  rw [wordsPrefix_succ, windows_shape v hv]
  split <;> rfl

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows
