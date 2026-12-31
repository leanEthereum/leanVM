module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVmArm.Rodata
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance

/-! Symbolic blocks for the three accumulation calls and the final bus outputs. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeRustcVmArm.Transcript (after)

@[expose] public section

def sFrame : SState := init [(7248, true)] (.ptr 0 0)
def sClear : SState := init [(7248, true), (390072, false)] (.ptr 0 0)
  [(.X19, .ptr 1 0), (.X29, .lit 101800)]
def sBody : SState := init [(7248, true), (390072, false)] (.ptr 0 0)
def sFpPush : SState := init [(7248, true), (390072, false)] (.ptr 0 0)
  [(.X25, .lit 1), (.X26, .ptr 0 5128)]
def sAccPush : SState := init [(7248, true), (390072, false)] (.ptr 0 0)
  [(.X27, .ptr 0 6936), (.X28, .ptr 0 3152), (.X29, .lit 369712)]
def sFpPull : SState := init [(7248, true), (390072, false)] (.ptr 0 0) [(.X26, .ptr 0 5128)]
def sAccPull : SState := init [(7248, true), (390072, false)] (.ptr 0 0)
  [(.X25, .ptr 0 3536), (.X29, .ptr 0 6936)]
def sCount := sBody
def sPoint : SState := init [(7248, true), (390072, false)] (.ptr 0 0) [(.X24, .ptr 1 366480)]
def sTotals : SState := init [(7248, true), (390072, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b53 := exec b53 sClear
sym_block run_b54 := exec b54 sFpPush
sym_block run_b55 := exec b55 sAccPush
sym_block run_b56 := exec b56 sFrame
sym_block run_b57 := exec b57 sFpPull
sym_block run_b58 := exec b58 sAccPull
sym_block run_b59 := exec b59 sFrame
sym_block run_b60 := exec b60 sCount
sym_block run_b61 := exec b61 sFrame
sym_block run_b62 := exec b62 sPoint
sym_block run_b63 := exec b63 sFrame
sym_block run_b64 := exec b64 sTotals

public section

abbrev fpRegs : List (XReg × Sym) :=
  [(.X0, .ptr 0 6936), (.X1, .ptr 0 3152), (.X2, .ptr 0 6736), (.X3, .ptr 0 6808),
   (.X4, .ptr 0 6640), (.X5, .ptr 0 6832), (.X6, .ptr 0 6856), (.X7, .ptr 0 6712)]

/-- The fingerprint call's four stack arguments. -/
abbrev fpArgs : List (Nat × Sym) :=
  [(0, .ptr 0 5128), (8, .ptr 0 5152), (16, .ptr 0 5176), (24, .ptr 0 5200)]

abbrev RegValues (S : SState) (xs : List (XReg × Sym)) : Prop :=
  xs.all (fun p ↦ S.reg p.1 == some p.2) = true

abbrev WordValues (S : SState) (r : Nat) (xs : List (Nat × Sym)) : Prop :=
  xs.all (fun p ↦ (List.range 8).all fun i ↦ findWrite r (p.1 + i) S.mem == some (p.2, i)) = true

theorem RegValues.get {S : SState} {xs : List (XReg × Sym)} (h : RegValues S xs)
    {r : XReg} {v : Sym} (hv : (r,v) ∈ xs) : S.reg r = some v :=
  beq_iff_eq.mp (List.all_eq_true.mp h _ hv)

theorem WordValues.get {S : SState} {r : Nat} {xs : List (Nat × Sym)} (h : WordValues S r xs)
    {o : Nat} {v : Sym} (hv : (o,v) ∈ xs) :
    ∀ i < 8, findWrite r (o + i) S.mem = some (v,i) :=
  fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ hv) i (List.mem_range.mpr hi))

abbrev triple (o : Nat) (a b c : Sym) : List (Nat × Sym) := [(o,a),(o+8,b),(o+16,c)]
abbrev oneWords (o : Nat) : List (Nat × Sym) := triple o (.lit 1) (.lit 0) (.lit 0)
abbrev copyWords (o src : Nat) : List (Nat × Sym) :=
  triple o (.load 0 src 8) (.load 0 (src+8) 8) (.load 0 (src+16) 8)

abbrev sideRegs : List XReg := [.X19, .X20, .X22, .X23, .X24]
abbrev sideAtoms : List (XReg × Sym) := sideRegs.map fun r ↦ (r, .reg r)

@[expose] def FitsWrites (S : SState) (localMax : Nat) (busHi : Nat := 0) (busLo : Nat := 0) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ localMax)) ||
    (w.r == 1 && decide (busLo ≤ w.off) && decide (w.off + w.n ≤ busHi))

abbrev sharedIv : List (Nat × Nat) := [(104, 3152), (3152, 5128), (6640, 6880), (7080, 7152)]

@[expose] def MissFrame (S : SState) (ivs : List (Nat × Nat)) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 &&
      ivs.all (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) ||
    (w.r != 0 && decide (w.off + w.n ≤ [7248,390072][w.r]?.getD 0))

abbrev accRegs (side o ol : Nat) (it : NativeRustcVm.Data.Item) (nb : Nat) : List (XReg × Sym) :=
  [(.X0, .ptr 0 o), (.X1, .reg .X19), (.X2, .bin .add .W64 (.reg .X19) (.lit 369712)),
   (.X3, .lit side), (.X4, .label (NativeRustcVmArm.itemLabel it)), (.X5, .lit nb),
   (.X6, .reg .X20), (.X7, .ptr 0 ol)]
abbrev accSlots (fp n w wn beta : Sym) (tree : Nat) : List (Nat × Sym) :=
  [(0,fp),(8,n),(16,w),(24,wn),(32,beta),(40,.reg .X23),(48,.reg .X22),(56,.ptr 0 tree)]
abbrev accFrontSlots (tree : Nat) : List (Nat × Sym) :=
  accSlots (.ptr 0 6936) (.lit 4) (.ptr 0 3152) (.lit 16) (.ptr 0 7128) tree
abbrev accCountSlots : List (Nat × Sym) :=
  accSlots (.lit 8) (.lit 0) (.label (NativeRustcVmArm.itemLabel .one)) (.lit 1)
    (.label (NativeRustcVmArm.itemLabel .zero)) 3584

abbrev a53 := after b53 sClear
abbrev a54 := after b54 sFpPush
abbrev a55 := after b55 sAccPush
abbrev a57 := after b57 sFpPull
abbrev a58 := after b58 sAccPull
abbrev a60 := after b60 sCount
abbrev a62 := after b62 sPoint
abbrev a64 := after b64 sTotals

-- All fields checked here concern the pinned instructions, not the contents of the inbound buffers.
theorem cert53 : a53.sp = .ptr 0 0 ∧ FitsWrites a53 0 366480 = true ∧
    MissFrame a53 sharedIv = true ∧
    RegValues a53 ([(.X0, .lit 1), (.X21, .reg .X0), (.X25, .lit 1), (.X26, .reg .X26),
      (.X29, .lit 369712)] ++ sideAtoms.tail) ∧
    WordValues a53 1 ((List.range 18).map fun j ↦ (20360 * j, .lit 0)) := by decide +kernel

theorem cert54 : a54.sp = .ptr 0 0 ∧ FitsWrites a54 7152 = true ∧
    MissFrame a54 sharedIv = true ∧
    RegValues a54 (fpRegs ++ [(.X21, .reg .X21), (.X27, .ptr 0 6936), (.X28, .ptr 0 3152),
      (.X29, .reg .X29)] ++ sideAtoms) ∧
    WordValues a54 0 (fpArgs ++ oneWords 5128 ++ triple 5152 (.reg .X0) (.lit 0) (.lit 0) ++
      oneWords 5176 ++ oneWords 5200) := by decide +kernel

theorem cert55 : a55.sp = .ptr 0 0 ∧ FitsWrites a55 64 = true ∧
    RegValues a55 (accRegs 0 6904 104 .pushBlocks 56 ++ sideAtoms ++
      [(.X21, .reg .X21), (.X25, .ptr 0 3536), (.X26, .reg .X26), (.X29, .ptr 0 6936)]) ∧
    WordValues a55 0 (accFrontSlots 3536) := by decide +kernel

theorem cert57 : a57.sp = .ptr 0 0 ∧ FitsWrites a57 7152 = true ∧
    MissFrame a57 sharedIv = true ∧
    RegValues a57 (fpRegs ++ [(.X25, .reg .X25), (.X29, .reg .X29)] ++ sideAtoms) ∧
    WordValues a57 0 (fpArgs ++ copyWords 6880 6912 ++ triple 5128 (.reg .X21) (.lit 0) (.lit 0) ++
      oneWords 5152 ++ copyWords 5176 7080 ++ copyWords 5200 7104) := by decide +kernel

theorem cert58 : a58.sp = .ptr 0 0 ∧ FitsWrites a58 64 = true ∧
    RegValues a58 (accRegs 1 6904 1644 .pullBlocks 56 ++ sideAtoms) ∧
    WordValues a58 0 (accFrontSlots 3560) := by decide +kernel

theorem cert60 : a60.sp = .ptr 0 0 ∧ FitsWrites a60 7152 = true ∧
    MissFrame a60 (sharedIv ++ [(6880,6904)]) = true ∧
    RegValues a60 (accRegs 2 5128 2072 .countBlocks 49 ++ sideAtoms) ∧
    WordValues a60 0 (accCountSlots ++ copyWords 7032 6912) := by decide +kernel

theorem cert62 : a62.sp = .ptr 0 0 ∧ FitsWrites a62 7152 366488 366480 = true ∧
    MissFrame a62 (sharedIv ++ [(6880,6904),(7032,7056)]) = true ∧
    RegValues a62 [(.X0,.ptr 1 366480),(.X1,.reg .X23),(.X2,.reg .X22)] ∧
    WordValues a62 0 (copyWords 7056 5136) ∧ WordValues a62 1 [(366480,.lit 0)] := by decide +kernel

theorem cert64 : a64.sp = .ptr 0 0 ∧ FitsWrites a64 0 368072 368000 = true ∧ RegValues a64 [(.X0,.lit 1)] ∧
    WordValues a64 1 (copyWords 368000 6880 ++ copyWords 368024 7032 ++ copyWords 368048 7056) := by
  decide +kernel

end

end NativeRustcVmArm.Bus.VerifyBusBalance
