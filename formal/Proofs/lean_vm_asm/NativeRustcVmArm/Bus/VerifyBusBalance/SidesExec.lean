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

def sFrame : SState := init [(7168, true)] (.ptr 0 0)
def sClear : SState := init [(7168, true), (153560, false)] (.ptr 0 0)
  [(.X19, .ptr 1 0), (.X24, .lit 47472), (.X25, .ptr 0 6856), (.X28, .lit 39560)]
def sBody : SState := init [(7168, true), (153560, false)] (.ptr 0 0)
def sAccPush : SState := init [(7168, true), (153560, false)] (.ptr 0 0)
  [(.X24, .lit 145648), (.X25, .ptr 0 3000), (.X29, .ptr 0 6784)]
def sAccPull : SState := init [(7168, true), (153560, false)] (.ptr 0 0)
  [(.X24, .ptr 0 6784), (.X27, .ptr 0 3384)]
def sFpPull : SState := init [(7168, true), (153560, false)] (.ptr 0 0) [(.X28, .ptr 0 6904)]
def sCount := sBody
def sPoint : SState := init [(7168, true), (153560, false)] (.ptr 0 0) [(.X23, .ptr 1 142416)]
def sTotals : SState := init [(7168, true), (153560, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b44 := exec b44 sClear
sym_block run_b45 := exec b45 sAccPush
sym_block run_b46 := exec b46 sFrame
sym_block run_b47 := exec b47 sFpPull
sym_block run_b48 := exec b48 sAccPull
sym_block run_b49 := exec b49 sFrame
sym_block run_b50 := exec b50 sCount
sym_block run_b51 := exec b51 sFrame
sym_block run_b52 := exec b52 sPoint
sym_block run_b53 := exec b53 sFrame
sym_block run_b54 := exec b54 sTotals

public section

abbrev fpRegs : List (XReg × Sym) :=
  [(.X0, .ptr 0 6784), (.X1, .ptr 0 3000), (.X2, .ptr 0 4976), (.X3, .ptr 0 6680),
   (.X4, .ptr 0 6704), (.X5, .ptr 0 6656), (.X6, .ptr 0 6856), (.X7, .ptr 0 6880)]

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

abbrev sideRegs : List XReg := [.X19, .X20, .X21, .X22, .X23]
abbrev sideAtoms : List (XReg × Sym) := sideRegs.map fun r ↦ (r, .reg r)
abbrev fpOutRegs : List (XReg × Sym) :=
  [(.X24, .lit 145648), (.X25, .ptr 0 3000), (.X26, .reg .X0),
   (.X28, .ptr 0 6904), (.X29, .ptr 0 6784)]

@[expose] def FitsWrites (S : SState) (localMax : Nat) (busHi : Nat := 0) (busLo : Nat := 0) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 && decide (w.off + w.n ≤ localMax)) ||
    (w.r == 1 && decide (busLo ≤ w.off) && decide (w.off + w.n ≤ busHi))

abbrev sharedIv : List (Nat × Nat) := [(96, 3000), (3000, 5048), (6656, 6728), (7000, 7072)]

@[expose] def MissFrame (S : SState) (ivs : List (Nat × Nat)) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 &&
      ivs.all (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) ||
    (w.r != 0 && decide (w.off + w.n ≤ [7168,153560][w.r]?.getD 0))

abbrev accRegs (side o ol : Nat) (it : NativeRustcVm.Data.Item) (nb : Nat) : List (XReg × Sym) :=
  [(.X0, .ptr 0 o), (.X1, .reg .X19), (.X2, .bin .add .W64 (.reg .X19) (.lit 145648)),
   (.X3, .lit side), (.X4, .label (NativeRustcVmArm.itemLabel it)), (.X5, .lit nb),
   (.X6, .reg .X20), (.X7, .ptr 0 ol)]
abbrev accSlots (fp n w wn beta : Sym) (tree : Nat) : List (Nat × Sym) :=
  [(0,fp),(8,n),(16,w),(24,wn),(32,beta),(40,.reg .X22),(48,.reg .X21),(56,.ptr 0 tree)]
abbrev accFrontSlots (tree : Nat) : List (Nat × Sym) :=
  accSlots (.ptr 0 6784) (.lit 3) (.ptr 0 3000) (.lit 16) (.ptr 0 7048) tree
abbrev accCountSlots : List (Nat × Sym) :=
  accSlots (.lit 8) (.lit 0) (.label (NativeRustcVmArm.itemLabel .one)) (.lit 1)
    (.label (NativeRustcVmArm.itemLabel .zero)) 3432

abbrev a44 := after b44 sClear
abbrev a45 := after b45 sAccPush
abbrev a47 := after b47 sFpPull
abbrev a48 := after b48 sAccPull
abbrev a50 := after b50 sCount
abbrev a52 := after b52 sPoint
abbrev a54 := after b54 sTotals

-- All fields checked here concern the pinned instructions, not the contents of the inbound buffers.
theorem cert44 : a44.sp = .ptr 0 0 ∧ FitsWrites a44 7072 142416 = true ∧
    MissFrame a44 sharedIv = true ∧
    RegValues a44 (fpRegs ++ fpOutRegs ++ sideAtoms.tail) ∧
    WordValues a44 0 ([(0, .ptr 0 6904)] ++ oneWords 6856 ++ oneWords 6880 ++ oneWords 6904) ∧
    WordValues a44 1 ((List.range 18).map fun j ↦ (7912 * j, .lit 0)) := by decide +kernel

theorem cert45 : a45.sp = .ptr 0 0 ∧ FitsWrites a45 64 = true ∧
    RegValues a45 (accRegs 0 6752 96 .pushBlocks 56 ++ sideAtoms ++ [(.X24, .ptr 0 6784), (.X27, .ptr 0 3384)]) ∧
    WordValues a45 0 (accFrontSlots 3384) := by decide +kernel

theorem cert47 : a47.sp = .ptr 0 0 ∧ FitsWrites a47 7072 = true ∧
    MissFrame a47 sharedIv = true ∧ RegValues a47 (fpRegs ++ sideAtoms) ∧
    WordValues a47 0 ([(0, .ptr 0 6904)] ++ copyWords 6728 6760 ++
      triple 6856 (.reg .X26) (.lit 0) (.lit 0) ++ copyWords 6880 7000 ++ copyWords 6904 7024) := by
  decide +kernel

theorem cert48 : a48.sp = .ptr 0 0 ∧ FitsWrites a48 64 = true ∧
    RegValues a48 (accRegs 1 6752 1064 .pullBlocks 56 ++ sideAtoms) ∧
    WordValues a48 0 (accFrontSlots 3408) := by decide +kernel

theorem cert50 : a50.sp = .ptr 0 0 ∧ FitsWrites a50 7072 = true ∧
    MissFrame a50 (sharedIv ++ [(6728,6752)]) = true ∧
    RegValues a50 (accRegs 2 6856 2032 .countBlocks 49 ++ sideAtoms) ∧
    WordValues a50 0 (accCountSlots ++ copyWords 6928 6760) := by decide +kernel

theorem cert52 : a52.sp = .ptr 0 0 ∧ FitsWrites a52 7072 142424 142416 = true ∧
    MissFrame a52 (sharedIv ++ [(6728,6752),(6928,6952)]) = true ∧
    RegValues a52 [(.X0,.ptr 1 142416),(.X1,.reg .X22),(.X2,.reg .X21)] ∧
    WordValues a52 0 (copyWords 6952 6864) ∧ WordValues a52 1 [(142416,.lit 0)] := by decide +kernel

theorem cert54 : a54.sp = .ptr 0 0 ∧ FitsWrites a54 0 144008 143936 = true ∧ RegValues a54 [(.X0,.lit 1)] ∧
    WordValues a54 1 (copyWords 143936 6728 ++ copyWords 143960 6928 ++ copyWords 143984 6952) := by
  decide +kernel

end

end NativeRustcVmArm.Bus.VerifyBusBalance
