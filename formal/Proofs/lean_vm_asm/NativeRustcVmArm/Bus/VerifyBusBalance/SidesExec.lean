module

public import Elf.Arm.Sym
public import NativeRustcVmArm.Transcript.Glue
public import NativeRustcVmArm.Rodata
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance
import NativeRustcVm.Bus.Rep
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyBusBalance

/-! Symbolic blocks for the three accumulation calls and the final bus outputs. -/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeRustcVmArm.Transcript (after)
open NativeRustcVm.Bus (busBytecodePointOff busBytes busPointOff busScratchOff busTotalsOff maxBlocks)
open NativeRustcVm.Layout (formBufBytes)

@[expose] public section

def sFrame : SState := init [(7088, true)] (.ptr 0 0)
/-- The frame's words that hold the addresses of the forms from the fourth on (`Spilled`). -/
abbrev spills : List (Sym × Nat × Int) :=
  (List.range 15).map fun j ↦ (.load 0 (80 + 8 * j) 8, 1, (lit% formBufBytes * (j + 3) : Nat))
def sClear : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0)
  [(.X19, .ptr 1 0), (.X29, .ptr 1 lit% (2 * formBufBytes))] [] [] spills
def sBody : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0)
def sFpPush : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0)
  [(.X25, .lit 1), (.X26, .ptr 0 4968)]
def sAccPush : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0)
  [(.X27, .ptr 0 6776), (.X28, .ptr 0 2992), (.X29, .lit lit% busScratchOff)]
def sFpPull : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0) [(.X26, .ptr 0 4968)]
def sAccPull : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0)
  [(.X25, .ptr 0 3376), (.X29, .ptr 0 6776)]
def sCount := sBody
def sPoint : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0) [(.X24, .ptr 1 lit% busPointOff)]
def sTotals : SState := init [(7088, true), (lit% busBytes, false)] (.ptr 0 0) [(.X19, .ptr 1 0)]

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
  [(.X0, .ptr 0 6776), (.X1, .ptr 0 2992), (.X2, .ptr 0 6576), (.X3, .ptr 0 6648),
   (.X4, .ptr 0 6480), (.X5, .ptr 0 6672), (.X6, .ptr 0 6696), (.X7, .ptr 0 6552)]

/-- The fingerprint call's four stack arguments. -/
abbrev fpArgs : List (Nat × Sym) :=
  [(0, .ptr 0 4968), (8, .ptr 0 4992), (16, .ptr 0 5016), (24, .ptr 0 5040)]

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

abbrev sharedIv : List (Nat × Nat) := [(232, 2992), (2992, 4968), (6480, 6720), (6920, 6992)]

@[expose] def MissFrame (S : SState) (ivs : List (Nat × Nat)) : Bool :=
  S.mem.all fun w ↦ (w.r == 0 &&
      ivs.all (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) ||
    (w.r != 0 && decide (w.off + w.n ≤ [7088,lit% busBytes][w.r]?.getD 0))

abbrev accRegs (side o ol : Nat) (it : NativeRustcVm.Data.Item) (nb : Nat) : List (XReg × Sym) :=
  [(.X0, .ptr 0 o), (.X1, .reg .X19), (.X2, .bin .add .W64 (.reg .X19) (.lit lit% busScratchOff)),
   (.X3, .lit side), (.X4, .label (NativeRustcVmArm.itemLabel it)), (.X5, .lit nb),
   (.X6, .reg .X20), (.X7, .ptr 0 ol)]
abbrev accSlots (fp n w wn beta : Sym) (tree : Nat) : List (Nat × Sym) :=
  [(0,fp),(8,n),(16,w),(24,wn),(32,beta),(40,.reg .X23),(48,.reg .X22),(56,.ptr 0 tree)]
abbrev accFrontSlots (tree : Nat) : List (Nat × Sym) :=
  accSlots (.ptr 0 6776) (.lit 4) (.ptr 0 2992) (.lit 16) (.ptr 0 6968) tree
abbrev accCountSlots : List (Nat × Sym) :=
  accSlots (.lit 8) (.lit 0) (.label (NativeRustcVmArm.itemLabel .one)) (.lit 1)
    (.label (NativeRustcVmArm.itemLabel .zero)) 3424

abbrev a53 := after b53 sClear
abbrev a54 := after b54 sFpPush
abbrev a55 := after b55 sAccPush
abbrev a57 := after b57 sFpPull
abbrev a58 := after b58 sAccPull
abbrev a60 := after b60 sCount
abbrev a62 := after b62 sPoint
abbrev a64 := after b64 sTotals

-- All fields checked here concern the pinned instructions, not the contents of the inbound buffers.
theorem cert53 : a53.sp = .ptr 0 0 ∧ FitsWrites a53 0 lit% busPointOff = true ∧
    MissFrame a53 sharedIv = true ∧
    RegValues a53 ([(.X0, .lit 1), (.X21, .reg .X0), (.X25, .lit 1), (.X26, .reg .X26),
      (.X29, .lit lit% busScratchOff)] ++ sideAtoms.tail) ∧
    WordValues a53 1 ((List.range 18).map fun j ↦ (lit% formBufBytes * j, .lit 0)) := by decide +kernel

theorem cert54 : a54.sp = .ptr 0 0 ∧ FitsWrites a54 6992 = true ∧
    MissFrame a54 sharedIv = true ∧
    RegValues a54 (fpRegs ++ [(.X21, .reg .X21), (.X27, .ptr 0 6776), (.X28, .ptr 0 2992),
      (.X29, .reg .X29)] ++ sideAtoms) ∧
    WordValues a54 0 (fpArgs ++ oneWords 4968 ++ triple 4992 (.reg .X0) (.lit 0) (.lit 0) ++
      oneWords 5016 ++ oneWords 5040) := by decide +kernel

theorem cert55 : a55.sp = .ptr 0 0 ∧ FitsWrites a55 64 = true ∧
    RegValues a55 (accRegs 0 6744 232 .pushBlocks lit% maxBlocks ++ sideAtoms ++
      [(.X21, .reg .X21), (.X25, .ptr 0 3376), (.X26, .reg .X26), (.X29, .ptr 0 6776)]) ∧
    WordValues a55 0 (accFrontSlots 3376) := by decide +kernel

theorem cert57 : a57.sp = .ptr 0 0 ∧ FitsWrites a57 6992 = true ∧
    MissFrame a57 sharedIv = true ∧
    RegValues a57 (fpRegs ++ [(.X25, .reg .X25), (.X29, .reg .X29)] ++ sideAtoms) ∧
    WordValues a57 0 (fpArgs ++ copyWords 6720 6752 ++ triple 4968 (.reg .X21) (.lit 0) (.lit 0) ++
      oneWords 4992 ++ copyWords 5016 6920 ++ copyWords 5040 6944) := by decide +kernel

theorem cert58 : a58.sp = .ptr 0 0 ∧ FitsWrites a58 64 = true ∧
    RegValues a58 (accRegs 1 6744 1120 .pullBlocks lit% maxBlocks ++ sideAtoms) ∧
    WordValues a58 0 (accFrontSlots 3400) := by decide +kernel

theorem cert60 : a60.sp = .ptr 0 0 ∧ FitsWrites a60 6992 = true ∧
    MissFrame a60 (sharedIv ++ [(6720,6744)]) = true ∧
    RegValues a60 (accRegs 2 4968 2008 .countBlocks 43 ++ sideAtoms) ∧
    WordValues a60 0 (accCountSlots ++ copyWords 6872 6752) := by decide +kernel

theorem cert62 : a62.sp = .ptr 0 0 ∧ FitsWrites a62 6992 lit% (busPointOff + 8) lit% busPointOff = true ∧
    MissFrame a62 (sharedIv ++ [(6720,6744),(6872,6896)]) = true ∧
    RegValues a62 [(.X0,.ptr 1 lit% busPointOff),(.X1,.reg .X23),(.X2,.reg .X22)] ∧
    WordValues a62 0 (copyWords 6896 4976) ∧ WordValues a62 1 [(lit% busPointOff,.lit 0)] := by decide +kernel

theorem cert64 : a64.sp = .ptr 0 0 ∧ FitsWrites a64 0 lit% busBytecodePointOff lit% busTotalsOff = true ∧
    RegValues a64 [(.X0,.lit 1)] ∧
    WordValues a64 1 (copyWords lit% busTotalsOff 6720 ++ copyWords lit% (busTotalsOff + 24) 6872 ++
      copyWords lit% (busTotalsOff + 48) 6896) := by
  decide +kernel

end

end NativeRustcVmArm.Bus.VerifyBusBalance
