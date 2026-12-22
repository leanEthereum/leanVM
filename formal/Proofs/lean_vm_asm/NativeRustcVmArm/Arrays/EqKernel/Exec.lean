module

public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel
public meta import Bridge.NativeRustcVmArm.Code.Vm.EqKernel
public meta import NativeRustcVmArm.Arrays.Common

/-! Symbolic blocks for `eq_kernel`. The stack result of `EW::mul`, the low output,
and the high output are separate regions in the pair's store block. -/

namespace NativeRustcVmArm.Arrays.EqKernel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqKernel

@[expose] public section

abbrev regsS : SState := init [] .sp
abbrev prologueS : SState := init [(128, true)] (.ptr 0 128)
abbrev entryS : SState := init [(128, true), (24, false)] (.ptr 0 128) [(.X2, .ptr 1 0)]
abbrev frameS : SState := init [(128, true)] (.ptr 0 0)
abbrev pairS : SState := init [(24, false), (24, false), (32, true)] (.ptr 2 0)
  [(.X24, .ptr 0 0), (.X29, .ptr 1 0)]

/-- The prologue's slots above the local multiplication result. -/
def slots : List (Nat × XReg) :=
  [(32, .X29), (40, .X30), (48, .X28), (56, .X27), (64, .X26), (72, .X25), (80, .X24),
    (88, .X23), (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

def keptRegs : List XReg := calleeRegs.filter fun r ↦ !inSlots slots r

def sizeSym : Sym := .bin .lslv .W64 (.lit 1) (.reg .X1)

abbrev S2 : SState := after b2 (after b0 entryS)

abbrev PrologueOk (S : SState) : Prop :=
  S.sp = .ptr 0 0 ∧
    (∀ p ∈ slots, p.1 + 8 ≤ 128 ∧ ∀ i < 8, findWrite 0 (p.1 + i) S.mem = some (.reg p.2, i)) ∧
    (∀ r ∈ calleeRegs, inSlots slots r = false → S.reg r = some (.reg r))

abbrev EntryOk (S : SState) : Prop :=
  PrologueOk S ∧
    (∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ 128) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    (∀ i < 8, findWrite 1 (0 + i) S.mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) S.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) S.mem = some (.lit 0, i))

end

set_option Elab.async false

sym_block run_b0 := exec b0 prologueS
sym_block run_b1 := exec b1 (after b0 prologueS)
sym_block run_b0e := exec b0 entryS
sym_block run_b2 := exec b2 (after b0 entryS)
sym_block run_b3 := exec b3 S2
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 pairS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 frameS

public theorem b1_ok : PrologueOk (after b1 (after b0 prologueS)) ∧
    (∀ w ∈ (after b1 (after b0 prologueS)).mem, w.r = 0 ∧ w.off + w.n ≤ 128) ∧
    (after b1 (after b0 prologueS)).reg .X23 = some (.lit 0) := by decide +kernel

public theorem S2_ok : EntryOk (after b2 (after b0 entryS)) ∧
    (after b2 (after b0 entryS)).reg .X19 = some sizeSym ∧
    (after b2 (after b0 entryS)).reg .X23 = some (.lit 1) := by
  decide +kernel

public theorem S3_ok : EntryOk (after b3 S2) ∧ (after b3 S2).reg .X19 = some sizeSym := by
  decide +kernel

public theorem b4_keeps : keepsAll regsS (after b4 regsS) keptRegs = true := by decide +kernel
public theorem b5_keeps : keepsAll regsS (after b5 regsS) keptRegs = true := by decide +kernel
public theorem b6_keeps : keepsAll regsS (after b6 regsS) keptRegs = true := by decide +kernel
public theorem b7_keeps : keepsAll regsS (after b7 regsS) keptRegs = true := by decide +kernel
public theorem b8_keeps : keepsAll regsS (after b8 regsS) keptRegs = true := by decide +kernel
public theorem b10_keeps : keepsAll regsS (after b10 regsS) keptRegs = true := by decide +kernel

public theorem b9_facts : (after b9 pairS).sp = pairS.sp ∧
    (∀ w ∈ (after b9 pairS).mem, (w.r = 0 ∧ w.off + w.n ≤ 24) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    (∀ i < 8, findWrite 0 (0 + i) (after b9 pairS).mem =
      some (.bin .eor .W64 (.load 2 8 8) (.load 0 0 8), i)) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b9 pairS).mem =
      some (.bin .eor .W64 (.load 2 16 8) (.load 0 8 8), i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b9 pairS).mem =
      some (.bin .eor .W64 (.load 2 24 8) (.load 0 16 8), i)) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b9 pairS).mem = some (.load 2 8 8, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) (after b9 pairS).mem = some (.load 2 16 8, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) (after b9 pairS).mem = some (.load 2 24 8, i)) := by
  decide +kernel

public theorem b11_restores : restores slots 128 (after b11 frameS) = true := by decide +kernel

end NativeRustcVmArm.Arrays.EqKernel
