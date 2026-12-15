module

public import NativeRustcVmX64.Layout.Common
public import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddScaled
public meta import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddScaled
public meta import NativeRustcVmX64.Layout.Common

/-!
# `FormBuf::add_scaled`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the 80-byte frame: locals below offset 40, saved registers at offsets 40–72,
and the call return-address slot at 0.
- `entryS` at the entry: `b0`, then `b1` the prologue or `b7` (no terms, `1`);
- `termS` at the loop head `.L4` (`b2`): the frame and term `i` (region 1, R15), the call of
  `EW::mul`;
- `Field.midS 80` at the call of `add_term` (`b3`) and the epilogue (`b6`);
- `regsS` at `b4`, `b5`.
-/

namespace NativeRustcVmX64.Layout.FormBufAddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FormBufAddScaled NativeRustcVmX64.Field
open NativeRustcVmX64.Arrays (after freeRegs keepsAll keepsRegs restores)

@[expose] public section

/-- At the entry. -/
abbrev entryS : SState := frameS 80
/-- At `.L4`: the frame, term `i` (region 1, R15). -/
def termS : SState := init [88, 32] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)]
/-- Registers only. -/
def regsS : SState := init []

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) := [(72, .r15), (64, .r14), (56, .r13), (48, .r12), (40, .rbx)]

/-- `b1`'s R14: `32` times the count, less `32`. -/
def r14S : Sym :=
  .bin .add .W64 (.lit 18446744073709551584) (.bin .shl .W64 (.reg .rdx) (.lit 5))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b7 := exec b7 (after b0 entryS)
sym_block run_b2 := exec b2 termS
sym_block run_b3 := exec b3 (midS 80)
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 (midS 80)

public theorem b1_entry : (∀ p ∈ slots, p.1 + 8 ≤ 80 ∧
      ∀ i < 8, findWrite 0 (p.1 + i) (after b1 (after b0 entryS)).mem = some (.reg p.2, i)) ∧
    (∀ r ∈ freeRegs slots, (after b1 (after b0 entryS)).reg r = some (.reg r)) ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0 ∧ w.off + w.n ≤ 80) ∧
    (after b1 (after b0 entryS)).reg .rsp = some (.ptr 0 8) ∧
    (after b1 (after b0 entryS)).reg .rbx = some (.reg .rcx) ∧
    (after b1 (after b0 entryS)).reg .r14 = some (r14S) ∧
    (after b1 (after b0 entryS)).reg .r15 = some (.reg .rsi) ∧
    (after b1 (after b0 entryS)).reg .r12 = some (.reg .rdi) ∧
    (after b1 (after b0 entryS)).reg .r13 = some (.ptr 0 16) := by
  decide +kernel

public theorem b7_ret : (after b7 (after b0 entryS)).reg .rsp = some (.ptr 0 ((80 + 8 : Nat) : Int)) ∧
    keeps (frameS 80) (after b7 (after b0 entryS)) = true ∧ (after b7 (after b0 entryS)).mem = [] ∧
    (after b7 (after b0 entryS)).reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)) := by
  decide +kernel

public theorem b2_call : keepsRegs termS (after b2 termS) (freeRegs slots) = true ∧
    keepsRegs termS (after b2 termS) [.rbx, .r12, .r13, .r14, .r15] = true ∧
    (after b2 termS).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b2 termS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b2 termS).reg .rdi = some (.reg .r13) ∧ (after b2 termS).reg .rsi = some (.reg .rbx) ∧
    (after b2 termS).reg .rdx = some (.ptr 1 8) := by
  decide +kernel

public theorem b3_call : keepsRegs (midS 80) (after b3 (midS 80)) (freeRegs slots) = true ∧
    keepsRegs (midS 80) (after b3 (midS 80)) [.rbx, .r12, .r13, .r14, .r15] = true ∧
    (after b3 (midS 80)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b3 (midS 80)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b3 (midS 80)).reg .rdi = some (.reg .r12) ∧
    (after b3 (midS 80)).reg .rsi = some (.reg .r15) ∧
    (after b3 (midS 80)).reg .rdx = some (.reg .r13) := by
  decide +kernel

public theorem b4_facts : keepsAll regsS (after b4 regsS) (freeRegs slots) = true ∧
    keepsRegs regsS (after b4 regsS) [.rax, .rbx, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

public theorem b5_facts : keepsAll regsS (after b5 regsS) (freeRegs slots) = true ∧
    keepsRegs regsS (after b5 regsS) [.rax, .rbx, .r12, .r13] = true ∧
    (after b5 regsS).reg .r15 = some (.bin .add .W64 (.lit 32) (.reg .r15)) ∧
    (after b5 regsS).reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 18446744073709551584)) := by
  decide +kernel

public theorem b6_restores : restores slots 80 (after b6 (midS 80)) = true ∧
    (after b6 (midS 80)).mem = [] ∧ (after b6 (midS 80)).reg .rax = some (.reg .rax) := by
  decide +kernel

public theorem slots_ok : ∀ p ∈ slots, 40 ≤ p.1 ∧ p.1 + 8 ≤ 80 := by decide

end NativeRustcVmX64.Layout.FormBufAddScaled
