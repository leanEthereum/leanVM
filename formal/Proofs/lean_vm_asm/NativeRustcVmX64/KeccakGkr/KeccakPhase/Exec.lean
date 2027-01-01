module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakPhase
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyKeccak.Names
import NativeRustcVm.Tables.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.KeccakPhase
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# The two blocks of `keccak_phase` on x86-64

The phase reads KECCAK's table evaluation and forwards its two slices to `verify_keccak`.
The 48 bytes below entry RSP include the callee's return address and two stack arguments.
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakPhase NativeRustcVmX64.Transcript
open NativeRustcVm.Tables (tableEvalBytes tableEvalsBytes valuesOff widthCap)

@[expose] public section

/-- The two saved registers. -/
def slots : Slots := [(40, .r14), (32, .rbx)]
/-- Region 0 is the frame; region 1 is the six `TableEvalW`s. -/
def entryS : SState := init [56, lit% tableEvalsBytes] [(.rsp, .ptr 0 48), (.rdx, .ptr 1 0)]
/-- On return from `verify_keccak`, RSP points at its first argument. -/
def retS : SState := init [56] [(.rsp, .ptr 0 8)]
/-- Slice metadata read by the phase. -/
def pointLenS : Sym := .load 1 lit% (5 * tableEvalBytes) 8

def valuesLenS : Sym := .load 1 lit% (5 * tableEvalBytes + valuesOff) 8

/-- A `Buf<EW, N>` with an out-of-range length is exposed as the empty slice. -/
def sliceLenS (len : Sym) (cap : Nat) : Sym :=
  .ite (.cmp .ult .W64 len (.lit (cap + 1))) len (.lit 0)

/-- A slice whose length is out of range uses the empty slice's pointer. -/
def slicePtrS (len : Sym) (cap off : Nat) : Sym :=
  .ite (.not (.cmp .ult .W64 len (.lit (cap + 1)))) (.lit 8) (.ptr 1 off)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 retS

public section

theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.VerifyKeccak.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])

theorem exit_b1 : exec b1 retS = some (after b1 retS, .ret (.load 0 48 8)) :=
  run_b1.trans (by rw [after_eq run_b1])

/-- The call's arguments and the prologue's stack writes. -/
theorem ok_b0 :
    let S := after b0 entryS
    ProOk 48 0 slots S = true ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    S.reg .rdi = some (.reg .rdi) ∧ S.reg .rsi = some (.reg .rsi) ∧
    S.reg .rdx = some (slicePtrS pointLenS 30 26608) ∧
    S.reg .rcx = some (.ite (.not (.cmp .ult .W64 pointLenS (.lit 31))) (.lit 0) pointLenS) ∧
    S.reg .r8 = some (slicePtrS valuesLenS lit% widthCap 27336) ∧ S.reg .r9 =
      some (sliceLenS valuesLenS lit% widthCap) ∧
    (∀ i < 8, findWrite 0 (8 + i) S.mem = some (.reg .rcx, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.reg .r8, i)) := by
  decide +kernel

theorem ok_b1 : EpiOk 48 slots (after b1 retS) = true ∧
    (after b1 retS).reg .rax = some (.reg .rax) ∧ (after b1 retS).mem = [] := by
  decide +kernel

end

end NativeRustcVmX64.KeccakGkr.KeccakPhase
