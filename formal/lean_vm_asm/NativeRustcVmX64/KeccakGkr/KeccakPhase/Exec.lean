module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.KeccakPhase
public import NativeRustcVmX64.Code.Vm.VerifyKeccak.Names
public meta import NativeRustcVmX64.Code.Vm.KeccakPhase
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# The two blocks of `keccak_phase` on x86-64

The phase reads KECCAK's table evaluation and forwards its two slices to `verify_keccak`.
The 64 bytes below entry RSP include the callee's return address and three stack arguments.
-/

namespace NativeRustcVmX64.KeccakGkr.KeccakPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakPhase NativeRustcVmX64.Transcript

@[expose] public section

/-- The prologue's three saved registers. -/
def slots : Slots := [(56, .r15), (48, .r14), (40, .rbx)]
/-- Region 0 is the frame; region 1 is the six `TableEvalW`s. -/
def entryS : SState := init [72, 15264] [(.rsp, .ptr 0 64), (.rdx, .ptr 1 0)]
/-- On return from `verify_keccak`, RSP points at its first argument. -/
def retS : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Slice metadata read by the phase. -/
def pointLenS : Sym := .load 1 12720 8

def valuesLenS : Sym := .load 1 13208 8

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

theorem exit_b1 : exec b1 retS = some (after b1 retS, .ret (.load 0 64 8)) :=
  run_b1.trans (by rw [after_eq run_b1])

/-- The call's arguments and the prologue's stack writes. -/
theorem ok_b0 :
    let S := after b0 entryS
    ProOk 64 0 slots S = true ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 64) ∧
    S.reg .rdi = some (.reg .rdi) ∧ S.reg .rsi = some (.reg .rsi) ∧
    S.reg .rdx = some (slicePtrS pointLenS 30 12728) ∧
    S.reg .rcx = some (.ite (.not (.cmp .ult .W64 pointLenS (.lit 31))) (.lit 0) pointLenS) ∧
    S.reg .r8 = some (slicePtrS valuesLenS 128 13216) ∧ S.reg .r9 = some (sliceLenS valuesLenS 128) ∧
    (∀ i < 8, findWrite 0 (8 + i) S.mem = some (.reg .rcx, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.reg .r8, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.reg .r9, i)) := by
  decide +kernel

theorem ok_b1 : EpiOk 64 slots (after b1 retS) = true ∧
    (after b1 retS).reg .rax = some (.reg .rax) ∧ (after b1 retS).mem = [] := by
  decide +kernel

end

end NativeRustcVmX64.KeccakGkr.KeccakPhase
