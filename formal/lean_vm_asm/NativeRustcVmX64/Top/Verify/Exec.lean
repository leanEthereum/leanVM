module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.Verify
public import NativeRustcVmX64.Code.Vm.Seed.Names
public import NativeRustcVmX64.Code.Vm.VerifyExecution.Names
public meta import NativeRustcVmX64.Code.Vm.Verify
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `verify`'s blocks, run by the symbolic executor (x86-64)

Region 0 the frame: the 784 bytes below the entry's RSP and the return address (RBP, R15, R14,
R13, R12, RBX pushed at offsets `776` to `736`; RSP at offset `8` in the body, the IV at offset
`16`, the `TState` from offset `48`, a callee's return address at `0`). `entryS` at the entry
(`b0`: the prologue, the program's first four words, region 1, copied as the IV, `seed`'s
arguments); `bodyS` elsewhere (`b1`: `TState::new`'s fields past the lanes, `verify_execution`'s
arguments; `b2`: the verdict, the epilogue).
-/

namespace NativeRustcVmX64.Top.Verify

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Verify NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(776, .rbp), (768, .r15), (760, .r14), (752, .r13), (744, .r12), (736, .rbx)]

def entryS : SState := init [792, 32] [(.rsp, .ptr 0 784), (.rdi, .ptr 1 0)]
def bodyS : SState := init [792] [(.rsp, .ptr 0 8)]

/-- `rax` at the epilogue: AL `and` the remaining count's zero test. -/
def raxSym : Sym :=
  .bin .merge .W8 (.reg .rax) (.bin .and .W8 (.reg .rax) (.bin .merge .W8 (.reg .rcx)
    (.ite (.cmp .eq .W64 (.load 0 384 8) (.lit 0)) (.lit 1) (.lit 0))))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 bodyS

public theorem exit_b0 :
    exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Seed.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 :
    exec b1 bodyS = some (after b1 bodyS, .call NativeRustcVmX64.Vm.VerifyExecution.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 : exec b2 bodyS = some (after b2 bodyS, .ret (.load 0 784 8)) :=
  run_b2.trans (by rw [after_eq run_b2])

public theorem ok_b0 : ProOk 784 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 784) ∧
    (∀ q < 4, ∀ i < 8, findWrite 0 (16 + 8 * q + i) (after b0 entryS).mem =
      some (.load 1 (8 * q) 8, i)) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 48) ∧
    (after b0 entryS).reg .rsi = some (.ptr 0 16) ∧
    (after b0 entryS).reg .rdx = some (.reg .rdx) ∧
    (after b0 entryS).reg .rbx = some (.reg .r9) ∧
    (after b0 entryS).reg .rbp = some (.reg .r8) ∧
    (after b0 entryS).reg .r12 = some (.ptr 1 0) ∧
    (after b0 entryS).reg .r13 = some (.reg .rcx) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) ∧
    (after b0 entryS).reg .r15 = some (.reg .rsi) := by
  decide +kernel

public theorem ok_b1 : MidOk 784 0 slots (after b1 bodyS) = true ∧
    (∀ w ∈ (after b1 bodyS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 248 ≤ w.off ∧ w.off + w.n ≤ 736)) ∧
    (∀ i < 8, findWrite 0 (344 + i) (after b1 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (352 + i) (after b1 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (728 + i) (after b1 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (376 + i) (after b1 bodyS).mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 0 (384 + i) (after b1 bodyS).mem = some (.reg .rbp, i)) ∧
    (after b1 bodyS).reg .rdi = some (.ptr 0 48) ∧
    (after b1 bodyS).reg .rsi = some (.reg .r12) ∧
    (after b1 bodyS).reg .rdx = some (.reg .r15) ∧
    (after b1 bodyS).reg .rcx = some (.reg .r14) ∧
    (after b1 bodyS).reg .r8 = some (.reg .rbx) := by
  decide +kernel

public theorem ok_b2 : EpiOk 784 slots (after b2 bodyS) = true ∧ (after b2 bodyS).mem = [] ∧
    (after b2 bodyS).reg .rax = some raxSym := by
  decide +kernel

end NativeRustcVmX64.Top.Verify
