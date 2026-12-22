module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.Verify
public import Bridge.NativeRustcVmX64.Code.Vm.Seed.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyExecution.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.Verify
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `verify`'s blocks, run by the symbolic executor (x86-64)

The 1056-byte frame has a callee's return address at byte 0, the saved Work address at byte 16,
the IV at byte 24, the `TState` from byte 56 and the seed buffer from byte 784. After `seed` puts
the 200 lane bytes in that buffer, the verifier initializes another 24 bytes and copies all 224
bytes into the `TState`. RSP is at offset 8 between calls.
-/

namespace NativeRustcVmX64.Top.Verify

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Verify NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(1048, .rbp), (1040, .r15), (1032, .r14), (1024, .r13), (1016, .r12), (1008, .rbx)]

def entryS : SState := init [1064, 32] [(.rsp, .ptr 0 1056), (.rdi, .ptr 1 0)]
def bodyS : SState := init [1064] [(.rsp, .ptr 0 8)]
def copyS : SState :=
  (init [1064, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

/-- `rax` at the epilogue: AL `and` the remaining count's zero test. -/
def raxSym : Sym :=
  .bin .merge .W8 (.reg .rax) (.bin .and .W8 (.reg .rax) (.bin .merge .W8 (.reg .rcx)
    (.ite (.cmp .eq .W64 (.load 0 432 8) (.lit 0)) (.lit 1) (.lit 0))))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 copyS
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 bodyS

public theorem exit_b0 :
    exec b0 entryS = some (after b0 entryS, .call NativeRustcVmX64.Vm.Seed.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 :
    exec b1 copyS = some (after b1 copyS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 :
    exec b2 bodyS = some (after b2 bodyS, .call NativeRustcVmX64.Vm.VerifyExecution.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem exit_b3 : exec b3 bodyS = some (after b3 bodyS, .ret (.load 0 1056 8)) :=
  run_b3.trans (by rw [after_eq run_b3])

public theorem ok_b0 : ProOk 1056 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 1056) ∧
    (∀ q < 4, ∀ i < 8, findWrite 0 (24 + 8 * q + i) (after b0 entryS).mem =
      some (.load 1 (8 * q) 8, i)) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 784) ∧
    (after b0 entryS).reg .rsi = some (.ptr 0 24) ∧
    (after b0 entryS).reg .rdx = some (.reg .rdx) ∧
    (after b0 entryS).reg .rbx = some (.ptr 0 784) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b0 entryS).mem = some (.reg .r9, i)) ∧
    (after b0 entryS).reg .rbp = some (.reg .r8) ∧
    (after b0 entryS).reg .r12 = some (.ptr 1 0) ∧
    (after b0 entryS).reg .r13 = some (.reg .rcx) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) ∧
    (after b0 entryS).reg .r15 = some (.reg .rsi) := by
  decide +kernel

public theorem ok_b1 : MidOk 1056 0 slots (after b1 copyS) = true ∧
    (∀ w ∈ (after b1 copyS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 984 ≤ w.off ∧ w.off + w.n ≤ 1008)) ∧
    (after b1 copyS).reg .rdi = some (.ptr 0 56) ∧
    (after b1 copyS).reg .rsi = some (.reg .rbx) ∧
    (after b1 copyS).reg .rdx = some (.lit 224) ∧
    (∀ r ∈ [.rbp, .r12, .r13, .r14, .r15], (after b1 copyS).reg r = some (.reg r)) := by
  decide +kernel

public theorem ok_b2 : MidOk 1056 0 slots (after b2 bodyS) = true ∧
    (∀ w ∈ (after b2 bodyS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 280 ≤ w.off ∧ w.off + w.n ≤ 784)) ∧
    (∀ i < 8, findWrite 0 (384 + i) (after b2 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (392 + i) (after b2 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (776 + i) (after b2 bodyS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 0 (424 + i) (after b2 bodyS).mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 0 (432 + i) (after b2 bodyS).mem = some (.reg .rbp, i)) ∧
    (after b2 bodyS).reg .rdi = some (.ptr 0 56) ∧
    (after b2 bodyS).reg .rsi = some (.reg .r12) ∧
    (after b2 bodyS).reg .rdx = some (.reg .r15) ∧
    (after b2 bodyS).reg .rcx = some (.reg .r14) ∧
    (after b2 bodyS).reg .r8 = some (.load 0 16 8) := by
  decide +kernel

public theorem ok_b3 : EpiOk 1056 slots (after b3 bodyS) = true ∧ (after b3 bodyS).mem = [] ∧
    (after b3 bodyS).reg .rax = some raxSym := by
  decide +kernel

end NativeRustcVmX64.Top.Verify
