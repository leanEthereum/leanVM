module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Transcript.ReadCommitment

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateReadCommitment

@[expose] public section

/-- `read_digest` returns its option at byte 40; the four digest words are staged at byte 8. -/
def slots : Slots := [(104, .r15), (96, .r14), (88, .r12), (80, .rbx)]

def entryS : SState := init [120] [(.rsp, .ptr 0 112)]
def doneS : SState := init [120] [(.rsp, .ptr 0 8)]
def countS : SState := init [120, 728] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

def offSym : Sym := .bin .mul .W64 (.reg .rax) (.lit 56)
def rootAddr : Sym := .bin .add .W64 (.ptr 2 (-720)) offSym

def pushS : SState :=
  init [120, 56, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 2 (-720))] (aliases := [(rootAddr, (1, -384))])

def PushOk (S : SState) : Prop :=
  EpiOk 112 slots S = true ∧ S.reg .rax = some (.bin .merge .W8 offSym (.lit 1)) ∧
    (∀ i < 4, ∀ t < 8, findWrite 1 (8 * i + t) S.mem = some (.load 0 (8 + 8 * i) 8, t)) ∧
    (∀ t < 8, findWrite 1 (32 + t) S.mem = some (.reg .r12, t)) ∧
    (∀ t < 8, findWrite 1 (40 + t) S.mem = some (.reg .r15, t)) ∧
    (∀ t < 8, findWrite 1 (48 + t) S.mem = some (.reg .rbx, t)) ∧
    (∀ t < 8, findWrite 2 t S.mem = some (.bin .add .W64 (.load 2 0 8) (.lit 1), t)) ∧
    (∀ w ∈ S.mem, (w.r = 1 ∧ w.off + w.n ≤ 56) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8))

instance (S : SState) : Decidable (PushOk S) := by unfold PushOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 doneS
sym_block run_b2 := exec b2 countS
sym_block run_b3 := exec b3 pushS
sym_block run_b4 := exec b4 doneS
sym_block run_b5n := exec b5 (after b4 doneS)
sym_block run_b5s := exec b5 (after b3 pushS)

public theorem ok_b0 : ProOk 112 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 40) ∧ (after b0 entryS).reg .rsi = some (.reg .rdi) ∧
    (after b0 entryS).reg .rbx = some (.reg .rcx) ∧ (after b0 entryS).reg .r14 = some (.reg .rdi) ∧
    (after b0 entryS).reg .r15 = some (.reg .rdx) ∧ (after b0 entryS).reg .r12 = some (.reg .rsi) := by
  decide +kernel

public theorem ok_b1 : MidOk 112 8 slots (after b1 doneS) = true ∧ (after b1 doneS).mem = [] ∧
    (∀ r ∈ allRegs, calleeSaved r = true → (after b1 doneS).reg r = some (.reg r)) := by decide +kernel

public theorem ok_b2 : MidOk 112 8 slots (after b2 countS) = true ∧
    (∀ w ∈ (after b2 countS).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (after b2 countS).reg .rax = some (.load 1 720 8) ∧ (after b2 countS).reg .r14 = some (.ptr 1 0) ∧
    (∀ r ∈ allRegs, calleeSaved r = true → r ≠ .r14 → (after b2 countS).reg r = some (.reg r)) ∧
    (∀ i < 4, ∀ j < 8, findWrite 0 (8 + 8 * i + j) (after b2 countS).mem =
      some (.load 0 (48 + 8 * i) 8, j)) := by decide +kernel

public theorem fail : EpiOk 112 slots (after b5 (after b4 doneS)) = true ∧
    (after b5 (after b4 doneS)).mem = [] ∧ (after b5 (after b4 doneS)).reg .rax = some (.lit 0) := by
  decide +kernel

public theorem push : PushOk (after b5 (after b3 pushS)) := by decide +kernel

end NativeRustcVmX64.Transcript.ReadCommitment
