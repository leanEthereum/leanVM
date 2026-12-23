module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyExecution
public import Bridge.NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes.Names
public import Bridge.NativeRustcVmX64.Code.Vm.CommitStack.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ReadOod.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TablePhase.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TableColumnClaims.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PublicInputPhase.Names
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakPhase.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyStackedOpening.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ProgramEvaluate.Names
public import NativeRustcVm.Top.Work
public meta import NativeRustcVm.Bus.Rep
public import NativeRustcVm.Bus.Rep
public import NativeRustcVm.KeccakGkr.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyExecution
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVm.KeccakGkr.Rep
public meta import NativeRustcVm.Top.Work

/-!
# `verify_execution`'s blocks, run by the symbolic executor (x86-64)

Region 0 starts 128 bytes below entry RSP and includes the return address. The six saved
registers start at offsets 80 through 120. Between calls RSP is at 40, the program word count
is at 40 and `evaluate`'s `Option<EW>` is at 48. A call pushes its return address at 32,
except for `verify_stacked_opening` (0) and `evaluate` (16), which reserve outgoing arguments.
`entryS` includes the program header; `workS` includes the working area at RBX.
-/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeRustcVm.Top
open NativeRustcVm.Bus (busBytecodePointOff busBytecodeValueOff)

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(120, .rbp), (112, .r15), (104, .r14), (96, .r13), (88, .r12), (80, .rbx)]

def entryS : SState := init [136, 40] [(.rsp, .ptr 0 128), (.rsi, .ptr 1 0)]
def bodyAt (o : Nat) : SState := init [136] [(.rsp, .ptr 0 (o : Int))]
abbrev bodyS : SState := bodyAt 40
def workS : SState := init [136, 801568] [(.rsp, .ptr 0 40), (.rbx, .ptr 1 0)]

/-- A block ending in a call: RSP at offset `o`, writes in the frame below offset `hi`,
RBX the working area, R12 the `TState`, R15 the program. -/
def CallOk (o hi : Nat) (S : SState) : Bool :=
  MidOk 128 o slots S && S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ hi)) &&
    S.reg .rbx == some (.ptr 1 0) && S.reg .r12 == some (.reg .r12) &&
    S.reg .r15 == some (.reg .r15)

/-- A test: no write, the callee-saved registers kept. -/
def TestOk (S : SState) : Bool :=
  MidOk 128 40 slots S && S.mem.isEmpty &&
    [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].all (fun r ↦ S.reg r == some (.reg r))


/-- A comparison in the working-area environment keeps RBX as the area's base. -/
def WorkTestOk (S : SState) : Bool :=
  MidOk 128 40 slots S && S.mem.isEmpty && S.reg .rbx == some (.ptr 1 0) &&
    [Reg64.r12, .r13, .r14, .r15, .rbp].all (fun r ↦ S.reg r == some (.reg r))
/-- The common branch to rejection after testing a callee's AL. -/
def testExit : Exit :=
  .cond (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)) label_13

/-- The bytecode claim's point and value, relative to `Work`. -/
abbrev bytecodePointOff : Nat := workBusOff + busBytecodePointOff
abbrev bytecodeValueOff : Nat := workBusOff + busBytecodeValueOff

private theorem bytecodeValueOff_eq : bytecodeValueOff = 151544 := by native_decide

/-- In the last comparison, `sete` replaces AL with the equality test for limb 2. -/
def raxSym : Sym :=
  .bin .merge .W8 (.load 0 72 8)
    (.ite (.cmp .eq .W64 (.load 0 72 8) (.load 1 (bytecodeValueOff + 16) 8)) (.lit 1) (.lit 0))

/-- `evaluate`'s point: the bus's bytecode point when its count is below `68`, else empty. -/
def ptSym : Sym :=
  .ite (.cmp .ult .W64 (.load 1 bytecodePointOff 8) (.lit 68)) (.ptr 1 (bytecodePointOff + 8)) (.lit 8)
def ptLenSym : Sym :=
  .ite (.cmp .ult .W64 (.load 1 bytecodePointOff 8) (.lit 68)) (.load 1 bytecodePointOff 8) (.lit 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 bodyS
sym_block run_b2 := exec b2 workS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 workS
sym_block run_b5 := exec b5 bodyS
sym_block run_b6 := exec b6 workS
sym_block run_b7 := exec b7 bodyS
sym_block run_b8 := exec b8 workS
sym_block run_b9 := exec b9 bodyS
sym_block run_b10 := exec b10 workS
sym_block run_b11 := exec b11 bodyS
sym_block run_b12 := exec b12 workS
sym_block run_b13 := exec b13 bodyS
sym_block run_b14 := exec b14 workS
sym_block run_b15 := exec b15 bodyS
sym_block run_b16 := exec b16 workS
sym_block run_b17 := exec b17 workS
sym_block run_b18 := exec b18 (bodyAt 8)
sym_block run_b19 := exec b19 workS
sym_block run_b20 := exec b20 (bodyAt 24)
sym_block run_b21 := exec b21 workS
sym_block run_b22 := exec b22 workS
sym_block run_b23 := exec b23 workS
sym_block run_b24 := exec b24 bodyS
sym_block run_b25 := exec b25 bodyS

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS, .call NativeRustcVmX64.Vm.ReadAnnouncedSizes.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS,
    .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not label_13) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem exit_b2 : exec b2 workS =
    some (after b2 workS, .call NativeRustcVmX64.Vm.CommitStack.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem exit_b4 : exec b4 workS =
    some (after b4 workS, .call NativeRustcVmX64.Vm.ReadOod.entryLabel) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem exit_b6 : exec b6 workS =
    some (after b6 workS, .call NativeRustcVmX64.Vm.VerifyBusBalance.entryLabel) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem exit_b8 : exec b8 workS =
    some (after b8 workS, .call NativeRustcVmX64.Vm.TablePhase.entryLabel) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem exit_b10 : exec b10 workS =
    some (after b10 workS, .call NativeRustcVmX64.Vm.TableColumnClaims.entryLabel) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem exit_b12 : exec b12 workS =
    some (after b12 workS, .call NativeRustcVmX64.Vm.PublicInputPhase.entryLabel) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem exit_b14 : exec b14 workS =
    some (after b14 workS, .call NativeRustcVmX64.Vm.KeccakPhase.entryLabel) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem exit_b16 : exec b16 workS =
    some (after b16 workS, .call NativeRustcVmX64.Vm.RingSwitch.entryLabel) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem exit_b17 : exec b17 workS =
    some (after b17 workS, .call NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem exit_b19 : exec b19 workS =
    some (after b19 workS, .call NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) :=
  run_b19.trans (by rw [after_eq run_b19])
public theorem exit_b20 : exec b20 (bodyAt 24) = some (after b20 (bodyAt 24),
    .cond (SBool.cmp .eq .W32 (.load 0 48 4) (.lit 1)).not label_13) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem exit_b21 : exec b21 workS = some (after b21 workS,
    .cond (SBool.cmp .eq .W64 (.load 0 56 8) (.load 1 bytecodeValueOff 8)).not label_14) :=
  run_b21.trans (by rw [after_eq run_b21, bytecodeValueOff_eq])
public theorem exit_b22 : exec b22 workS = some (after b22 workS,
    .cond (SBool.cmp .eq .W64 (.load 0 64 8) (.load 1 (bytecodeValueOff + 8) 8)).not label_14) :=
  run_b22.trans (by rw [after_eq run_b22, bytecodeValueOff_eq])
public theorem exit_b23 : exec b23 workS = some (after b23 workS, .jump label_14) :=
  run_b23.trans (by rw [after_eq run_b23])
public theorem exit_b24 : exec b24 bodyS = some (after b24 bodyS, .fall) :=
  run_b24.trans (by rw [after_eq run_b24])
public theorem exit_b25 : exec b25 bodyS = some (after b25 bodyS, .ret (.load 0 128 8)) :=
  run_b25.trans (by rw [after_eq run_b25])

/-- The tests after the calls. -/
public theorem exit_test : ∀ b ∈ [b3, b5, b7, b9, b11, b13, b15],
    exec b bodyS = some (after b bodyS, testExit) ∧ TestOk (after b bodyS) = true := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨run_b3.trans (by rw [after_eq run_b3]; rfl), by rw [after_eq run_b3]; native_decide⟩
  · exact ⟨run_b5.trans (by rw [after_eq run_b5]; rfl), by rw [after_eq run_b5]; native_decide⟩
  · exact ⟨run_b7.trans (by rw [after_eq run_b7]; rfl), by rw [after_eq run_b7]; native_decide⟩
  · exact ⟨run_b9.trans (by rw [after_eq run_b9]; rfl), by rw [after_eq run_b9]; native_decide⟩
  · exact ⟨run_b11.trans (by rw [after_eq run_b11]; rfl), by rw [after_eq run_b11]; native_decide⟩
  · exact ⟨run_b13.trans (by rw [after_eq run_b13]; rfl), by rw [after_eq run_b13]; native_decide⟩
  · exact ⟨run_b15.trans (by rw [after_eq run_b15]; rfl), by rw [after_eq run_b15]; native_decide⟩

/-- The test after the stacked opening first releases its outgoing arguments. -/
public theorem exit_b18 : exec b18 (bodyAt 8) = some (after b18 (bodyAt 8), testExit) ∧
    TestOk (after b18 (bodyAt 8)) = true :=
  ⟨run_b18.trans (by rw [after_eq run_b18]; rfl), by rw [after_eq run_b18]; native_decide⟩

/-- The prologue: the slots, `read_announced_sizes`'s arguments, the bytecode's length loaded from
the program's word `4`. -/
public theorem ok_b0 : ProOk 128 32 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 128) ∧
    (after b0 entryS).reg .rdi = some (.reg .rdi) ∧
    (after b0 entryS).reg .rsi = some (.load 1 32 8) ∧
    (after b0 entryS).reg .rdx = some (.reg .r8) ∧ (after b0 entryS).reg .rbx = some (.reg .r8) ∧
    (after b0 entryS).reg .rbp = some (.reg .rcx) ∧ (after b0 entryS).reg .r12 = some (.reg .rdi) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) ∧ (after b0 entryS).reg .r15 = some (.ptr 1 0) := by
  native_decide

/-- `b1`: `read_announced_sizes`'s tag tested. -/
public theorem ok_b1 : TestOk (after b1 bodyS) = true ∧
    (after b1 bodyS).reg .rdx = some (.reg .rdx) := by
  native_decide

/-- `b2`: the rate to R13, the program's count to offset `40`, the stack's log-size (the layout's
word `2`) to R14, `commit_stack` with the lanes (word `3`). -/
public theorem ok_b2 : CallOk 32 48 (after b2 workS) = true ∧
    (∀ j < 8, findWrite 0 (40 + j) (after b2 workS).mem = some (.reg .r14, j)) ∧
    (after b2 workS).reg .rdi = some (.reg .r12) ∧ (after b2 workS).reg .rsi = some (.load 1 16 8) ∧
    (after b2 workS).reg .rdx = some (.load 1 24 8) ∧ (after b2 workS).reg .rcx = some (.reg .rdx) ∧
    (after b2 workS).reg .r13 = some (.reg .rdx) ∧ (after b2 workS).reg .r14 = some (.load 1 16 8) ∧
    (after b2 workS).reg .rbp = some (.reg .rbp) := by
  native_decide

/-- `b4`: `read_ood` into `Work.ood`. -/
public theorem ok_b4 : CallOk 32 40 (after b4 workS) = true ∧
    (after b4 workS).reg .rdi = some (.reg .r12) ∧ (after b4 workS).reg .rsi = some (.reg .r14) ∧
    (after b4 workS).reg .rdx = some (.ptr 1 workOodOff) ∧
    [Reg64.r13, .r14, .rbp].all (fun r ↦ (after b4 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b6`: `verify_bus_balance` into `Work.bus` and `Work.claims`, the bus kept in R14. -/
public theorem ok_b6 : CallOk 32 40 (after b6 workS) = true ∧
    (after b6 workS).reg .rdi = some (.reg .r12) ∧ (after b6 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b6 workS).reg .rdx = some (.ptr 1 workBusOff) ∧
    (after b6 workS).reg .rcx = some (.ptr 1 workClaimsOff) ∧
    (after b6 workS).reg .r14 = some (.ptr 1 workBusOff) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b6 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b8`: `table_phase` into `Work.evals`, kept in R14. -/
public theorem ok_b8 : CallOk 32 40 (after b8 workS) = true ∧
    (after b8 workS).reg .rdi = some (.reg .r12) ∧ (after b8 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b8 workS).reg .rdx = some (.reg .r14) ∧
    (after b8 workS).reg .rcx = some (.ptr 1 workEvalsOff) ∧
    (after b8 workS).reg .r14 = some (.ptr 1 workEvalsOff) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b8 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b10`: `table_column_claims`, the claims kept in R14. -/
public theorem ok_b10 : CallOk 32 40 (after b10 workS) = true ∧
    (after b10 workS).reg .rdi = some (.reg .r14) ∧
    (after b10 workS).reg .rsi = some (.ptr 1 workClaimsOff) ∧
    (after b10 workS).reg .r14 = some (.ptr 1 workClaimsOff) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b10 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b12`: `public_input_phase` on the public input (RBP). -/
public theorem ok_b12 : CallOk 32 40 (after b12 workS) = true ∧
    (after b12 workS).reg .rdi = some (.reg .r12) ∧ (after b12 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b12 workS).reg .rdx = some (.reg .rbp) ∧ (after b12 workS).reg .rcx = some (.reg .r14) ∧
    [Reg64.r13, .r14, .rbp].all (fun r ↦ (after b12 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b14`: `keccak_phase`, the Keccak output (`Work.keccak`) in R8 and kept in RBP. -/
public theorem ok_b14 : CallOk 32 40 (after b14 workS) = true ∧
    (after b14 workS).reg .rdi = some (.reg .r12) ∧
    (after b14 workS).reg .rsi = some (.load 1 72 8) ∧
    (after b14 workS).reg .rdx = some (.ptr 1 workEvalsOff) ∧
    (after b14 workS).reg .rcx = some (.ptr 1 workScratchOff) ∧
    (after b14 workS).reg .r8 = some (.ptr 1 workKeccakOff) ∧
    (after b14 workS).reg .rbp = some (.ptr 1 workKeccakOff) ∧
    [Reg64.r13, .r14].all (fun r ↦ (after b14 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b16`: `ring_switch` on the Keccak slices into `Work.ring`, kept in R14. -/
public theorem ok_b16 : CallOk 32 40 (after b16 workS) = true ∧
    (after b16 workS).reg .rdi = some (.reg .r12) ∧
    (after b16 workS).reg .rsi = some (.ptr 1 (workKeccakOff + NativeRustcVm.KeccakGkr.slicesOff)) ∧
    (after b16 workS).reg .rdx = some (.ptr 1 workRingOff) ∧
    (after b16 workS).reg .r14 = some (.ptr 1 workRingOff) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b16 workS).reg r == some (.reg r)) = true := by
  native_decide

/-- `b17`: `verify_stacked_opening`, its three argument words at offsets `8` to `31`. -/
public theorem ok_b17 : CallOk 0 32 (after b17 workS) = true ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b17 workS).mem = some (.ptr 1 workOodOff, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b17 workS).mem = some (.ptr 1 workScalesOff, j)) ∧
    (∀ j < 8, findWrite 0 (24 + j) (after b17 workS).mem = some (.ptr 1 workWhirOff, j)) ∧
    (after b17 workS).reg .rdi = some (.reg .r12) ∧ (after b17 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b17 workS).reg .rdx = some (.reg .r13) ∧ (after b17 workS).reg .rcx = some (.reg .r14) ∧
    (after b17 workS).reg .r8 = some (.reg .rbp) ∧
    (after b17 workS).reg .r9 = some (.ptr 1 workClaimsOff) := by
  native_decide

/-- `b19`: `evaluate` writes to the frame at offset `48`. -/
public theorem ok_b19 : CallOk 16 32 (after b19 workS) = true ∧
    (∀ j < 8, findWrite 0 (24 + j) (after b19 workS).mem = some (.ptr 1 workScaledOff, j)) ∧
    (after b19 workS).reg .rdi = some (.ptr 0 48) ∧ (after b19 workS).reg .rsi = some (.reg .r15) ∧
    (after b19 workS).reg .rdx = some (.load 0 40 8) ∧ (after b19 workS).reg .rcx = some ptSym ∧
    (after b19 workS).reg .r8 = some ptLenSym ∧
    (after b19 workS).reg .r9 = some (.ptr 1 workLowOff) := by
  native_decide

/-- `b20`: `evaluate`'s tag tested. -/
public theorem ok_b20 : TestOk (after b20 (bodyAt 24)) = true := by
  native_decide

public theorem ok_b21 : WorkTestOk (after b21 workS) = true ∧
    (after b21 workS).reg .rax = some (.lit 0) := by
  native_decide

public theorem ok_b22 : WorkTestOk (after b22 workS) = true ∧
    (after b22 workS).reg .rax = some (.reg .rax) := by
  native_decide

public theorem ok_b23 : MidOk 128 40 slots (after b23 workS) = true ∧ (after b23 workS).mem = [] ∧
    (after b23 workS).reg .rax = some raxSym := by
  native_decide

public theorem ok_b24 : MidOk 128 40 slots (after b24 bodyS) = true ∧ (after b24 bodyS).mem = [] ∧
    (after b24 bodyS).reg .rax = some (.lit 0) := by
  native_decide

public theorem ok_b25 : EpiOk 128 slots (after b25 bodyS) = true ∧ (after b25 bodyS).mem = [] ∧
    (after b25 bodyS).reg .rax = some (.reg .rax) := by
  native_decide

end NativeRustcVmX64.Top.VerifyExecution
