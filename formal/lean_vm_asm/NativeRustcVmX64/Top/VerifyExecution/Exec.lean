module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.VerifyExecution
public import NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes.Names
public import NativeRustcVmX64.Code.Vm.CommitStack.Names
public import NativeRustcVmX64.Code.Vm.ReadOod.Names
public import NativeRustcVmX64.Code.Vm.VerifyBusBalance.Names
public import NativeRustcVmX64.Code.Vm.TablePhase.Names
public import NativeRustcVmX64.Code.Vm.TableColumnClaims.Names
public import NativeRustcVmX64.Code.Vm.PublicInputPhase.Names
public import NativeRustcVmX64.Code.Vm.KeccakPhase.Names
public import NativeRustcVmX64.Code.Vm.RingSwitch.Names
public import NativeRustcVmX64.Code.Vm.VerifyStackedOpening.Names
public import NativeRustcVmX64.Code.Vm.ProgramEvaluate.Names
public meta import NativeRustcVmX64.Code.Vm.VerifyExecution
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `verify_execution`'s blocks, run by the symbolic executor (x86-64)

Region 0 the frame: the 112 bytes below the entry's RSP and the return address (RBP, R15, R14,
R13, R12, RBX pushed at offsets `104` to `64`; RSP at offset `8` between the calls, a callee's
return address at `0`, the argument words of `keccak_phase`, `verify_stacked_opening` and
`evaluate` at `8` to `31`, the program's count at `32`, `evaluate`'s `Option<EW>` at `40`).
`entryS` at the entry (`b0`, region 1 the program's header); `bodyS` at the tests and the
epilogue; `workS` with region 1 the working area at RBX, for the blocks ending in a call and `b22`,
which read it or take addresses in it.
-/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

def entryS : SState := init [120, 40] [(.rsp, .ptr 0 112), (.rsi, .ptr 1 0)]
def bodyS : SState := init [120] [(.rsp, .ptr 0 8)]
def workS : SState := init [120, 801568] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- A block ending in a call: RSP at offset `0`, writes in the frame below offset `hi`, RBX the
working area, R12 the `TState`, R15 the program. -/
def CallOk (hi : Nat) (S : SState) : Bool :=
  MidOk 112 0 slots S && S.mem.all (fun w ↦ w.r == 0 && decide (w.off + w.n ≤ hi)) &&
    S.reg .rbx == some (.ptr 1 0) && S.reg .r12 == some (.reg .r12) &&
    S.reg .r15 == some (.reg .r15)

/-- A test: no write, the callee-saved registers kept. -/
def TestOk (S : SState) : Bool :=
  MidOk 112 8 slots S && S.mem.isEmpty &&
    [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].all (fun r ↦ S.reg r == some (.reg r))

/-- `test %al, %al; je .LVerifyExecution_12`. -/
def testExit : Exit :=
  .cond (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)) label_12

/-- The value comparison of `b22`: the limbs' differences or-ed. -/
def diffSym : Sym :=
  .bin .or .W64 (.bin .xor .W64 (.load 1 113280 8) (.load 0 56 8))
    (.bin .xor .W64 (.load 0 48 8) (.load 1 113272 8))

/-- `rax` after `b22`: `sete %al` of the comparison. -/
def raxSym : Sym :=
  .bin .merge .W8 (.bin .xor .W64 (.load 0 48 8) (.load 1 113272 8))
    (.ite (.cmp .eq .W64 diffSym (.lit 0)) (.lit 1) (.lit 0))

/-- `evaluate`'s point: the bus's bytecode point when its count is below `68`, else empty. -/
def ptSym : Sym :=
  .ite (.cmp .ult .W64 (.load 1 112192 8) (.lit 68)) (.ptr 1 112200) (.lit 8)
def ptLenSym : Sym :=
  .ite (.cmp .ult .W64 (.load 1 112192 8) (.lit 68)) (.load 1 112192 8) (.lit 0)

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
sym_block run_b17 := exec b17 bodyS
sym_block run_b18 := exec b18 workS
sym_block run_b19 := exec b19 bodyS
sym_block run_b20 := exec b20 workS
sym_block run_b21 := exec b21 bodyS
sym_block run_b22 := exec b22 workS
sym_block run_b23 := exec b23 bodyS
sym_block run_b24 := exec b24 bodyS

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS, .call NativeRustcVmX64.Vm.ReadAnnouncedSizes.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS,
    .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not label_12) :=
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
public theorem exit_b18 : exec b18 workS =
    some (after b18 workS, .call NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel) :=
  run_b18.trans (by rw [after_eq run_b18])
public theorem exit_b20 : exec b20 workS =
    some (after b20 workS, .call NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) :=
  run_b20.trans (by rw [after_eq run_b20])
public theorem exit_b21 : exec b21 bodyS = some (after b21 bodyS,
    .cond (SBool.cmp .eq .W32 (.load 0 40 4) (.lit 1)).not label_12) :=
  run_b21.trans (by rw [after_eq run_b21])
public theorem exit_b22 : exec b22 workS = some (after b22 workS, .jump label_13) :=
  run_b22.trans (by rw [after_eq run_b22])
public theorem exit_b23 : exec b23 bodyS = some (after b23 bodyS, .fall) :=
  run_b23.trans (by rw [after_eq run_b23])
public theorem exit_b24 : exec b24 bodyS = some (after b24 bodyS, .ret (.load 0 112 8)) :=
  run_b24.trans (by rw [after_eq run_b24])

/-- The tests after the calls. -/
public theorem exit_test : ∀ b ∈ [b3, b5, b7, b9, b11, b13, b15, b17, b19],
    exec b bodyS = some (after b bodyS, testExit) ∧ TestOk (after b bodyS) = true := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  rintro b (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨run_b3.trans (by rw [after_eq run_b3]; rfl), by rw [after_eq run_b3]; decide +kernel⟩
  · exact ⟨run_b5.trans (by rw [after_eq run_b5]; rfl), by rw [after_eq run_b5]; decide +kernel⟩
  · exact ⟨run_b7.trans (by rw [after_eq run_b7]; rfl), by rw [after_eq run_b7]; decide +kernel⟩
  · exact ⟨run_b9.trans (by rw [after_eq run_b9]; rfl), by rw [after_eq run_b9]; decide +kernel⟩
  · exact ⟨run_b11.trans (by rw [after_eq run_b11]; rfl), by rw [after_eq run_b11]; decide +kernel⟩
  · exact ⟨run_b13.trans (by rw [after_eq run_b13]; rfl), by rw [after_eq run_b13]; decide +kernel⟩
  · exact ⟨run_b15.trans (by rw [after_eq run_b15]; rfl), by rw [after_eq run_b15]; decide +kernel⟩
  · exact ⟨run_b17.trans (by rw [after_eq run_b17]; rfl), by rw [after_eq run_b17]; decide +kernel⟩
  · exact ⟨run_b19.trans (by rw [after_eq run_b19]; rfl), by rw [after_eq run_b19]; decide +kernel⟩

/-- The prologue: the slots, `read_announced_sizes`'s arguments, the bytecode's length loaded from
the program's word `4`. -/
public theorem ok_b0 : ProOk 112 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 112) ∧
    (after b0 entryS).reg .rdi = some (.reg .rdi) ∧
    (after b0 entryS).reg .rsi = some (.load 1 32 8) ∧
    (after b0 entryS).reg .rdx = some (.reg .r8) ∧ (after b0 entryS).reg .rbx = some (.reg .r8) ∧
    (after b0 entryS).reg .rbp = some (.reg .rcx) ∧ (after b0 entryS).reg .r12 = some (.reg .rdi) ∧
    (after b0 entryS).reg .r14 = some (.reg .rdx) ∧ (after b0 entryS).reg .r15 = some (.ptr 1 0) := by
  decide +kernel

/-- `b1`: `read_announced_sizes`'s tag tested. -/
public theorem ok_b1 : TestOk (after b1 bodyS) = true ∧
    (after b1 bodyS).reg .rdx = some (.reg .rdx) := by
  decide +kernel

/-- `b2`: the rate to R13, the program's count to offset `32`, the stack's log-size (the layout's
word `2`) to R14, `commit_stack` with the lanes (word `3`). -/
public theorem ok_b2 : CallOk 40 (after b2 workS) = true ∧
    (∀ j < 8, findWrite 0 (32 + j) (after b2 workS).mem = some (.reg .r14, j)) ∧
    (after b2 workS).reg .rdi = some (.reg .r12) ∧ (after b2 workS).reg .rsi = some (.load 1 16 8) ∧
    (after b2 workS).reg .rdx = some (.load 1 24 8) ∧ (after b2 workS).reg .rcx = some (.reg .rdx) ∧
    (after b2 workS).reg .r13 = some (.reg .rdx) ∧ (after b2 workS).reg .r14 = some (.load 1 16 8) ∧
    (after b2 workS).reg .rbp = some (.reg .rbp) := by
  decide +kernel

/-- `b4`: `read_ood` into `Work.ood`. -/
public theorem ok_b4 : CallOk 8 (after b4 workS) = true ∧
    (after b4 workS).reg .rdi = some (.reg .r12) ∧ (after b4 workS).reg .rsi = some (.reg .r14) ∧
    (after b4 workS).reg .rdx = some (.ptr 1 3920) ∧
    [Reg64.r13, .r14, .rbp].all (fun r ↦ (after b4 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b6`: `verify_bus_balance` into `Work.bus` and `Work.claims`, the bus kept in R14. -/
public theorem ok_b6 : CallOk 8 (after b6 workS) = true ∧
    (after b6 workS).reg .rdi = some (.reg .r12) ∧ (after b6 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b6 workS).reg .rdx = some (.ptr 1 4424) ∧
    (after b6 workS).reg .rcx = some (.ptr 1 125096) ∧
    (after b6 workS).reg .r14 = some (.ptr 1 4424) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b6 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b8`: `table_phase` into `Work.evals`, kept in R14. -/
public theorem ok_b8 : CallOk 8 (after b8 workS) = true ∧
    (after b8 workS).reg .rdi = some (.reg .r12) ∧ (after b8 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b8 workS).reg .rdx = some (.reg .r14) ∧
    (after b8 workS).reg .rcx = some (.ptr 1 113288) ∧
    (after b8 workS).reg .r14 = some (.ptr 1 113288) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b8 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b10`: `table_column_claims`, the claims kept in R14. -/
public theorem ok_b10 : CallOk 8 (after b10 workS) = true ∧
    (after b10 workS).reg .rdi = some (.reg .r14) ∧
    (after b10 workS).reg .rsi = some (.ptr 1 125096) ∧
    (after b10 workS).reg .r14 = some (.ptr 1 125096) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b10 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b12`: `public_input_phase` on the public input (RBP). -/
public theorem ok_b12 : CallOk 8 (after b12 workS) = true ∧
    (after b12 workS).reg .rdi = some (.reg .r12) ∧ (after b12 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b12 workS).reg .rdx = some (.reg .rbp) ∧ (after b12 workS).reg .rcx = some (.reg .r14) ∧
    [Reg64.r13, .r14, .rbp].all (fun r ↦ (after b12 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b14`: `keccak_phase`, the Keccak output (`Work.keccak`) its stack argument and kept in
RBP. -/
public theorem ok_b14 : CallOk 16 (after b14 workS) = true ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b14 workS).mem = some (.ptr 1 222384, j)) ∧
    (after b14 workS).reg .rdi = some (.reg .r12) ∧
    (after b14 workS).reg .rsi = some (.load 1 72 8) ∧
    (after b14 workS).reg .rdx = some (.ptr 1 113288) ∧
    (after b14 workS).reg .rcx = some (.ptr 1 311072) ∧
    (after b14 workS).reg .r8 = some (.ptr 1 779040) ∧ (after b14 workS).reg .r9 = some (.reg .r14) ∧
    (after b14 workS).reg .rbp = some (.ptr 1 222384) ∧
    [Reg64.r13, .r14].all (fun r ↦ (after b14 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b16`: `ring_switch` on the Keccak slices into `Work.ring`, kept in R14. -/
public theorem ok_b16 : CallOk 8 (after b16 workS) = true ∧
    (after b16 workS).reg .rdi = some (.reg .r12) ∧
    (after b16 workS).reg .rsi = some (.ptr 1 222968) ∧
    (after b16 workS).reg .rdx = some (.ptr 1 223992) ∧
    (after b16 workS).reg .r14 = some (.ptr 1 223992) ∧
    [Reg64.r13, .rbp].all (fun r ↦ (after b16 workS).reg r == some (.reg r)) = true := by
  decide +kernel

/-- `b18`: `verify_stacked_opening`, its three argument words at offsets `8` to `31`. -/
public theorem ok_b18 : CallOk 32 (after b18 workS) = true ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b18 workS).mem = some (.ptr 1 3920, j)) ∧
    (∀ j < 8, findWrite 0 (16 + j) (after b18 workS).mem = some (.ptr 1 225032, j)) ∧
    (∀ j < 8, findWrite 0 (24 + j) (after b18 workS).mem = some (.ptr 1 227632, j)) ∧
    (after b18 workS).reg .rdi = some (.reg .r12) ∧ (after b18 workS).reg .rsi = some (.ptr 1 0) ∧
    (after b18 workS).reg .rdx = some (.reg .r13) ∧ (after b18 workS).reg .rcx = some (.reg .r14) ∧
    (after b18 workS).reg .r8 = some (.reg .rbp) ∧
    (after b18 workS).reg .r9 = some (.ptr 1 125096) := by
  decide +kernel

/-- `b20`: `evaluate` into the frame's offset `40`, on the program, the bus's bytecode point, `low`
and the `Scaled` (its stack argument). -/
public theorem ok_b20 : CallOk 16 (after b20 workS) = true ∧
    (∀ j < 8, findWrite 0 (8 + j) (after b20 workS).mem = some (.ptr 1 779040, j)) ∧
    (after b20 workS).reg .rdi = some (.ptr 0 40) ∧ (after b20 workS).reg .rsi = some (.reg .r15) ∧
    (after b20 workS).reg .rdx = some (.load 0 32 8) ∧ (after b20 workS).reg .rcx = some ptSym ∧
    (after b20 workS).reg .r8 = some ptLenSym ∧
    (after b20 workS).reg .r9 = some (.ptr 1 516896) := by
  decide +kernel

/-- `b21`: `evaluate`'s tag tested. -/
public theorem ok_b21 : TestOk (after b21 bodyS) = true := by
  decide +kernel

/-- `b22`: the value compared with the bus's claimed value. -/
public theorem ok_b22 : MidOk 112 8 slots (after b22 workS) = true ∧ (after b22 workS).mem = [] ∧
    (after b22 workS).reg .rax = some raxSym := by
  decide +kernel

/-- `b23`: `0`. -/
public theorem ok_b23 : MidOk 112 8 slots (after b23 bodyS) = true ∧ (after b23 bodyS).mem = [] ∧
    (after b23 bodyS).reg .rax = some (.lit 0) := by
  decide +kernel

/-- `b24`: the epilogue, RAX kept. -/
public theorem ok_b24 : EpiOk 112 slots (after b24 bodyS) = true ∧ (after b24 bodyS).mem = [] ∧
    (after b24 bodyS).reg .rax = some (.reg .rax) := by
  decide +kernel

end NativeRustcVmX64.Top.VerifyExecution
