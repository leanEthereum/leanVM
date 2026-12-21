module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyKeccak
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyKeccak.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyKeccak
public meta import NativeRustcVmX64.Transcript.Frame

/-! Symbolic block certificates for the word batching, first claim, physical copies and exit.
The ordinary call slot is at 32; the first claim pushes two arguments and calls from 16;
the opening pushes three arguments and padding, using offset 0. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyKeccak NativeRustcVmX64.Transcript

@[expose] public section

abbrev entryS : SState := init [3816] [(.rsp, .ptr 0 3808)]
abbrev bodyS : SState := init [3816] [(.rsp, .ptr 0 40)]
abbrev entryArgs : List (Sym × Nat × Int) := [(.ptr 0 3816, 1, 0), (.ptr 0 3824, 1, 8)]
abbrev argsS : SState := init [3816, 16] [(.rsp, .ptr 0 40)] [] [] entryArgs

abbrev memsetS : SState :=
  (init [3816, 16, 8] [(.rsp, .ptr 0 40)] [] []
    (entryArgs ++ [(.label "memset@GOTPCREL", 2, 0)])).withKnownBytes 2 0 8 (.label "memset")

abbrev memcpyS : SState :=
  (init [3816, 8] [(.rsp, .ptr 0 40)] [] [] [(.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

abbrev copyAgainS : SState := init [3816]
  [(.rsp, .ptr 0 40), (.r14, .ptr 0 2616), (.r12, .label "memcpy")]

abbrev copyLastS : SState := init [3816, 16]
  [(.rsp, .ptr 0 40), (.r14, .ptr 0 2616), (.r12, .label "memcpy")] [] [] entryArgs

abbrev wordPointS : SState := init [3816] [(.rsp, .ptr 0 40), (.r15, .ptr 0 1304)]
abbrev firstReturnS : SState := init [3816] [(.rsp, .ptr 0 24)]
abbrev openReturnS : SState := init [3816] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_block front_b0 := exec b0 entryS
sym_block front_b1 := exec b1 memsetS
sym_block front_b2 := exec b2 wordPointS
sym_block front_b3 := exec b3 wordPointS
sym_block front_b4 := exec b4 bodyS
sym_block front_b5 := exec b5 bodyS
sym_block front_b6 := exec b6 bodyS
sym_block front_b7 := exec b7 bodyS
sym_block front_b8 := exec b8 argsS
sym_block front_b9 := exec b9 bodyS
sym_block front_b10 := exec b10 bodyS
sym_block front_b11 := exec b11 bodyS
sym_block front_b12 := exec b12 bodyS
sym_block front_b13 := exec b13 firstReturnS
sym_block front_b14 := exec b14 memcpyS
sym_block front_b15 := exec b15 copyAgainS
sym_block front_b16 := exec b16 copyLastS
sym_block front_b41 := exec b41 argsS
sym_block front_b42 := exec b42 openReturnS
sym_block front_b43 := exec b43 bodyS
sym_block front_b44 := exec b44 bodyS

public section

abbrev writesBelow (S : SState) (n : Nat) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n

theorem front_entry : ProOk frameSize bodyOff frontSlots (after b0 entryS) = true ∧
    writesBelow (after b0 entryS) frameSize := by decide +kernel

theorem front_frames :
    (MidOk frameSize callOff frontSlots (after b1 memsetS) = true ∧ writesBelow (after b1 memsetS) 56) ∧
    (MidOk frameSize callOff frontSlots (after b2 wordPointS) = true ∧ writesBelow (after b2 wordPointS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b3 wordPointS) = true ∧ writesBelow (after b3 wordPointS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b6 bodyS) = true ∧ writesBelow (after b6 bodyS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b8 argsS) = true ∧ writesBelow (after b8 argsS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b9 bodyS) = true ∧ writesBelow (after b9 bodyS) 80) ∧
    (MidOk frameSize callOff frontSlots (after b10 bodyS) = true ∧ writesBelow (after b10 bodyS) 40) ∧
    (MidOk frameSize 16 frontSlots (after b12 bodyS) = true ∧ writesBelow (after b12 bodyS) 104) ∧
    (MidOk frameSize bodyOff frontSlots (after b13 firstReturnS) = true ∧ (after b13 firstReturnS).mem = []) ∧
    (MidOk frameSize callOff frontSlots (after b14 memcpyS) = true ∧ writesBelow (after b14 memcpyS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b15 copyAgainS) = true ∧ writesBelow (after b15 copyAgainS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b16 copyLastS) = true ∧ writesBelow (after b16 copyLastS) 40) := by
  decide +kernel

theorem open_frame : MidOk frameSize 0 frontSlots (after b41 argsS) = true ∧
    writesBelow (after b41 argsS) 32 := by decide +kernel

theorem open_args :
    let S := after b41 argsS
    S.reg .rdi = some (.reg .rbx) ∧ S.reg .rsi = some (.load 0 48 8) ∧
    S.reg .rdx = some (.load 0 40 8) ∧ S.reg .rcx = some (.ptr 0 1472) ∧
    S.reg .r8 = some (.ptr 0 152) ∧ S.reg .r9 = some (.ptr 0 80) ∧
    (∀ i < 8, findWrite 0 (8 + i) S.mem = some (.reg .r13, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.reg .r14, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.load 1 8 8, i)) := by decide +kernel

theorem open_return_frame : MidOk frameSize bodyOff frontSlots (after b42 openReturnS) = true ∧
    (after b42 openReturnS).mem = [] ∧
    (after b42 openReturnS).reg .r12 = some (.un .trunc .W32 (.reg .rax)) := by decide +kernel

theorem exit_frames :
    MidOk frameSize bodyOff frontSlots (after b43 bodyS) = true ∧ (after b43 bodyS).mem = [] ∧
    (after b43 bodyS).reg .r12 = some (.lit 0) ∧
    EpiOk frameSize frontSlots (after b44 bodyS) = true ∧ (after b44 bodyS).mem = [] ∧
    (after b44 bodyS).reg .rax = some (.un .trunc .W32 (.reg .r12)) := by decide +kernel

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
