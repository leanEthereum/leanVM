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

abbrev entryS : SState := init [3672] [(.rsp, .ptr 0 3664)]
abbrev bodyS : SState := init [3672] [(.rsp, .ptr 0 40)]
abbrev entryArgs : List (Sym × Nat × Int) := [(.ptr 0 3672, 1, 0), (.ptr 0 3680, 1, 8)]
abbrev argsS : SState := init [3672, 16] [(.rsp, .ptr 0 40)] [] [] entryArgs

abbrev squeezeS : SState := init [3672, 16] [(.rsp, .ptr 0 3664)] [] [] entryArgs

abbrev memcpyS : SState :=
  (init [3672, 8] [(.rsp, .ptr 0 40)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

abbrev copyAgainS : SState := init [3672]
  [(.rsp, .ptr 0 40), (.r14, .ptr 0 2472), (.r13, .label "memcpy")]

abbrev challengeS : SState := init [3672] [(.rsp, .ptr 0 40), (.r14, .ptr 0 128)]
abbrev firstReturnS : SState := init [3672] [(.rsp, .ptr 0 24)]
abbrev openReturnS : SState := init [3672] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_block front_b0 := exec b0 entryS
sym_block front_b1 := exec b1 squeezeS
sym_block front_b2 := exec b2 challengeS
sym_block front_b3 := exec b3 bodyS
sym_block front_b4 := exec b4 bodyS
sym_block front_b5 := exec b5 bodyS
sym_block front_b6 := exec b6 bodyS
sym_block front_b7 := exec b7 bodyS
sym_block front_b8 := exec b8 bodyS
sym_block front_b9 := exec b9 bodyS
sym_block front_b10 := exec b10 bodyS
sym_block front_b11 := exec b11 firstReturnS
sym_block front_b12 := exec b12 memcpyS
sym_block front_b13 := exec b13 copyAgainS
sym_block front_b14 := exec b14 copyAgainS
sym_block front_b39 := exec b39 argsS
sym_block front_b40 := exec b40 openReturnS
sym_block front_b42 := exec b42 bodyS
sym_block front_b43 := exec b43 bodyS

public section

abbrev writesBelow (S : SState) (n : Nat) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n

theorem front_check : MidOk frameSize frameSize [] (after b0 entryS) = true ∧ (after b0 entryS).mem = [] := by
  decide +kernel

theorem front_entry : ProOk frameSize callOff frontSlots (after b1 squeezeS) = true ∧
    writesBelow (after b1 squeezeS) frameSize := by decide +kernel

theorem front_frames :
    (MidOk frameSize callOff frontSlots (after b2 challengeS) = true ∧ writesBelow (after b2 challengeS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b4 bodyS) = true ∧ writesBelow (after b4 bodyS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b6 bodyS) = true ∧ writesBelow (after b6 bodyS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b7 bodyS) = true ∧ writesBelow (after b7 bodyS) 80) ∧
    (MidOk frameSize callOff frontSlots (after b8 bodyS) = true ∧ writesBelow (after b8 bodyS) 40) ∧
    (MidOk frameSize 16 frontSlots (after b10 bodyS) = true ∧ writesBelow (after b10 bodyS) 104) ∧
    (MidOk frameSize bodyOff frontSlots (after b11 firstReturnS) = true ∧ (after b11 firstReturnS).mem = []) ∧
    (MidOk frameSize callOff frontSlots (after b12 memcpyS) = true ∧ writesBelow (after b12 memcpyS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b13 copyAgainS) = true ∧ writesBelow (after b13 copyAgainS) 40) ∧
    (MidOk frameSize callOff frontSlots (after b14 copyAgainS) = true ∧ writesBelow (after b14 copyAgainS) 40) := by
  decide +kernel

theorem open_frame : MidOk frameSize 0 frontSlots (after b39 argsS) = true ∧
    writesBelow (after b39 argsS) 32 := by decide +kernel

theorem open_args :
    let S := after b39 argsS
    S.reg .rdi = some (.reg .rbx) ∧ S.reg .rsi = some (.load 0 48 8) ∧
    S.reg .rdx = some (.load 0 40 8) ∧ S.reg .rcx = some (.ptr 0 1328) ∧
    S.reg .r8 = some (.ptr 0 176) ∧ S.reg .r9 = some (.ptr 0 80) ∧
    (∀ i < 8, findWrite 0 (8 + i) S.mem = some (.reg .rbp, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.reg .r15, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.load 1 8 8, i)) := by decide +kernel

theorem open_return_frame : MidOk frameSize bodyOff frontSlots (after b40 openReturnS) = true ∧
    (after b40 openReturnS).mem = [] ∧ NativeRustcVmX64.Layout.BuildFrame.Keeps (after b40 openReturnS) [.rax] = true := by decide +kernel

theorem exit_frames :
    MidOk frameSize bodyOff frontSlots (after b42 bodyS) = true ∧ (after b42 bodyS).mem = [] ∧
    (after b42 bodyS).reg .rax = some (.lit 0) ∧
    EpiOk frameSize frontSlots (after b43 bodyS) = true ∧ (after b43 bodyS).mem = [] ∧
    NativeRustcVmX64.Layout.BuildFrame.Keeps (after b43 bodyS) [.rax] = true := by decide +kernel

end
end NativeRustcVmX64.KeccakGkr.VerifyKeccak
