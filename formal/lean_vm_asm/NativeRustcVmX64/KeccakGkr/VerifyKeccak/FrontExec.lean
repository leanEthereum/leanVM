module

public import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState
public import NativeRustcVmX64.Code.Vm.VerifyKeccak
public meta import NativeRustcVmX64.KeccakGkr.VerifyKeccak.FrontState
public meta import NativeRustcVmX64.Code.Vm.VerifyKeccak

/-! Checked symbolic execution of the word-batching and first-claim blocks. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyKeccak

@[expose] public section

abbrev entryS : SState := init [2600] [(.rsp, .ptr 0 2592)]

abbrev bodyS : SState := init [2600] [(.rsp, .ptr 0 56)]

abbrev argsS : SState :=
  init [2600, 24] [(.rsp, .ptr 0 56)] [] []
    [(.ptr 0 2600, 1, 0), (.ptr 0 2608, 1, 8), (.ptr 0 2616, 1, 16)]

abbrev firstRetS : SState := init [2600] [(.rsp, .ptr 0 24)]

abbrev gotS : SState :=
  (init [2600, 24, 8] [(.rsp, .ptr 0 56)] [] []
    [(.ptr 0 2600, 1, 0), (.ptr 0 2608, 1, 8), (.ptr 0 2616, 1, 16),
      (.gotSlot "memcpy", 2, 0)]).withKnownBytes 2 0 8 (.label "memcpy")

abbrev copyS : SState := init [2600] [(.rsp, .ptr 0 56), (.r13, .label "memcpy")]

abbrev copyArgsS : SState :=
  init [2600, 24] [(.rsp, .ptr 0 56), (.r13, .label "memcpy")] [] []
    [(.ptr 0 2600, 1, 0), (.ptr 0 2608, 1, 8), (.ptr 0 2616, 1, 16)]

end

set_option Elab.async false

sym_block front_b0 := exec b0 entryS
sym_block front_b1 := exec b1 argsS
sym_block front_b2 := exec b2 bodyS
sym_block front_b3 := exec b3 bodyS
sym_block front_b4 := exec b4 bodyS
sym_block front_b5 := exec b5 bodyS
sym_block front_b6 := exec b6 bodyS
sym_block front_b7 := exec b7 argsS
sym_block front_b8 := exec b8 bodyS
sym_block front_b9 := exec b9 bodyS
sym_block front_b10 := exec b10 bodyS
sym_block front_b11 := exec b11 bodyS
sym_block front_b12 := exec b12 bodyS
sym_block front_b13 := exec b13 bodyS
sym_block front_b14 := exec b14 argsS
sym_block front_b15 := exec b15 firstRetS
sym_block front_b16 := exec b16 gotS
sym_block front_b17 := exec b17 copyS
sym_block front_b18 := exec b18 copyS
sym_block front_b19 := exec b19 copyArgsS
sym_block front_b46 := exec b46 bodyS
sym_block front_b47 := exec b47 bodyS

end NativeRustcVmX64.KeccakGkr.VerifyKeccak.V6
