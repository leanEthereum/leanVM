module

public import ProverAsm.Statement.Transcript.Arm
public import NativeRustcArm.Rodata

/-!
# The round constants of a transcript call on AArch64

The statements place the bytes of rustc's table at its label (`CallHyps.roundConsts`), and
`keccak_f`'s contract reads the 24 constants there (`RcAt`): `rcAt_of_callHyps` gives the second
from the first, for every stack budget an entry point passes down.
-/

public section

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript.Arm

/-- A call's round constants meet `keccak_f`'s `RcAt` on the call's whole stack. -/
theorem rcAt_of_callHyps [Host] {m : MachineData} {Fs : List (List Directive)} {stackSize : Nat}
    (h : CallHyps m Fs stackSize) :
    RcAt m stackSize :=
  RcAt.of_table h.roundConsts.1 h.roundConsts.2.1 h.roundConsts.2.2

end NativeRustcProverArm.Transcript

end
