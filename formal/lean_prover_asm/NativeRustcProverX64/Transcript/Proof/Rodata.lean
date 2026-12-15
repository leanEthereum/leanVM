module

public import ProverAsm.Statement.Transcript.X64
public import NativeRustcX64.Rodata

/-!
# The round constants of a transcript call on x86-64

The statements place the bytes of rustc's table at its label (`CallHyps.roundConsts`), and
`keccak_f`'s contract reads the 24 constants there (`RcAt`): `rcAt_of_callHyps` gives the second
from the first, for every stack budget an entry point passes down.
-/

public section

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 ProverAsm.Statement.Transcript.X64

/-- A call's round constants meet `keccak_f`'s `RcAt` on the call's whole stack. -/
theorem rcAt_of_callHyps [Host] {m : MachineData} {retAddr : Int64} {stackSize : Nat}
    (h : CallHyps m retAddr stackSize) :
    RcAt m stackSize :=
  RcAt.of_table h.roundConsts.1 h.roundConsts.2.1 h.roundConsts.2.2

end NativeRustcProverX64.Transcript

end
