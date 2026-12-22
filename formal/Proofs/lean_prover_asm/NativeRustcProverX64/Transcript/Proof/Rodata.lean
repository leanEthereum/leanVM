module

public import Bridge.ProverAsm.Statement.Transcript.X64
public import NativeRustcX64.Rodata

/-!
# The round constants of a transcript call on x86-64

The statements place the bytes of rustc's table at its Kraken.label! (`CallHyps.roundConsts`), and
`keccak_f`'s contract reads the 24 constants there (`RcAt`): `rcAt_of_callHyps` gives the second
from the first, for every stack budget an entry point passes down. `roundConstsSize_eq` is the
table's length as a number, for the entry points' `Apart` facts.
-/

public section

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 ProverAsm.Statement.Transcript.X64

/-- A call's round constants meet `keccak_f`'s `RcAt` on the call's whole stack. -/
theorem rcAt_of_callHyps [Host] {m : MachineData} {retAddr : Int64} {stackSize : Nat}
    (h : CallHyps m retAddr stackSize) :
    RcAt m stackSize :=
  RcAt.of_table h.roundConsts.1 h.roundConsts.2.1 h.roundConsts.2.2

/-- The round constants' byte length. `NativeRustcX64.XmssVerifier.roundConstsSize_eq` is the same
fact of leanXMSS's statement, in the module of its verifier's proof, which nothing here needs. -/
theorem roundConstsSize_eq : roundConstsSize = 192 := by
  show rcTable.length = 192
  rw [rcTable_eq, show rcBytes.length = (Native.Keccak.wordsBytes LeanVM.Parameters.keccakRC).length
    from rfl, Native.Keccak.Proof.length_wordsBytes]
  rfl

end NativeRustcProverX64.Transcript

end
