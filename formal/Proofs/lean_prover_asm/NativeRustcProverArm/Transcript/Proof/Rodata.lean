module

public import Bridge.ProverAsm.Statement.Transcript.Arm
public import NativeRustcArm.Rodata

/-!
# The round constants of a transcript call on AArch64

The statements place the bytes of rustc's table at its Kraken.label! (`CallHyps.roundConsts`), and
`keccak_f`'s contract reads the 24 constants there (`RcAt`): `rcAt_of_callHyps` gives the second
from the first, for every stack budget an entry point passes down. The table is 192 bytes
(`length_rcBytes`, `roundConstsSize_eq`).
-/

public section

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript.Arm

/-- The round constants are 192 bytes. `lean_sig_asm` proves it as `rcBytes_length` in
`NativeRustcArm.TreeFold.Calls` and `NativeRustcArm.WotsLeaf.LeafInv`, whose imports are the proofs
of `tree_fold` and `wots_leaf`, which no entry point of the transcript calls. -/
theorem length_rcBytes : rcBytes.length = 192 := by
  rw [rcBytes, List.length_flatMap]
  simp only [length_wordBytes]
  rfl

/-- The size the statements give the round constants' region is 192 bytes. -/
theorem roundConstsSize_eq : roundConstsSize = 192 := by
  show rcTable.length = 192
  rw [rcTable_eq, length_rcBytes]

/-- A call's round constants meet `keccak_f`'s `RcAt` on the call's whole stack. -/
theorem rcAt_of_callHyps [Host] {m : MachineData} {Fs : List (List Directive)} {stackSize : Nat}
    (h : CallHyps m Fs stackSize) :
    RcAt m stackSize :=
  RcAt.of_table h.roundConsts.1 h.roundConsts.2.1 h.roundConsts.2.2

end NativeRustcProverArm.Transcript

end
