module

public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements' scan: the pairs' `Vec` at a call of `do_reserve_and_handle`

At `cB k`'s call of `do_reserve_and_handle` the pairs' `Vec`'s capacity and pointer are still in its `RawVecInner`
at `1352(%rsp)`, the call's RDI: ghosts 167 and 166 (`fBR`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A leaf calling `do_reserve_and_handle` holds the pairs' capacity and pointer at `1352(%rsp)`. -/
def fBR (lf : Leaf) : Bool :=
  !(lf.stop == .call ProverAsm.Statement.RawVec.coreReserveSym 883) ||
    (wordsIn lf.S 0 1352 (.var 167) && wordsIn lf.S 0 1360 (.var 166))

end

end ProverAsm.Layout.X64.Build
