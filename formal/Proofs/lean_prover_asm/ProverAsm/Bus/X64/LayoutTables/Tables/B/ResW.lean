module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Res
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Res

/-!
# `tables`' phase B: the walks of `three`

`wVM`: `malloc(32)`'s null test. `wVB`: `three`'s first flag, then the loop over `c < 8` pushing `place[c]` for
the `c` with three placed cells, to the output loop's head. Its one leaf is `kH 0`: the bounds check at 1047 and
`do_reserve_and_handle` are never reached.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wVM := run code jt cutsBV vM.i vM.S

theorem vM_edge : edgeOk2 [] vM vB 50 wVM.S1 [] = true := by decide +kernel

theorem vM_within : writesWithin wVM.S1 [] = true := by decide +kernel

sym_walk wVB := run code jt cutsBV vB.i vB.S

/-- The ranges the walk from `vB` writes: the frame, `three`'s first two flags. -/
def limVB : List (Nat × Nat × Nat) := [(0, 0, 2064), (50, 0, 16)]

theorem vB_edge : edgeOk2 [] vB (kH 0) 51 wVB.S0 limVB = true := by decide +kernel

theorem vB_within : writesWithin wVB.S0 limVB = true := by decide +kernel

theorem vB_cov : (vB.dirty ++ limVB).all (coveredP [] [] vB (kH 0) 51) = true := by decide +kernel

theorem vB_lim : limG [(120, 32)] limVB labsB.length = true := by decide +kernel

theorem vB_writes : (recsBL.all fun q => untouched wVB.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
