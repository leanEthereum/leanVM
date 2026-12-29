module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.WK1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.C.WK1

/-!
# `tables`' phase C: the padding's output words and their checks

The walk from `cKo` copies the output words (ghosts 126 to 161) into the padding's entries 43 to 78 and reaches D's
entry `arC`. Each byte it writes is `padRowBytes`' over the permuted zero state, its expression evaluated over the
lanes and the output words (`cK_pad`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

sym_walk wCK2 := run code jt cutsK cKo.i cKo.S

theorem cK_edge : edgeOk2 [] cKo arC 10 wCK2.S0 [(0, 0, 2064), (50, 1032, 1896)] = true := by decide +kernel

theorem cK_within : writesWithin wCK2.S0 [(0, 0, 2064), (50, 1032, 1896)] = true := by decide +kernel

theorem cK_cov : (cKo.dirty ++ [(0, 0, 2064), (50, 1032, 1896)]).all (coveredP [] [] cKo arC 10) = true := by
  decide +kernel

/-- The padding outside the entries 43 to 78 left alone. -/
theorem cK_untouched50 : untouched wCK2.S0 50 0 1032 = true ∧
    untouched wCK2.S0 50 1896 (24 * lenC - 1896) = true := by
  decide +kernel

/-- The `Table`'s 104 bytes at the frame's 1832 left alone. -/
theorem cK_untouched : untouched wCK2.S0 0 1832 104 = true := by decide +kernel

theorem cK_labs : LabsOk cKo = true ∧
    limG [(48, 24 * lenC)] [(0, 0, 2064), (50, 1032, 1896)] labsB.length = true ∧
    cKo.rs[50]? = some (48, 24 * lenC) := by
  decide +kernel

/-- **The padding's output words**: each byte the leaf writes in the padding's entries 43 to 78 is `padRowBytes`' over
the permuted zero state, its expression evaluated over the lanes and the output words (ghosts 101 to 161). The
padding is computed once, its bytes indexed by `zipIdx`. -/
theorem cK_pad : ((((padRowBytes zeroState).drop 1032).take 864).zipIdx.all fun (b, t) =>
    match findWrite 50 (1032 + t) wCK2.S0.mem with
    | some (v, i) => (evalV 101 (zeroLanes ++ kOutW) v).map (byteOf · i) == some b
    | none => false) = true := by
  decide +kernel

/-- The padding is zero outside its entries 43 to 78. -/
theorem padBytes_zero : (padRowBytes zeroState).length = 24 * lenC ∧
    ((padRowBytes zeroState).zipIdx.all fun (b, j) => decide (1032 ≤ j ∧ j < 1896) || b == 0) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
