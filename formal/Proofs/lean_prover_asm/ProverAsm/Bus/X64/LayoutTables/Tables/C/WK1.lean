module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.W
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.C.W

/-!
# `tables`' phase C: the output words' loop and its checks

The walk from `cK` runs the loop over `OUTPUT_WINDOWS` (label region 49, so it starts from `withRo` with that
region's words), which writes the permuted state's 36 output words at the frame's 408 to 696, and stops at
`.LBB1172_157` (`cKo`, directive 1386), the words there ghosts 126 to 161 (`σKo`). Each is the output word
`kOutW` of the permuted zero state (`cK1_vals`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- The label words the walk from `cK` reads: `OUTPUT_WINDOWS`' (region 49). -/
def roK : List Write := labWB.filter fun w => w.r = 49

/-- The cuts of C's last two walks: C's, and `.LBB1172_157` after the output words' loop. -/
def cutsK : List Nat := cutsC ++ [1386]

/-- The output words at the frame's 408 to 696, ghosts 126 to 161. -/
def kOW : List Write := (List.range 36).map fun i => ⟨0, 408 + 8 * i, 8, .var (126 + i)⟩

/-- `.LBB1172_157`: the output words' loop done, the words at the frame's 408 (ghosts 126 to 161). -/
def cKo : Cut2 := cutB 1386 [(.r14, .ptr 50 0)] (hdK ++ lastK ++ kW ++ kOW) [(48, 24 * lenC)]

/-- The permuted zero state's output words. -/
def kOutW : List (BitVec 64) := (outputWordsRs zeroState).map UInt64.toBitVec

sym_walk wCK1 := run code jt cutsK cK.i (withRo cK roK).S

/-- The output words' ghosts: the walk's values at the frame's 408 to 696. -/
def σKo : List (Nat × Sym) :=
  (List.range 36).map fun i => (126 + i, ((findWrite 0 (408 + 8 * i) wCK1.S0.mem).map (·.1)).getD (.lit 0))

theorem cK1_edge : edgeOk2 σKo cK cKo cK.rs.length wCK1.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem cK1_within : writesWithin wCK1.S0 [(0, 0, 2064)] = true := by decide +kernel

theorem cK1_cov : (cK.dirty ++ [(0, 0, 2064)]).all (covered σKo [] cK cKo) = true := by decide +kernel

/-- The loop leaves the records, the `Table` at the frame's 1832 and the padding alone. -/
theorem cK1_writes : (rBEnd.recs.all fun q => untouched wCK1.S0 0 q.1 q.2) = true ∧
    untouched wCK1.S0 0 1832 104 = true ∧ untouched wCK1.S0 50 0 (24 * lenC) = true := by
  decide +kernel

theorem cK1_labs : LabsOk cK = true ∧ limG [(48, 24 * lenC)] [(0, 0, 2064)] labsB.length = true ∧
    cK.rs[50]? = some (48, 24 * lenC) := by
  decide +kernel

/-- The ghosts below 126 are kept. -/
theorem σKo_keys : (List.range 126).all (fun j => (σKo.lookup j).isNone) = true := by decide +kernel

/-- **The output words**: each ghost's expression, over the lanes (ghosts 101 to 125), is `kOutW`'s word. -/
theorem cK1_vals :
    (List.range 36).all (fun i => evalV 101 zeroLanes (sv σKo (126 + i)) == some (kOutW.getD i 0)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
