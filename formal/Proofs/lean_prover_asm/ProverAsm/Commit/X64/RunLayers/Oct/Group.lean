module

public import ProverAsm.Commit.X64.RunLayers.Oct.Setup
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: a group's head (`c302`) and end (`c287`)

`w302`'s leaves: nine panics (`chunks_exact`'s counters), the inner loop's head `c492` with lane `0`
next when `n ≥ 8`, else the tail's head `c367`, each with or without a source. With a source the
leaf takes the group's source rows from the frame and moves the frame's to the next group's.
`w287`: the next group's head `c302`, its rows `n` words on, or the return's block `c2940`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w302 := run code (jumpTable code) cuts c302.i c302.S
sym_walk w287n := run code (jumpTable code) cuts (c287 false).i (c287 false).S
sym_walk w287s := run code (jumpTable code) cuts (c287 true).i (c287 true).S

/-- The edge into a group's lanes without a source: the first counter less `n`, lane `0`, no next
source row. -/
def σLn : List (Nat × Sym) := [(58, subN 58), (76, .lit 0), (93, .lit 0)]

/-- The edge into a group's lanes with a source: the counters less `n`, lane `0`, the source's rows
`6` and `7` at lane `0`, the group's source rows from the frame, the next group's. -/
def σLs : List (Nat × Sym) :=
  [(58, subN 58), (68, subN 68), (69, subN 69), (70, subN 70), (71, subN 71), (72, subN 72),
    (73, subN 73), (74, subN 74), (75, subN 75), (76, .lit 0), (77, .load 4 880 8),
    (78, .load 4 888 8)] ++
    (List.range 7).map (fun j => (79 + j, Sym.load 4 (840 + 8 * j) 8)) ++
    (List.range 7).map (fun j => (86 + j, plusN (Sym.load 4 (840 + 8 * j) 8))) ++
    [(93, plusN (.var 59))]

/-- The edge to the next group: its index, its source row `0`, its rows `n` words on. -/
def σNext : List (Nat × Sym) :=
  [(57, .bin .add .W64 (.var 57) (.lit 1)), (59, .var 93)] ++
    [60, 61, 62, 63, 64, 65, 66, 67].map fun j =>
      (j, .bin .add .W64 (.bin .mul .W64 nnS (.lit 8)) (.var j))

theorem e302_367n : edgeOkF 18 σLn c302 (c367 false) 14 w302.S1 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e302_492n : edgeOkF 18 σLn c302 (c492 false) 14 w302.S2 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e302_492s : edgeOkF 18 σLs c302 (c492 true) 14 w302.S11 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e302_367s : edgeOkF 18 σLs c302 (c367 true) 14 w302.S12 [(4, 0, 1384)] = true := by
  heavy_decide
theorem c302_367n : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLn [] c302 (c367 false)) = true := by
  decide
theorem c302_492n : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLn [] c302 (c492 false)) = true := by
  decide
theorem c302_492s : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLs [] c302 (c492 true)) = true := by
  decide
theorem c302_367s : (c302.dirty ++ [(4, 0, 1384)]).all (covered σLs [] c302 (c367 true)) = true := by
  decide

theorem e287n_2940 : edgeOkF 18 [] (c287 false) c2940 14 w287n.S0 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e287n_302 : edgeOkF 18 σNext (c287 false) c302 14 w287n.S0 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e287s_2940 : edgeOkF 18 [] (c287 true) c2940 14 w287s.S0 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e287s_302 : edgeOkF 18 σNext (c287 true) c302 14 w287s.S0 [(4, 0, 1384)] = true := by
  heavy_decide
theorem c287n_2940 : ((c287 false).dirty ++ [(4, 0, 1384)]).all (covered [] [] (c287 false) c2940) =
    true := by decide
theorem c287n_302 : ((c287 false).dirty ++ [(4, 0, 1384)]).all (covered σNext [] (c287 false) c302) =
    true := by decide
theorem c287s_2940 : ((c287 true).dirty ++ [(4, 0, 1384)]).all (covered [] [] (c287 true) c2940) =
    true := by decide
theorem c287s_302 : ((c287 true).dirty ++ [(4, 0, 1384)]).all (covered σNext [] (c287 true) c302) =
    true := by decide

end

end ProverAsm.Commit.X64.RunLayers.Oct
