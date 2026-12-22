module

public import ProverAsm.Commit.X64.RunLayers.Quad.Setup
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: a group's head (`c193`)

`w193`'s leaves: five panics (`chunks_exact`'s counters), the inner loop's head `c306` with
lane `0` next when `n ≥ 8`, else the tail `c229`, each with or without a source. With a source the
leaf takes the group's source rows from the frame and moves the frame's to the next group's.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w193 := run code (jumpTable code) cuts c193.i c193.S

/-- `x` less `n`. -/
def subN (x : Nat) : Sym := .bin .sub .W64 (.var x) nS

/-- `x`, `n` words on. -/
def plusN (x : Sym) : Sym := .bin .add .W64 x nS8

/-- The edge into the inner loop without a source: RAX and RCX what they hold. -/
def σ193n : List (Nat × Sym) :=
  [(40, subN 40), (47, .lit 0), (58, .lit 0), (59, .load 4 128 8), (60, .load 4 248 8)]

/-- The edge into the inner loop with a source: the group's source rows, the next group's. -/
def σ193s : List (Nat × Sym) :=
  [(40, subN 40), (47, plusN (.var 46)), (50, subN 50), (51, subN 51), (52, subN 52), (53, subN 53),
    (58, .lit 0), (59, .load 4 600 8), (60, .load 4 608 8), (61, .load 4 592 8), (62, .load 4 600 8),
    (63, .load 4 608 8), (72, plusN (.load 4 592 8)), (73, plusN (.load 4 600 8)),
    (74, plusN (.load 4 608 8))]

theorem e193_306n : edgeOkF 18 σ193n c193 (c306 false) 13 w193.S2 [(4, 0, 680)] = true := by heavy_decide
theorem e193_306s : edgeOkF 18 σ193s c193 (c306 true) 13 w193.S7 [(4, 0, 680)] = true := by heavy_decide
theorem c193_306n : (c193.dirty ++ [(4, 0, 680)]).all (covered σ193n [] c193 (c306 false)) = true := by decide
theorem c193_306s : (c193.dirty ++ [(4, 0, 680)]).all (covered σ193s [] c193 (c306 true)) = true := by decide

end

end ProverAsm.Commit.X64.RunLayers.Quad
