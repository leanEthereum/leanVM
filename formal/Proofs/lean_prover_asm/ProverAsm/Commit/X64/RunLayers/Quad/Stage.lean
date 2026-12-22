module

public import ProverAsm.Commit.X64.RunLayers.Quad.Lanes
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Lanes
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: eight lanes' second and third stages (`c405`, `c432`)

`w405`: the second stage, twiddle `30`, on rows `(0, 1)`, to `c432`. `w432`'s four leaves: the third
stage, twiddle `31`, on rows `(2, 3)`, multiplied or skipped; the rows `1` and `3`, the pairs'
bottoms, are the xor of the two; the stores of the four chunks; then the next eight lanes (`c306`)
or the tail (`c229`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w405s := run code (jumpTable code) cuts (c405 true).i (c405 true).S
sym_walk w405n := run code (jumpTable code) cuts (c405 false).i (c405 false).S
sym_walk w432s := run code (jumpTable code) cuts (c432 true).i (c432 true).S
sym_walk w432n := run code (jumpTable code) cuts (c432 false).i (c432 false).S

/-- **The second stage**: row `0`'s lanes, multiplied. -/
def σS2 : List (Nat × Sym) :=
  (List.range 2).flatMap fun h => (List.range 4).map fun t => (80 + 4 * h + t, mulQ 30 (gl h) (gl (2 + h)) t)

/-- The next eight lanes. -/
def σ306 : List (Nat × Sym) :=
  [(58, .bin .add .W64 (.var 58) (.lit 8)), (59, .bin .add .W64 (.lit 64) (.var 59)),
    (60, .bin .add .W64 (.lit 64) (.var 60))]

/-- The chunks the stores write. -/
def chunks : List (Nat × Nat × Nat) := [(13, 0, 64), (14, 0, 64), (15, 0, 64), (16, 0, 64)]

theorem e405_432s : edgeOkF 18 σS2 (c405 true) (c432 true) 13 w405s.S0 [] = true := by heavy_decide
theorem c405_432s : ((c405 true).dirty ++ []).all (covered σS2 [] (c405 true) (c432 true)) = true := by
  decide
theorem e432_306ks : edgeOkF 18 σ306 (c432 true) (c306 true) 13 w432s.S0 chunks = true := by
  heavy_decide
theorem e432_306ms : edgeOkF 18 σ306 (c432 true) (c306 true) 13 w432s.S1 chunks = true := by
  heavy_decide
theorem c432_306s : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 true) (c306 true)) = true := by
  decide
theorem e432_229ks : edgeOkF 18 σ306 (c432 true) (c229 true) 13 w432s.S0 chunks = true := by
  heavy_decide
theorem e432_229ms : edgeOkF 18 σ306 (c432 true) (c229 true) 13 w432s.S1 chunks = true := by
  heavy_decide
theorem c432_229s : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 true) (c229 true)) = true := by
  decide
theorem e405_432n : edgeOkF 18 σS2 (c405 false) (c432 false) 13 w405n.S0 [] = true := by heavy_decide
theorem c405_432n : ((c405 false).dirty ++ []).all (covered σS2 [] (c405 false) (c432 false)) = true := by
  decide
theorem e432_306kn : edgeOkF 18 σ306 (c432 false) (c306 false) 13 w432n.S0 chunks = true := by
  heavy_decide
theorem e432_306mn : edgeOkF 18 σ306 (c432 false) (c306 false) 13 w432n.S1 chunks = true := by
  heavy_decide
theorem c432_306n : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 false) (c306 false)) = true := by
  decide
theorem e432_229kn : edgeOkF 18 σ306 (c432 false) (c229 false) 13 w432n.S0 chunks = true := by
  heavy_decide
theorem e432_229mn : edgeOkF 18 σ306 (c432 false) (c229 false) 13 w432n.S1 chunks = true := by
  heavy_decide
theorem c432_229n : [(0, 0, 48), (4, 0, 680)].all (covered σ306 [] (c432 false) (c229 false)) = true := by
  decide

end

end ProverAsm.Commit.X64.RunLayers.Quad
