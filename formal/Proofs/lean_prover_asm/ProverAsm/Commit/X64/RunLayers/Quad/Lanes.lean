module

public import ProverAsm.Commit.X64.RunLayers.Quad.Bfly
public import ProverAsm.Commit.X64.RunLayers.Quad.Group
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Bfly
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: eight lanes' loads and first stage (`c306`, `c320`, `c330`)

`w306`'s leaves: five panics (lane `c + 8` overflows or passes `n`), the loads from the source
(`c320`) or from the block (`c330`). From either, the first stage, twiddle `29`, on the rows' pairs
`(0, 2)` and `(1, 3)` (`σS1`), then the second stage `c405`, or `c432` when its twiddle is zero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w306s := run code (jumpTable code) cuts (c306 true).i (c306 true).S
sym_walk w306n := run code (jumpTable code) cuts (c306 false).i (c306 false).S
sym_walk w320 := run code (jumpTable code) cuts c320.i c320.S
sym_walk w330 := run code (jumpTable code) cuts c330.i c330.S

/-- The edges to the loads: the rows' chunks at lane `c`. -/
def σ330 : List (Nat × Sym) := [(64, a8 42), (65, a8 43), (66, a8 44), (67, a8 45)]
def σ320 : List (Nat × Sym) := σ330 ++ [(68, a8 46), (69, a8 61), (70, a8 62), (71, a8 63)]

/-- Word `t` of half `h` of row `s`'s chunk, the rows' chunks regions `b` to `b + 3`. -/
def ld (b s h t : Nat) : Sym := .load (b + s) (32 * h + 8 * t) 8

/-- **The first stage**, rows' chunks from region `b`: the pairs of rows `(p, p + 2)`, multiplied
(`mul`) or skipped. -/
def σS1 (b : Nat) (mul : Bool) : List (Nat × Sym) :=
  (List.range 2).flatMap fun p => (List.range 2).flatMap fun h => (List.range 4).flatMap fun t =>
    let us := ld b p h
    let vs := ld b (p + 2) h
    [(80 + 4 * (2 * p + h) + t, if mul then mulQ 29 us vs t else us t),
      (80 + 4 * (2 * p + h + 4) + t,
        if mul then mkBin .xor .W64 (mulQ 29 us vs t) (vs t) else mkBin .xor .W64 (vs t) (us t))]

theorem e306_330 : edgeOkF 18 σ330 (c306 false) c330 13 w306n.S1 [] = true := by heavy_decide
theorem e306_320 : edgeOkF 18 σ320 (c306 true) c320 13 w306s.S2 [] = true := by heavy_decide
theorem c306_330 : ((c306 false).dirty ++ []).all (covered σ330 [] (c306 false) c330) = true := by
  decide
theorem c306_320 : ((c306 true).dirty ++ []).all (covered σ320 [] (c306 true) c320) = true := by
  decide

theorem e320_405k : edgeOkF 18 (σS1 17 false) c320 (c405 true) 13 w320.S0 [] = true := by heavy_decide
theorem e320_432k : edgeOkF 18 (σS1 17 false) c320 (c432 true) 13 w320.S0 [] = true := by heavy_decide
theorem e320_432m : edgeOkF 18 (σS1 17 true) c320 (c432 true) 13 w320.S1 [] = true := by heavy_decide
theorem e320_405m : edgeOkF 18 (σS1 17 true) c320 (c405 true) 13 w320.S1 [] = true := by heavy_decide
theorem e330_405k : edgeOkF 18 (σS1 13 false) c330 (c405 false) 13 w330.S0 [] = true := by heavy_decide
theorem e330_432k : edgeOkF 18 (σS1 13 false) c330 (c432 false) 13 w330.S0 [] = true := by heavy_decide
theorem e330_432m : edgeOkF 18 (σS1 13 true) c330 (c432 false) 13 w330.S1 [] = true := by heavy_decide
theorem e330_405m : edgeOkF 18 (σS1 13 true) c330 (c405 false) 13 w330.S1 [] = true := by heavy_decide
theorem c320_405k : (c320.dirty ++ []).all (covered (σS1 17 false) [] c320 (c405 true)) = true := by decide
theorem c320_405m : (c320.dirty ++ []).all (covered (σS1 17 true) [] c320 (c405 true)) = true := by decide
theorem c330_405k : (c330.dirty ++ []).all (covered (σS1 13 false) [] c330 (c405 false)) = true := by decide
theorem c330_405m : (c330.dirty ++ []).all (covered (σS1 13 true) [] c330 (c405 false)) = true := by decide

end

end ProverAsm.Commit.X64.RunLayers.Quad
