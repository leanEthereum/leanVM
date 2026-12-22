module

public import ProverAsm.Model.Whir.StackOpen.Terms

/-!
# The weight over one lane block, lifted from a row of `A`

`Terms::lift` (`crates/prover/pcs/src/stack_open/basis.rs`): after level 0's rounds, the weight
over the one folded lane block from the last row `a` of `A`,
`b[h·2^lowVars + x] = Σ_c a[c]·γ_c(h)·π_c(x) + Σ_rings Φ'(e(·))`, `Φ'` weighing a ring's
coordinates by its `192` terms of `a`.

First each pattern's weight on each block, `g = Σ_c a[c]·γ_c(h)` over its claims
(`parallel::chunks_mut`, a chunk per block, each its own, run in order); then the weight a block
at a time (`parallel::chunks_mut`, a chunk per block): the live patterns' (`g ≠ 0`) tables scaled
and summed, the first product first, then each ring's values `RingFold::add_chunk` adds on the
block's part of its window `[xOffset, xOffset + 2^vars)`. The model writes the eight lanes of an
`F192x8` entry by entry.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- The patterns' weights on every block, `nPatterns` a block: `Σ_c a[c]·γ_c(h)` over each
pattern's claims. -/
def Terms.patternWeights (T : Terms) (a : Array E) : Array E :=
  (Array.range T.nBlocks).flatMap fun h ↦
    (T.patterns.map fun p ↦ p.claims.foldl (fun s c ↦ s + a.getD c 0 * T.gammaAt c h) 0).toArray

/-- Entry `j` of a block from its live patterns: the first product, then the others added. -/
def liveSum (live : List (Pattern × E)) (j : Nat) : E :=
  match live with
  | [] => 0
  | (p, g) :: rest => rest.foldl (fun acc pg ↦ acc + pg.1.low.getD j 0 * pg.2) (p.low.getD j 0 * g)

/-- A ring's values added on the part `[lo, hi)` of block `h` inside its window. -/
def addRing (block h : Nat) (out : Array E) (r : RingWeight × Nat × Nat) : Array E :=
  let (weight, offset, len) := r
  let lo := max (h * block) offset
  let hi := min ((h + 1) * block) (offset + len)
  if lo < hi then
    out.extract 0 (lo - h * block) ++
      weight.addChunk (lo - offset) (out.extract (lo - h * block) (hi - h * block)) ++
      out.extract (hi - h * block) block
  else out

/-- **`Terms::lift`**: the weight over one lane block from the row `a`. -/
def Terms.lift (T : Terms) (a : Array E) : Array E :=
  let block := 2 ^ T.lowVars
  let weights := T.rings.map fun ring ↦
    let vars := min ring.point.length T.laneVars
    ((⟨a.extract ring.first (ring.first + degreeE), ring.point.take vars⟩ : RingWeight),
      ring.xOffset, 2 ^ vars)
  let nP := T.patterns.length
  let gs := T.patternWeights a
  (Array.range T.nBlocks).flatMap fun h ↦
    let live := (List.zip T.patterns (gs.extract (h * nP) ((h + 1) * nP)).toList).filter (·.2 != 0)
    let out := Array.ofFn (n := block) fun j ↦ liveSum live j.val
    weights.foldl (addRing block h) out

end ProverAsm.Model.Whir.StackOpen

end
