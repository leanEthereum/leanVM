module

public import Spec.Prover.Gkr
public import Spec.Prover.Columns

/-!
# The bus phase, executable

The prover of `verifyBusBalance` from the instance's columns `cols` (by global column number):
the fingerprint, the slot weights `eq(a⃗, ·)` and `β`; the three sides' leaves filled
straight into arrays, each side's blocks end to end in `stackOffsets`' order (`stackA`) and padded
with ones; the batched GKR over the three trees (`gkrA`); the framework
columns' extensions at the point (`mleK`); the bytecode's share (`bytecodeShareA`).
-/

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## Stacking -/

/-- `stackOffsets`' order of blocks of the given log-sizes: the stable sort of the indices by
size, larger first. -/
def blockOrder (sizes : List Nat) : List Nat :=
  (List.range sizes.length).mergeSort fun i j ↦ decide (sizes.getD j 0 ≤ sizes.getD i 0)

/-- A side's leaves: the blocks' tables `tab b` in `stackOffsets`' order, padded with ones to
`2^D` entries. -/
def stackA (sizes : List Nat) (tab : Nat → Array E) (D : Nat) : Array E :=
  let body := (blockOrder sizes).foldl (fun acc b ↦ acc ++ tab b) #[]
  body ++ Array.replicate (2 ^ D - body.size) 1

/-- A side's block log-sizes: the framework's, then the tables' blocks'. -/
def sideLogs (fw : List Nat) (blocks : List BusBlock) : List Nat := fw ++ blocks.map (·.logRows)

/-- `1, a, a², …`, `n` terms, by running products. -/
def powsA (a : E) (n : Nat) : Array E :=
  (Nat.fold n (fun _ _ (acc : Array E × E) ↦ (acc.1.push acc.2, acc.2 * a))
    (Array.emptyWithCapacity n, 1)).1

/-! ## The leaves -/

/-- Row `x` of a table whose first global column is `base`, of `width` columns, as a function of
the local column (`0` past the width). -/
def busRowOf (cols : Array (Array K)) (base width x : Nat) (i : Nat) : E :=
  if i < width then ofK ((cols.getD (base + i) #[]).getD x 0) else 0

/-- A table block's leaves: `β` plus the block's fingerprint at every executed row of its owner,
`1` at a padding row. -/
def tableTabA (cols : Array (Array K)) (β : E) (w : List E) (b : BusBlock) : Array E :=
  let base := globalColumnBases.getD b.owner 0
  let width := (tables.getD b.owner default).width
  let coords := b.coordinates.zipIdx.map fun cs ↦ (w.getD cs.2 0, cs.1)
  Array.ofFn (n := 2 ^ b.logRows) fun x ↦
    if x.1 < b.rows then
      β + (coords.map fun aw ↦ aw.1 * aw.2.evaluate (busRowOf cols base width x.1)).sum
    else 1

/-- The state block's one leaf: `β` plus the fingerprint of `(sepState, pc, g⁰)`. -/
def stateTabA (β : E) (w : List E) (pc : E) : Array E :=
  #[β + dot (w.take 3) [sepState, pc, Protocol.Verifier.gpow 0]]

/-- The public input's block, its two reads at count `count`: `β` plus the fingerprint of
`(sepMem, gˣ, count, in_x)`, the word `in_x` the public input's half `x`. -/
def inputTabA (publicInput : Digest256) (pows : Array E) (β : E) (w : List E) (count : E) :
    Array E :=
  let halves := digestCells publicInput
  Array.ofFn (n := 2) fun x ↦
    let word := halves.getD x.1 0
    β + dot (w.take 6) ([sepMem, pows.getD x.1 0, count] ++
      [ofK (word.limb 0), ofK (word.limb 1), ofK (word.limb 2)])

/-- The memory block's leaves: `β` plus the fingerprint of `(sepMem, gʸ, count_y, m_y)`, the
word `m_y` its three limbs, the powers of `g` read off `pows`. -/
def memTabA (cols : Array (Array K)) (logMem : Nat) (pows : Array E) (β : E) (w : List E)
    (cnt : Nat → E) : Array E :=
  let w6 := w.take 6
  let m0 := cols.getD memory0 #[]
  let m1 := cols.getD memory1 #[]
  let m2 := cols.getD memory2 #[]
  Array.ofFn (n := 2 ^ logMem) fun y ↦
    β + dot w6 ([sepMem, pows.getD y.1 0, cnt y.1] ++
      [ofK (m0.getD y.1 0), ofK (m1.getD y.1 0), ofK (m2.getD y.1 0)])

/-- The bytecode block's leaves: `β` plus the fingerprint of `(sepBytecode, gʸ, count_y)` and of
the instruction's sixteen slots. -/
def bcTabA (bc : Array K) (logBc : Nat) (pows : Array E) (β : E) (w : List E) (cnt : Nat → E) :
    Array E :=
  let w3 := w.take 3
  let wA := w.toArray
  let n := 2 ^ logBc
  Array.ofFn (n := n) fun y ↦
    β + (dot w3 [sepBytecode, pows.getD y.1 0, cnt y.1] +
      ((List.range 16).map fun k ↦ wA.getD k 0 * ofK (bc.getD (y.1 + n * k) 0)).sum)

/-- The push side's blocks: the framework (the public input's reads at `g`, the arrays' counts
one), then the tables'. -/
def pushTabA (cols : Array (Array K)) (layout : Layout) (publicInput : Digest256) (pows : Array E)
    (β : E) (w : List E) : Nat → Array E
  | 0 => stateTabA β w (Protocol.Verifier.gpow 0)
  | 1 => inputTabA publicInput pows β w (Protocol.Verifier.gpow 1)
  | 2 => memTabA cols layout.logMemory pows β w fun _ ↦ 1
  | 3 => bcTabA layout.bytecode.toArray layout.logBytecode pows β w fun _ ↦ 1
  | b + 4 => tableTabA cols β w (layout.push.getD b default)

/-- The pull side's blocks: the framework (the public input's reads at one, the final counts),
then the tables'. -/
def pullTabA (cols : Array (Array K)) (layout : Layout) (publicInput : Digest256) (pows : Array E)
    (β : E) (w : List E) : Nat → Array E
  | 0 => stateTabA β w (Protocol.Verifier.gpow (2 ^ layout.logBytecode - 1))
  | 1 => inputTabA publicInput pows β w 1
  | 2 => memTabA cols layout.logMemory pows β w fun y ↦
      ofK ((cols.getD memoryFinalCounters #[]).getD y 0)
  | 3 => bcTabA layout.bytecode.toArray layout.logBytecode pows β w fun y ↦
      ofK ((cols.getD bytecodeFinalCounters #[]).getD y 0)
  | b + 4 => tableTabA cols β w (layout.pull.getD b default)

/-- The count side's blocks: the count cells. -/
def countTabA (cols : Array (Array K)) (layout : Layout) (b : Nat) : Array E :=
  tableTabA cols 0 [1] (layout.count.getD b default)

/-! ## The bytecode's share -/

/-- The stacked bytecode's slots at `low`: slot `x`'s `2^logBc` words' extension at `low`,
`P(low, x)` (the first three slots hold zeros). -/
def bytecodeSlotsA (bc : Array K) (logBc : Nat) (low : List E) : Array E :=
  Array.ofFn (n := 2 ^ busBits) fun x ↦
    mleK (bc.extract (x.1 * 2 ^ logBc) ((x.1 + 1) * 2 ^ logBc)) low

/-- **The bytecode's share** `Σ_x w_x·P(low, x)`, which is `P(low, a⃗)` for `w = eq(a⃗, ·)`. -/
def bytecodeShareA (w : List E) (slots : Array E) : Script Unit :=
  Script.sendE (dot w slots.toList)

/-! ## The phase -/

/-- **The bus phase**: the fingerprint (the slot weights `eq(a⃗, ·)` and `β`), the leaves, the GKR,
the framework values at the point, the bytecode's share. -/
def busFast (layout : Layout) (cols : Array (Array K)) (publicInput : Digest256) : Script Unit :=
  let fw := [0, 1, layout.logMemory, layout.logBytecode]
  let D := (busLayout fw layout.push).depth
  (Script.sampleN busBits).bind fun a ↦ Script.sampleE.bind fun beta ↦
  let w := eqKernel a
  let pows := powsA gen (2 ^ max layout.logMemory layout.logBytecode)
  let L₀ := stackA (sideLogs fw layout.push) (pushTabA cols layout publicInput pows beta w) D
  let L₁ := stackA (sideLogs fw layout.pull) (pullTabA cols layout publicInput pows beta w) D
  let L₂ := stackA (sideLogs [] layout.count) (countTabA cols layout) D
  (gkrA D (treeLayers D L₀) (treeLayers D L₁) (treeLayers D L₂)).bind fun g ↦
    let low := g.2.1.take layout.logMemory
    let bcLow := g.2.1.take layout.logBytecode
    let memory := [mleK (cols.getD memory0 #[]) low, mleK (cols.getD memory1 #[]) low,
      mleK (cols.getD memory2 #[]) low]
    let mf := mleK (cols.getD memoryFinalCounters #[]) low
    let bf := mleK (cols.getD bytecodeFinalCounters #[]) bcLow
    (Script.sendList memory).bind fun _ ↦ (Script.sendE mf).bind fun _ ↦
    (Script.sendE bf).bind fun _ ↦
    bytecodeShareA w (bytecodeSlotsA layout.bytecode.toArray layout.logBytecode bcLow)

end LeanVM.Prover

end
