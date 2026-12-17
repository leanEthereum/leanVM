import LeanVM.Prover.Fast.Prover
import LeanVM.Protocol.EndToEnd.Front.BusPadding
import LeanVM.Protocol.EndToEnd.Claims
import LeanVM.Protocol.EndToEnd.Front.BusStack
import LeanVM.Protocol.EndToEnd.Complete.BusSide
import LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsa
import LeanVM.Facts.Verifier
-- `LayoutInstance`'s copies, which `trueShare` runs
import LeanVMTests.Protocol.EndToEnd.Front.Layout

-- The library code the `#guard`s run, compiled with the copies.
fast_copy_modules LeanVM.Protocol.EndToEnd.Front.TablePhase LeanVM.Protocol.EndToEnd.Front.BusShare
  LeanVM.Protocol.EndToEnd.Front.TableFidLeanIsaBus LeanVM.Protocol.EndToEnd.Front.InstanceWith
  LeanVM.Protocol.EndToEnd.Complete.BusSide LeanVM.Protocol.EndToEnd.Complete.FlushesC
  LeanVM.Protocol.LeanIsa

/-!
# Tests: the front phases' fidelity

The parts, in order:

* The padding weight
* Stacked blocks and forms
* The table phase's identities at leanISA
-/

/-!
## The padding weight

* **On the cube.** At every cube point of three coordinates, the verifier's `padding_weight` is
  the indicator of the rows the announced count leaves as padding, `[x ≥ n]`, for every count
  `n ≤ 8`, so it is the multilinear extension of the indicator (`paddingWeight_eq_padWeight`,
  which also covers points off the cube).
* **The last factor is load-bearing.** Without it the loop alone gives `pad_{n mod 2^m}`: at a full
  table (`n = 2^m`, no padding row) it is `1` at every cube point, where the padding weight is
  `0`. A verifier dropping the factor would charge a full table's every row as padding.
* **Inhabitants.** The theorem at a point off the cube.
-/

namespace LeanVMTests.Protocol.EndToEnd.Front.BusPadding

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front

#guard (List.range 8).all fun x ↦ (List.range 9).all fun n ↦
  decide (paddingWeight (boolPoint 3 x) n = if n ≤ x then 1 else 0)

-- An empty table: every row is padding.
#guard (List.range 8).all fun x ↦ decide (paddingWeight (boolPoint 3 x) 0 = 1)

-- Without its last factor the loop is `pad_{n mod 8}`: `1` everywhere at a full table.
#guard (List.range 8).all fun x ↦ decide (foldPad (boolPoint 3 x) 8 = 1)
#guard (List.range 8).all fun x ↦ decide (paddingWeight (boolPoint 3 x) 8 = 0)

/-- The padding weight at a point off the cube is the indicator's extension there. -/
example (r₀ r₁ : E) :
    paddingWeight [r₀, r₁] 3 = Bus.padWeight 3 (vecList [r₀, r₁]) :=
  paddingWeight_eq_padWeight _ _ (by simp)

end LeanVMTests.Protocol.EndToEnd.Front.BusPadding

/-!
## Stacked blocks and forms

* **The verifier's order is the protocol's.** For block sizes with ties, `stack_offsets`' order
  (`ordL`) reads the blocks largest first, ties by index, which is the protocol's stable sort
  (`sortedL`); the verifier's offsets are the prefix sums in that order.
* **Mutation.** Breaking ties by the higher index gives another order: the stability of both sorts
  is what makes the two layouts one.
* **Forms are linear.** `add_scaled` adds the scaled value, also when the added form repeats a
  monomial (merged into one coefficient), and the leaf accumulation adds a block's value to its
  owner's form on the accumulated side only.
-/

namespace LeanVMTests.Protocol.EndToEnd.Front.Stack

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

/-- Blocks named by their index, with ties among the sizes. -/
def sizes : List ℕ := [1, 3, 0, 3, 2, 1]

/-- The block's own size. -/
def κ (i : ℕ) : ℕ := sizes.getD i 0

/-- The blocks, as their indices. -/
def blocks : List ℕ := List.range sizes.length

#guard ordL blocks κ == [1, 3, 4, 0, 5, 2]
#guard sortedL blocks κ == [1, 3, 4, 0, 5, 2]

-- The verifier's offsets at the sorted positions are the prefix sums of the sorted sizes.
#guard (List.range blocks.length).map (fun b ↦
    (stackOffsets (blocks.map κ)).1.getD ((ordL blocks κ).getD b 0) 0) ==
    (List.range blocks.length).map fun b ↦
      (((sortedL blocks κ).take b).map fun a ↦ 2 ^ κ a).sum

-- Mutation: ties broken by the higher index give another order.
#guard ((List.range sizes.length).mergeSort fun i j ↦
    decide (sizes.getD j 0 < sizes.getD i 0 ∨ (sizes.getD j 0 = sizes.getD i 0 ∧ j ≤ i))) !=
      sortedL blocks κ

/-! ### Forms -/

/-- A form with a repeated monomial. -/
def f₁ : Form := ⟨[([0, 1], 3), ([2], 5)]⟩

/-- A form sharing a monomial with `f₁`. -/
def f₂ : Form := ⟨[([2], 7), ([1, 1], 1), ([], 2)]⟩

/-- A row of columns. -/
def col (i : ℕ) : E := (i + 2 : ℕ)

#guard (f₁.addScaled f₂ 11).evaluate col == f₁.evaluate col + 11 * f₂.evaluate col
#guard (f₁.addScaled f₂ 11).terms.length == 4

example (w : E) : (f₁.addScaled f₂ w).evaluate col = f₁.evaluate col + w * f₂.evaluate col :=
  evaluate_addScaled f₁ f₂ w col

/-- A block owned by table `1`, two coordinates, three of its four rows flushing. -/
def blk : BusBlock := ⟨2, 3, [Form.col 0, Form.col 1 3], 1⟩

/-- Three tables of two sides of empty forms. -/
def forms₀ : List (List Form) := List.replicate 3 (List.replicate 2 {})

/-- The value of the form of table `t` and side `k`. -/
def formVal (forms : List (List Form)) (t k : ℕ) : E := ((forms.getD t []).getD k {}).evaluate col

#guard formVal (accFold 1 [5, 7] 9 [(4, blk)] forms₀) 1 1 == 4 * blockVal 9 [5, 7] blk col
#guard formVal (accFold 1 [5, 7] 9 [(4, blk)] forms₀) 1 0 == 0
#guard formVal (accFold 1 [5, 7] 9 [(4, blk)] forms₀) 0 1 == 0

end LeanVMTests.Protocol.EndToEnd.Front.Stack

/-!
## The table phase's identities at leanISA

* **Flushes at values in `E`.** At values of a table's columns outside `K`, every opcode table's
  verifier flushes evaluate to the instance's flush polynomials evaluated by `eval₂`, in order
  (`refFlush_evalE`), `KECCAK`'s flushes of a side included; `JUMP`'s constraints likewise
  (`jumpConstraints_evalE`).
* **The instance's shape.** The sumcheck tables are the six opcode tables, `B = 2`, and the
  boundary columns are the memory columns and `BYTECODE_FINAL_COUNTERS`.
* **The weights.** The verifier's sixteen slot weights are the protocol's fingerprint weights.
* **The boundary blocks, and the mutation that makes the share load-bearing.** At a read whose
  share is the bytecode's the protocol's push boundary values are the verifier's framework
  fingerprints (`bnd_push`); at the same read with another share they are not.
* **Inhabitants.** A read of the right shape at the test's sizes, and the instantiated theorems.
-/

namespace LeanVMTests.Protocol.EndToEnd.Front.TableFid

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.TableSumcheck
open CompPoly CPoly

/-- Four `XOR` instructions. -/
def prog4 : LeanIsaProgram := ⟨2, by decide, fun _ ↦ .xor 0 0 0⟩

/-- A size vector with a table as tall as the memory. -/
def s₁ : Sizes := ⟨16, by decide, ![2 ^ 16, 2 ^ 3, 2 ^ 16, 2 ^ 4, 2 ^ 16, 2 ^ 16]⟩

/-- The instance at the test's sizes. -/
abbrev I₁ : M3Instance := leanIsaInstance prog4 s₁

/-! ### Flushes and constraints at values in `E` -/

/-- Values of table `t`'s columns outside `K`: `y`-multiples of the column index plus one. -/
def eOf (t : Fin 6) : Fin (width (opIdx t)) → E := fun i ↦ yE * (i.val : E) + 1

/-- The verifier's flushes of a side, evaluated at `eOf t`. -/
def refVals (t : Fin 6) (side : Side) : List (List E) :=
  let r := rowE (eOf t)
  (Complete.refSide t side).map fun coords ↦
    (List.range 16).map fun k ↦ (coords.getD k {}).evaluate r

/-- The instance's flushes of a side, evaluated at `eOf t`. -/
def instVals (t : Fin 6) (side : Side) : List (List E) :=
  let r := eOf t
  ((LeanIsa.flushes (opIdx t)).filter fun f ↦ decide (f.1 = side)).map
    fun f ↦ f.2.toList.map fun P ↦ P.eval₂ (algebraMap K E) r

#guard refVals 3 .push == instVals 3 .push
#guard refVals 3 .pull == instVals 3 .pull
#guard refVals 4 .push == instVals 4 .push
#guard refVals 4 .pull == instVals 4 .pull
#guard (Complete.refSide 5 .push).length == 32 && (Complete.refSide 5 .pull).length == 32
#guard refVals 5 .push == instVals 5 .push
#guard refVals 5 .pull == instVals 5 .pull

example (t : Fin 6) (side : Side) : refVals t side = instVals t side := refFlush_evalE t side (eOf t)

-- `JUMP`'s constraints at values outside `K`.
#guard jumpConstraints ((List.finRange 14).map fun i ↦ yE * (i.val : E) + 1) ==
  (LeanIsa.constraints (opIdx 4)).map fun P ↦
    P.eval₂ (algebraMap K E) fun i ↦ yE * (i.val : E) + 1

/-! ### The instance's shape -/

example : I₁.B = 2 := sumcheckB_leanIsa _ _
example : I₁.boundaryColumns = [memCol 0, memCol 1, memCol 2, memCol 3, bfcntCol] :=
  boundaryColumns_leanIsa _ _
example (j : Fin 9) (h : I₁.SumcheckTable j) : 3 ≤ j.val := three_le_of_sumcheckTable _ _ j h
example (t : Fin 6) : I₁.SumcheckTable (opIdx t) := sumcheckTable_opIdx _ _ t

example : I₁.τmax = (tableLogs s₁).foldl max 0 := τmax_leanIsa _ _
example : I₁.μBus ≠ 0 := μBus_ne_zero _ _
example : (busLayout [0, (verifierLayout prog4 s₁).logMemory, (verifierLayout prog4 s₁).logBytecode]
    (verifierLayout prog4 s₁).push).depth = I₁.μBus := busDepth_leanIsa _ _

/-! ### The weights -/

/-- Sixteen slot weights outside `K`. -/
def α₁₆ : List E := (List.range 16).map fun i : ℕ ↦ yE ^ (i + 1)

#guard (List.range 16).all fun k ↦
  α₁₆.getD k 0 == if h : k < 16 then (fingerprintWeights (toAlpha α₁₆))[k] else 0

example (k : Fin 16) : (fingerprintWeights (toAlpha α₁₆))[k.val] = α₁₆.getD k 0 :=
  fingerprintWeights_toAlpha rfl k

/-- Sizes with a one-variable memory and one-row tables, to evaluate the boundary blocks. -/
def sTiny : Sizes := ⟨1, by decide, ![1, 1, 1, 1, 1, 1]⟩

/-- The bytecode's true share at a point's low coordinates, for the slot weights `α₁₆`. -/
def trueShare (s : Sizes) (point : List E) : E :=
  shareTotal (vecOf (2 ^ 4) α₁₆)
    (slotValues (verifierLayout prog4 s).bytecode (point.take prog4.logSize))

/-- Whether the protocol's push boundary values at a read are the verifier's framework
fingerprints (`bnd_push`). -/
def bndPushAgrees (w : BusWit) : Bool :=
  ((boundary prog4 sTiny).filter fun b ↦ decide (b.side = Side.push)).map (fun b ↦
      arkB prog4 sTiny (toAlpha w.alphas) w.beta
        (w.vals _) w.point (.boundary b)) ==
    (fingerprints w.alphas w.memory (w.point.take sTiny.logMem)
      (w.point.take prog4.logSize) w.share (Verifier.gpow 0) 1 1).map (w.beta + ·)

/-- A read whose share is the bytecode's. -/
def r₁₆ : BusWit :=
  ⟨α₁₆, yE, [yE, 1, yE + 1, 1], [0, 1, yE], [1, yE, yE + 1], yE, 1,
    trueShare sTiny [yE, 1, yE + 1, 1], [], 0⟩

/-- The same read with another share. -/
def rWrong : BusWit := { r₁₆ with share := r₁₆.share + 1 }

#guard bndPushAgrees r₁₆
-- Mutation: with a wrong share the boundary blocks are no longer the verifier's fingerprints, so
-- the totals (and `TableFid`'s target) differ.
#guard !bndPushAgrees rWrong

example : bndPushAgrees r₁₆ = true := by
  unfold bndPushAgrees
  rw [bnd_push prog4 sTiny r₁₆ rfl rfl rfl (by decide) (by decide)]
  simp

/-! ### Inhabitants -/

/-- A read of the bus phase of the right shape at the test's sizes. -/
def w₀ : BusWit :=
  ⟨α₁₆, yE, List.replicate I₁.μBus yE, [0, 1, yE], [1, yE, yE + 1], yE, 1,
    trueShare s₁ (List.replicate I₁.μBus yE), [], 0⟩

example : w₀.Shaped I₁ (verifierLayout prog4 s₁) := ⟨by simp [w₀], rfl, rfl, rfl⟩

example (input : PublicInput) :
    TableFid I₁ (leanIsa_conditions _ _) input (verifierLayout prog4 s₁) refCol w₀ :=
  tableFid_leanIsa _ _ input _ w₀ ⟨by simp [w₀], rfl, rfl, rfl⟩ rfl

example (input : PublicInput) (ξ : E) :
    dot (fpsOf ξ) (w₀.result (verifierLayout prog4 s₁)).totals =
      powerBatch (claimed I₁ (busStmt I₁ (leanIsa_conditions _ _) input w₀)) ξ :=
  target_leanIsa _ _ input w₀ (by simp [w₀]) rfl rfl rfl ξ

#guard cpsOf yE == (List.range 2).map (yE ^ ·)
#guard fpsOf yE == [yE ^ 2, yE ^ 3, yE ^ 4]

end LeanVMTests.Protocol.EndToEnd.Front.TableFid
