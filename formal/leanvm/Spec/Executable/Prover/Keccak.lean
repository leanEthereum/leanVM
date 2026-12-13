module

public import Spec.Executable.Prover.KeccakLayer

/-!
# The Keccak prover

The honest prover of `verifyKeccak` and of the Keccak phase of `verifyExecution` (`keccakPhase`):
the `KECCAK` table's claims (`keccakClaims`), the twelve layers (`KeccakLayer.lean`) and the
opening's sumcheck, a sum over the remaining cube of products of two folded tables (`openRound`,
`openFold`, by `prodRound`), first over the step and then over the slot.
-/

@[expose] public section

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Iop LeanVM.Protocol.Compile
  Iop.Prover Pcs.Prover Common.Grinding Common.Parameters

/-! ## Sums of products of pairs of tables -/

/-- An opening's state: a scale and pairs of tables, the sum `scale · Σ_pairs Σ_u A(u)·B(u)`. -/
structure OpenState where
  scale : E
  pairs : List (Array E × Array E)

/-- An opening round's polynomial. -/
def openRound (st : OpenState) : List E :=
  scaleCoeffs st.scale <|
    st.pairs.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) (List.replicate 3 0)

/-- An opening round's fold. -/
def openFold (st : OpenState) (c : E) : OpenState :=
  ⟨st.scale, st.pairs.map (prodFold · c)⟩

/-! ## The column's sums -/

/-- The weight the opening puts at slot `o`, slice `z`. -/
def slotWeightOf (segments : List E) (w : Array E) (first count o z : Nat) : E :=
  if 25 * first ≤ o ∧ o < 25 * (first + count) ∧ z < 64 then
    segments.getD (o / 25 - first) 0 * w.getD (64 * (o % 25) + z) 0 else 0

/-- Each step's sum of the column's bits under `w`, which weighs bit `z` of slot `o` at
`w o z`: entry `x` is `Σ_(o, z) w o z·[bit z of col(x + 2^h·o)]`, by byte tables of the weights. -/
def stepSums (col : Nat → K) (h : Nat) (w : Nat → Nat → E) : Array E :=
  let tabs := (List.range 64).map fun o ↦
    (o, Array.ofFn (n := 8) fun k ↦ byteSums fun t ↦ w o (8 * k.val + t))
  Array.ofFn (n := 2 ^ h) fun x ↦
    sumE (tabs.map fun (o, t) ↦ wordDot t (col (x.val + 2 ^ h * o)).lane.toNat)

/-- The slices of the column's slots at the steps' point `a`: entry `(o, z)` is
`Σ_x eq(a, x)·[bit z of col(x + 2^h·o)]`. -/
def sliceTable (col : Nat → K) (h : Nat) (a : List E) : Array (Array E) :=
  let eq := eqTable a
  Array.ofFn (n := 64) fun o ↦ (List.range (2 ^ h)).foldl (fun acc x ↦
    addBits (eq.getD x 0) (col (x + 2 ^ h * o.val)).lane.toNat 64 acc) (Array.replicate 64 0)

/-- The weight the input words, combined by `rho`, put on slot `o`, slice `z`: bit `z` of the
slot, read by an input word's window, weighs `rho_v·x^t` at the window's bit `t`. -/
def inputSlotWeights (rho : List E) : Array (Array E) :=
  (List.range keccakInputWords).foldl (fun (acc : Array (Array E)) v ↦
    (inputWordWindows v).foldl (fun acc win ↦
      (List.range win.len).foldl (fun acc z ↦
        acc.modify win.slot fun row ↦ row.modify (win.fromBit + z)
          (· + rho.getD v 0 * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
    (Array.replicate 64 (Array.replicate 64 0))

/-! ## The reduction -/

/-- **The opening**: the claim on the inputs the layers leave, `claim`, with the committed outputs'
part of the first claim (weights `committedW`, step sums `committedSums`) and the input words'
claim (weights `blockW`) at the steps' point whose equality table is `eq`, batched by the powers of
`gamma`. A sumcheck over the step of the inputs' step weight and the instance's against each one's
sum, then over the slot of the slices there against the batched weights, then the `64` slices. -/
def openProve (col : Nat → K) (P : Nat) (claim : KeccakClaim) (eq committedSums : Array E)
    (committedW blockW : Nat → Nat → E) (gamma : E) : Script Unit :=
  let h := P + 4
  let inputW := slotWeightOf (eqKernel (claim.point.drop P)) claim.weights.toArray 0 keccakSegments
  let inputSums := stepSums col h inputW
  let blockSums := stepSums col h blockW
  let pack := eqTable (claim.point.take P)
  let stepW := Array.ofFn (n := 2 ^ h) fun x ↦
    claim.mu.getD (x.val % 16) 0 * pack.getD (x.val / 16) 0
  let instanceSums := Array.ofFn (n := 2 ^ h) fun x ↦
    gamma * (committedSums.getD x.val 0 + gamma * blockSums.getD x.val 0)
  (sumcheckBy openRound openFold (List.replicate h none)
      ⟨1, [(stepW, inputSums), (eq, instanceSums)]⟩).bind fun y ↦
  let onInputs := ((y.2.pairs.getD 0 (#[], #[])).1).getD 0 0
  let onInstance := ((y.2.pairs.getD 1 (#[], #[])).1).getD 0 0
  let sl := sliceTable col h y.1
  let pairs := (List.range 64).map fun z ↦
    (Array.ofFn (n := 64) fun o ↦ onInputs * inputW o.val z +
        onInstance * gamma * (committedW o.val z + gamma * blockW o.val z),
      Array.ofFn (n := 64) fun o ↦ (sl.getD o.val #[]).getD z 0)
  (sumcheckBy openRound openFold (List.replicate qkeccakSlotBits none) ⟨1, pairs⟩).bind fun x ↦
  Script.sendList (x.2.pairs.map fun p ↦ p.2.getD 0 0)

/-- **The honest prover of `verifyKeccak`** on the column `col` (`2^(P + 4)` steps), the output's
claim `output` (a weight per bit, its value) and the input words' `inputs` (a weight per word, its
value) at `inst`: the committed outputs' part of the first claim, the reduction, the opening. -/
def keccakProve (col : Nat → K) (P : Nat) (inst : List E) (output inputs : List E × E) :
    Script Unit :=
  (Script.grindBits (grindingBits keccakSegmentBits)).bind fun _ ↦
  (Script.sampleN keccakSegmentBits).bind fun segment ↦
  let committedW :=
    slotWeightOf (eqKernel segment) output.1.toArray 1 (keccakSegments - 1)
  let iw := inputSlotWeights inputs.1
  let blockW (o z : Nat) : E := (iw.getD o #[]).getD z 0
  let eq := eqTable inst
  let committedSums := stepSums col (P + 4) committedW
  let committed := sumRange (2 ^ (P + 4)) fun x ↦ eq.getD x 0 * committedSums.getD x 0
  (Script.sendE committed).bind fun _ ↦
  let first := keccakFirstClaim inst segment output committed
  (layersProve col P (List.range' 0 12) first).bind fun claim ↦
  (Script.grindBits (grindingBits 2)).bind fun _ ↦
  Script.sampleE.bind fun gamma ↦
  openProve col P claim eq committedSums committedW blockW gamma

/-- **The honest prover of the Keccak phase** (`keccakPhase`): the `KECCAK` table's claims on its
output and input words (`keccakClaims`, its samples only) from the table's point and evaluations
(`evaluations`), then the reduction on `q_keccak` (the column `qkeccak`, in `cols`), the table of
log-height `τ`, at the table's point. -/
def keccakPhaseProve (τ : Nat) (cols : Array (Array K)) (evaluations : List (List E × List E)) :
    Script Unit :=
  let qk := cols.getD qkeccak #[]
  let (point, values) := evaluations.getD opKeccak ([], [])
  (Script.follow (keccakClaims
    ((List.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
    ((List.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0))).bind fun r ↦
  keccakProve (fun n ↦ qk.getD n 0) (τ - 4) point r.1 r.2

end LeanVM.Prover.KeccakGkr

end
