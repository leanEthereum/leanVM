module

public import Statement.Prover.KeccakLayer

/-!
# The Keccak prover

The honest prover of `verifyKeccak` and of the Keccak phase of `verifyExecution` (`keccakPhase`):
the twelve layers (`KeccakLayer.lean`) and the opening's sumcheck, a sum over the remaining cube of
products of two folded tables (`openRound`, `openFold`, by `prodRound`), first over the step and
then over the slot.
-/

@[expose] public section

namespace LeanVM.Prover.KeccakGkr

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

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

/-! ## The shift sumcheck -/

/-- The shift sumcheck's state: the tables `(eq(tau, ·), O)` and `(eq(tau, · + 1), P)`, the claim
`Σ_r eq(tau, r)·O(r) + eq(tau, r + 1)·P(r)`. -/
abbrev ShiftState : Type := (Array E × Array E) × (Array E × Array E)

/-- A shift round's polynomial: the two products' rounds summed. -/
def shiftRound (st : ShiftState) : List E := addCoeffs (prodRound st.1) (prodRound st.2)

/-- A shift round's fold: both pairs of tables, the low coordinate fixed. -/
def shiftFold (st : ShiftState) (c : E) : ShiftState := (prodFold st.1 c, prodFold st.2 c)

/-- **The honest prover of `verifyShift`** on the `KECCAK` table's output words `out` and input
words `input` (its virtual columns, `2^|tau|` rows each) at its point `tau`: the batching
challenges, the sumcheck of `Σ_r eq(tau, r)·O(r) + next(r, tau)·P(r)` (`next(r, tau) =
eq(tau, r + 1)`), `O` the weighted sum of the output and input words and `P` of the output words
the previous words read (`keccakPrevWords`), then the input words' share `I` at its point; the
point, the output's claim (a weight per bit and its value) and the input words' (a weight per word
and its value). -/
def shiftProve (tau : List E) (out input : List (Array K)) :
    Script (List E × (List E × E) × (List E × E)) :=
  (Script.sampleN shiftWordBits).bind fun a ↦
  let w := eqKernel a
  let n := 2 ^ tau.length
  let eq := eqTable tau
  let cell (t : List (Array K)) (j x : Nat) : E := ofK ((t.getD j #[]).getD x 0)
  let inputWeights := (List.range keccakInputWords).map fun v ↦ w.getD (shiftInputBase + v) 0
  let own := Array.ofFn (n := n) fun x ↦
    sumE ((List.range keccakOutputWords).map fun j ↦ w.getD j 0 * cell out j x.1) +
      sumE ((List.range keccakInputWords).map fun v ↦ inputWeights.getD v 0 * cell input v x.1)
  let previous := Array.ofFn (n := n) fun x ↦
    sumE ((List.range keccakPrevWords.length).map fun p ↦
      w.getD (shiftPrevBase + p) 0 * cell out (keccakPrevWords.getD p 0) x.1)
  let next := Array.ofFn (n := n) fun x ↦ eq.getD (x.1 + 1) 0
  (sumcheckBy shiftRound shiftFold (List.replicate tau.length none)
      ((eq, own), (next, previous))).bind fun r ↦
  let inputValue := dot inputWeights (input.map (mleK · r.1))
  (Script.sendE inputValue).bind fun _ ↦
  let eqAt := r.2.1.1.getD 0 0
  let nextAt := r.2.2.1.getD 0 0
  let words := (List.range keccakOutputWords).map fun j ↦ eqAt * w.getD j 0 +
    nextAt * sumE ((List.range keccakPrevWords.length).filterMap fun p ↦
      if keccakPrevWords.getD p 0 = j then some (w.getD (shiftPrevBase + p) 0) else none)
  let value := dot words (out.map (mleK · r.1))
  .ret (r.1, (keccakOutputWeights words, value), (inputWeights, inputValue))

/-- **The honest prover of the Keccak phase** (`keccakPhase`): the shift sumcheck on the `KECCAK`
table's output and input words (its virtual columns in `cols`) at the table's point
(`evaluations`), then the reduction on `q_keccak` (the column `qkeccak`), the table of log-height
`τ`, at the shift's point and words. -/
def keccakPhaseProve (τ : Nat) (cols : Array (Array K)) (evaluations : List (List E × List E)) :
    Script Unit :=
  let qk := cols.getD qkeccak #[]
  let base := globalColumnBases.getD opKeccak 0
  let out := (List.range keccakOutputWords).map fun w ↦ cols.getD (base + keccakOut + w) #[]
  let input := (List.range keccakInputWords).map fun v ↦ cols.getD (base + keccakInw + v) #[]
  (shiftProve (evaluations.getD opKeccak ([], [])).1 out input).bind fun r ↦
  keccakProve (fun n ↦ qk.getD n 0) (τ - 4) r.1 r.2.1 r.2.2

end LeanVM.Prover.KeccakGkr

end
