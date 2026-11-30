/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.Model

  `Model.verifyKeccakRust` cut where `verify_keccak`'s functional proof (`Proof/Keccak/VerifyKeccakW`) cuts it, each
  piece the model's own text (`verifyKeccakRust_eq` and the `_eq` lemmas, by `rfl`): after the grind (`afterGrind`),
  the segment's challenges (`afterSegment`), the lanes' kernel (`afterLanes`), `last` (`afterLast`), the first claim
  and `committed` (`afterFirst`), the layers' fold from step `s` (`layersFrom`, `afterLayers`), the committed outputs
  (in `afterLayers`), the inputs' opening (`inputsOf`) and the slices (`tailOf`). `shape_vl`: a layer keeps the claim's
  point length and gives `1600` weights, so every claim the layers see meets `verify_layer`'s functional contract
  (`Sized`). `segments_table`, `segBits_table`: the code computes `segments` and `segment_bits` from `depth` by tables
  of comparisons.

  ## Main definitions

  * `segBits`, `weightsOf`, `firstOf`, `tailOf`, `inputsOf`, `afterLayers`, `layersFrom`, `afterFirst`,
    `afterLast`, `afterLanes`, `afterSegment`, `afterGrind`, `Sized`, `segmentsT`, `segBitsT`, `segmentsD`

  ## Main results

  * `verifyKeccakRust_eq`, `afterFirst_eq`, `inputsOf_eq`, `layersFrom_step`, `layersFrom_end`, `run_bind_none`,
    `run_bind_some`, `shape_vl`, `sized_vl`, `segments_table`, `segBits_table`, `segments_le`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.RunB

namespace Rv64mc.Proof.Keccak.VerifyKeccakW

open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Model

/-- `segment_bits`: `log2_ceil(segments)`. -/
def segBits (sh : KeccakShape) : ℕ := log2CeilRust (BitVec.ofNat 64 sh.segments)

/-- The first claim's `1600` weights from the lanes' kernel. -/
def weightsOf (lanes : List E) : List E :=
  (List.range 1600).map fun j ↦ mulKE (lanes.getD (j / 64) 0) (BF64.ofBitVec (1#64 <<< (j % 64)))

/-- The first claim: `committed + last`, `mu` the kernel of `instance[..4]`, the point, the weights. -/
def firstOf (inst point weights : List E) (committed last : E) : KeccakClaim :=
  ⟨committed + last, eqKernelRust (inst.take 4), point, weights⟩

/-- After the slices: the checked product, then the openings. -/
def tailOf (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) (low slot row : List E)
    (value : E) (slices : List E) : TM KeccakOpenings := do
  TM.whenChecked (do
    let atLow ← TM.ofOption (multilinearEvalRust claim.mu low)
    let d ← TM.ofOption (dotRust row slices)
    TM.require (atLow * d = value))
  Pure.pure ⟨outputs, (low ++ claim.point.take sh.packBits ++ slot, slices)⟩

/-- After the outputs: the inputs' `sumcheck`, their opening, the slices. -/
def inputsOf (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) : TM KeccakOpenings := do
  let (low, value) ← TM.sumcheck claim.value 3 (List.replicate 4 none)
  let (slot, row, value) ← openRust sh claim 0 sh.segments value
  let slices ← TM.nextScalars 64
  tailOf sh claim outputs low slot row value slices

/-- After the layers, the last claim `claim`: the committed outputs, if any, then the inputs. -/
def afterLayers (sh : KeccakShape) (inst : List E) (first : KeccakClaim) (committed : E) (claim : KeccakClaim) :
    TM KeccakOpenings :=
  if 1 < sh.segments then do
      let (slot, row, value) ← openRust sh first 1 (sh.segments - 1) committed
      let word ← TM.nextScalar
      TM.whenChecked (TM.require (row.getD 0 0 * word = value))
      let outputs ← Pure.pure (some (inst ++ slot, word))
      inputsOf sh claim outputs
    else do
      let outputs ← Pure.pure none
      inputsOf sh claim outputs

/-- The layers from step `s` on (`s` to `depth - 1`), then the rest. -/
def layersFrom (sh : KeccakShape) (inst : List E) (first : KeccakClaim) (committed : E) (s : ℕ)
    (claim : KeccakClaim) : TM KeccakOpenings := do
  let claim ← (List.range' s (sh.depth - s)).foldlM (fun claim step ↦ verifyLayerRust sh step claim) claim
  afterLayers sh inst first committed claim

/-- After the first claim and `committed`: the first layer, then the others. -/
def afterFirst (sh : KeccakShape) (inst : List E) (first : KeccakClaim) (committed : E) : TM KeccakOpenings := do
  let claim ← verifyLayerRust sh 0 first
  let claim ← (List.range' 1 (sh.depth - 1)).foldlM (fun claim step ↦ verifyLayerRust sh step claim) claim
  afterLayers sh inst first committed claim

/-- After `last`: `committed`, then the first claim. -/
def afterLast (sh : KeccakShape) (inst point weights : List E) (last : E) : TM KeccakOpenings :=
  if 1 < sh.segments then do
      let committed ← TM.nextScalar
      afterFirst sh inst (firstOf inst point weights committed last) committed
    else do
      let committed ← Pure.pure 0
      afterFirst sh inst (firstOf inst point weights committed last) committed

/-- After the lanes' kernel `lanes`: `last`, from the dot of its first `25` values with `output`. -/
def afterLanes (sh : KeccakShape) (inst output segment lanes : List E) : TM KeccakOpenings := do
  let lastDot ← TM.ofOption (dotRust (lanes.take 25) output)
  afterLast sh inst (inst.drop 4 ++ segment) (weightsOf lanes)
    ((eqKernelRust segment).getD (sh.segments - 1) 0 * lastDot)

/-- After the segment's challenges: the lanes' challenges. -/
def afterSegment (sh : KeccakShape) (inst output segment : List E) : TM KeccakOpenings := do
  let lanePt ← TM.samples 5
  afterLanes sh inst output segment (eqKernelRust lanePt)

/-- After the grind: the segment's challenges. -/
def afterGrind (sh : KeccakShape) (inst output : List E) : TM KeccakOpenings := do
  let segment ← TM.samples (segBits sh)
  afterSegment sh inst output segment

theorem verifyKeccakRust_eq (sh : KeccakShape) (inst output : List E) :
    verifyKeccakRust sh inst output =
      (TM.require (inst.length = sh.logSteps ∧ output.length = 25 ∧ 4 ≤ sh.logSteps) >>= fun _ ↦
        TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 (segBits sh + 5))) >>= fun _ ↦
          afterGrind sh inst output) := rfl

theorem afterFirst_eq (sh : KeccakShape) (inst : List E) (first : KeccakClaim) (committed : E) :
    afterFirst sh inst first committed =
      (verifyLayerRust sh 0 first >>= layersFrom sh inst first committed 1) := rfl

theorem inputsOf_eq (sh : KeccakShape) (claim : KeccakClaim) (outputs : Option (List E × E)) :
    inputsOf sh claim outputs = (TM.sumcheck claim.value 3 (List.replicate 4 none) >>= fun r ↦
      openRust sh claim 0 sh.segments r.2 >>= fun o ↦ TM.nextScalars 64 >>= fun slices ↦
        tailOf sh claim outputs r.1 o.1 o.2.1 o.2.2 slices) := rfl

/-- **One more layer**: at a step below `depth`, `verify_layer` then the layers from the next step. -/
theorem layersFrom_step {sh : KeccakShape} {inst : List E} {first : KeccakClaim} {committed : E} {s : ℕ}
    (claim : KeccakClaim) (hs : s < sh.depth) :
    layersFrom sh inst first committed s claim =
      (verifyLayerRust sh s claim >>= layersFrom sh inst first committed (s + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, sh.depth - s = d + 1 := ⟨sh.depth - s - 1, by omega⟩
  have hd' : sh.depth - (s + 1) = d := by omega
  show _ = verifyLayerRust sh s claim >>= fun c ↦ layersFrom sh inst first committed (s + 1) c
  simp only [layersFrom, hd, hd', List.range'_succ, List.foldlM_cons, bind_assoc]

/-- **No more layers** from a step at or past `depth`. -/
theorem layersFrom_end {sh : KeccakShape} {inst : List E} {first : KeccakClaim} {committed : E} {s : ℕ}
    (claim : KeccakClaim) (hs : sh.depth ≤ s) :
    layersFrom sh inst first committed s claim = afterLayers sh inst first committed claim := by
  simp only [layersFrom, Nat.sub_eq_zero_of_le hs, List.range'_zero, List.foldlM_nil, pure_bind]

/-- A failing first step fails the run. -/
theorem run_bind_none {α β : Type} {x : TM α} {k : α → TM β} {t : TState} (h : x.run t = none) :
    (x >>= k).run t = none := by
  rw [StateT.run_bind, h]; rfl

/-- A first step returning `a` at `t'` leaves `k a` at `t'`. -/
theorem run_bind_some {α β : Type} {x : TM α} {k : α → TM β} {t t' : TState} {a : α}
    (h : x.run t = some (a, t')) : (x >>= k).run t = (k a).run t' := by
  rw [StateT.run_bind, h]; rfl

/-- The claims `verify_layer`'s functional contract takes: a point, and `1600` weights. -/
def Sized (c : KeccakClaim) : Prop := c.point ≠ [] ∧ c.weights.length = 1600

/-- **A layer keeps the claim's shape**: its point has the claim's length (one coordinate per equality of the first
    `sumcheck`), its weights are `linear_transpose`'s `1600`. -/
theorem shape_vl (sh : KeccakShape) (step : ℕ) (claim : KeccakClaim) :
    Returns (verifyLayerRust sh step claim) fun c ↦
      c.point.length = claim.point.length ∧ c.weights.length = 1600 := by
  unfold verifyLayerRust
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun s ↦ ?_
  refine Returns.bind (VerifyLayerW.sumcheck_length _ _ _) fun r hr ↦ ?_
  obtain ⟨point, value⟩ := r
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
    Returns.bindAll fun _ ↦ ?_
  refine Returns.bind (R := fun w : List E ↦ w.length = 1600) ?_ fun w hw ↦ Returns.pure ⟨by simpa using hr, hw⟩
  intro t w t' h
  unfold linearTransposeRust at h
  split_ifs at h with h1
  · simp only [TM.ofOption, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  · cases h

/-- **`Sized` kept by a layer.** -/
theorem sized_vl (sh : KeccakShape) (step : ℕ) (claim : KeccakClaim) (hs : Sized claim) :
    Returns (verifyLayerRust sh step claim) Sized := fun t c t' h => by
  obtain ⟨h1, h2⟩ := shape_vl sh step claim t c t' h
  exact ⟨fun hc => hs.1 (List.length_eq_zero_iff.1 (by rw [← h1, hc]; rfl)), h2⟩

/-- `segments` by `depth` (at most `24`). -/
def segmentsT : List ℕ := [24, 24, 12, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

/-- `segment_bits` by `depth` (at most `24`). -/
def segBitsT : List ℕ := [5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `segments` at a depth, as a function of the depth alone. -/
def segmentsD (d : ℕ) : ℕ := ((List.range' 1 24).takeWhile fun n ↦ usizeMul n d ≤ 24).length

theorem segments_table (l d : ℕ) (hd : d ≤ 24) : KeccakShape.segments ⟨l, d⟩ = segmentsT.getD d 0 := by
  have h : ∀ d < 25, segmentsD d = segmentsT.getD d 0 := by decide
  exact h d (by omega)

theorem segBits_table (l d : ℕ) (hd : d ≤ 24) : segBits ⟨l, d⟩ = segBitsT.getD d 0 := by
  have h : ∀ d < 25, log2CeilRust (BitVec.ofNat 64 (segmentsD d)) = segBitsT.getD d 0 := by decide
  exact h d (by omega)

/-- **At most `12` deep, two to `24` segments and a segment bit.** -/
theorem segments_le {sh : KeccakShape} (hd : sh.depth ≤ 12) :
    2 ≤ sh.segments ∧ sh.segments ≤ 24 ∧ 1 ≤ segBits sh := by
  obtain ⟨l, d⟩ := sh
  simp only at hd
  rw [segBits_table l d (by omega), segments_table l d (by omega)]
  have h : ∀ d < 13, 2 ≤ segmentsT.getD d 0 ∧ segmentsT.getD d 0 ≤ 24 ∧ 1 ≤ segBitsT.getD d 0 := by decide
  exact h d (by omega)

end Rv64mc.Proof.Keccak.VerifyKeccakW


/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.verifyKeccakRust_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.verifyKeccakRust_eq

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.afterFirst_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.afterFirst_eq

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.inputsOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.inputsOf_eq

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.layersFrom_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.layersFrom_step

/--
info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.layersFrom_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.layersFrom_end

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.run_bind_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.run_bind_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.run_bind_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.run_bind_some

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.shape_vl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.shape_vl

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.sized_vl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.sized_vl

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.segments_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.segments_table

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.segBits_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.segBits_table

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.segments_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.segments_le
