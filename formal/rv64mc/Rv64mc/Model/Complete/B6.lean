module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 6: the Keccak phase

`walk`'s step 6 mirror returns wherever the statement's `keccakPhase` runs, on the table
sumcheck's evaluations (`EvalShaped`), and what it returns is sized for the stacked opening.

* `Comp.verifyKeccak`: `verify_keccak` returns wherever `verifyKeccak` runs, on the shape `walk`
  hands it (the Rust's shape `require`); its pieces `Comp.keccakLayers`, `Comp.keccakOpen`, and
  the lengths that discharge its `Option` steps (`Returns.verifyLayer`, `Returns.keccakOpen`).
* `Returns.verifyKeccak`: the outputs' point and the ring point have `logSteps + 6` coordinates.
* `keccakPhaseComp : KeccakPhaseCompGoal`, `keccakReturns : KeccakReturnsGoal`, from the `KECCAK`
  row of the shaped evaluations (`EvalShaped.keccak`).

No mirror on this path consumes an `Option` helper with `getD` (`scope-completeness.md`, risk 4):
`atLocalRust`, `linearTransposeRust`, `dotRust` and `multilinearEvalRust` are all bound by
`TM.ofOption`.
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Pieces -/

/-- A `require` whose condition holds. -/
private theorem TM.require_of {c : Prop} [Decidable c] (h : c) : TM.require c = Pure.pure () := by
  funext t
  simp [TM.require, h]
  rfl

/-- `instance_weights` has an entry per `RMFE_EMBED` entry. -/
theorem instanceWeightsRust_length (s : E) : (instanceWeightsRust s).length = 16 := by
  simp [instanceWeightsRust, rmfeEmbedRust]

/-- What a layer returns: instance weights of `2^4` entries, and a point as long as its claim's. -/
theorem Returns.verifyLayer (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) :
    Returns (verifyLayerRust shape step claim) fun c ↦
      c.mu.length = 16 ∧ c.point.length = claim.point.length := by
  unfold verifyLayerRust
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
    Returns.bindAll fun s ↦ Returns.bind (Returns.sumcheck _ _ _) fun x hx ↦ ?_
  obtain ⟨_, _⟩ := x
  refine Returns.bindAll fun y ↦ ?_
  obtain ⟨_, _⟩ := y
  exact Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
    Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
      Returns.pure ⟨instanceWeightsRust_length s, by simpa using hx⟩

/-- The layers keep the point's length. -/
theorem Returns.keccakLayers (shape : KeccakShape) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    Returns (steps.foldlM (fun claim step ↦ verifyLayerRust shape step claim) claim)
      fun c ↦ c.point.length = claim.point.length
  | [], _ => by
    rw [List.foldlM_nil]
    exact Returns.pure rfl
  | step :: steps, claim => by
    rw [List.foldlM_cons]
    refine Returns.bind (Returns.verifyLayer shape step claim) fun c hc ↦ ?_
    intro t a t' h
    rw [Returns.keccakLayers shape steps c t a t' h, hc.2]

private theorem foldl_length {α β : Type} (f : List β → α → List β)
    (h : ∀ r a, (f r a).length = r.length) :
    ∀ (L : List α) (r : List β), (L.foldl f r).length = r.length
  | [], _ => rfl
  | a :: L, r => by rw [List.foldl_cons, foldl_length f h L, h]

/-- `open`'s row has a weight per slice. -/
theorem openRow_length (segments slots weights : List E) (first count : ℕ) :
    (openRow segments slots weights first count).length = 64 := by
  unfold openRow
  rw [foldl_length _ (fun r _ ↦ foldl_length _ (fun r _ ↦ foldl_length _
    (fun _ _ ↦ List.length_set ..) _ r) _ r), List.length_replicate]

/-- `open` returns wherever `keccakOpen` runs. -/
theorem Comp.keccakOpen (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    Comp (openRust ⟨logSteps, 12⟩ claim first count value)
      (LeanVM.Protocol.Verifier.keccakOpen logSteps claim first count value) := by
  unfold openRust LeanVM.Protocol.Verifier.keccakOpen
  rw [slotBits_twelve]
  exact Comp.sumcheck_bind _ (by norm_num) (by norm_num) _ fun _ _ _ ↦ Comp.pure _ _

/-- What `open` returns: a slot of `slot_bits` coordinates and a row of 64 weights. -/
theorem Returns.keccakOpen (shape : KeccakShape) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    Returns (openRust shape claim first count value) fun x ↦
      x.1.length = shape.slotBits ∧ x.2.1.length = 64 := by
  unfold openRust
  refine Returns.bind (Returns.sumcheck _ _ _) fun x hx ↦ ?_
  obtain ⟨slot, v⟩ := x
  exact Returns.pure ⟨by simpa using hx, openRow_length ..⟩

/-- The layers return wherever the statement's run, from a claim of the layers' shape. -/
theorem Comp.keccakLayers (logSteps : ℕ) {β γ : Type} :
    ∀ (steps : List ℕ) (claim : KeccakClaim), KeccakSized logSteps claim → claim.mu.length = 16 →
    ∀ (k : KeccakClaim → TM β) (K : KeccakClaim → VerifierProgram γ),
    (∀ c, KeccakSized logSteps c → c.mu.length = 16 → Comp (k c) (K c)) →
    Comp (steps.foldlM (fun claim step ↦ verifyLayerRust ⟨logSteps, 12⟩ step claim) claim >>= k)
      (keccakLayers logSteps steps claim >>= K)
  | [], claim, hw, hmu, k, K, h => by
    simp only [List.foldlM_nil, pure_bind]
    exact h claim hw hmu
  | step :: steps, claim, hw, _, k, K, h => by
    simp only [List.foldlM_cons, bind_assoc]
    rw [LeanVM.Protocol.Verifier.keccakLayers, VerifierProgram.bind_assoc']
    refine Comp.bind (Comp.verifyLayer logSteps step claim hw)
      (SimR.and_returns (SimR.verifyLayer logSteps step claim hw) (Returns.verifyLayer _ step claim))
      fun c b hc ↦ ?_
    obtain ⟨⟨rfl, hc⟩, hmu', -⟩ := hc
    exact Comp.keccakLayers logSteps steps c hc hmu' k K h


/-! ## `verify_keccak` -/

/-- The statement's reduction at two segments, its `if`s taken (`Model.KeccakGkr`'s, private
there). -/
private def keccakSpec (logSteps : ℕ) (inst output : List E) :
    VerifierProgram (List ColumnClaim × List E × List E) :=
  VerifierProgram.grindProofOfWork (grindingBits (keccakSegmentBits + keccakLaneBits)) >>= fun _ ↦
  VerifierProgram.sampleChallenges keccakSegmentBits >>= fun segment ↦
  VerifierProgram.sampleChallenges keccakLaneBits >>= fun lanePoint ↦
  VerifierProgram.readScalar >>= fun committed ↦
  keccakLayers logSteps (List.range keccakDepth)
    (keccakFirstClaim inst segment lanePoint output committed) >>= fun claim ↦
  LeanVM.Protocol.Verifier.keccakOpen logSteps
    (keccakFirstClaim inst segment lanePoint output committed) 1
    (keccakSegments - 1) committed >>= fun x ↦
  VerifierProgram.readScalar >>= fun word ↦
  VerifierProgram.require (x.2.1.headD 0 * word = x.2.2) >>= fun _ ↦
  sumcheck claim.value 3 (List.replicate 4 none) >>= fun y ↦
  LeanVM.Protocol.Verifier.keccakOpen logSteps claim 0 keccakSegments y.2 >>= fun x' ↦
  VerifierProgram.readScalars kBits >>= fun slices ↦
  VerifierProgram.require (multilinearEval claim.mu y.1 * dot x'.2.1 slices = x'.2.2) >>= fun _ ↦
  pure ([(⟨qkeccak, inst.take 4 ++ inst.drop 4 ++ x.1, word⟩ : ColumnClaim)],
    y.1 ++ claim.point.take (logSteps - 4) ++ x'.1, slices)

private theorem verifyKeccak_eq (logSteps : ℕ) (inst output : List E) :
    verifyKeccak logSteps inst output = keccakSpec logSteps inst output := rfl

private theorem eNew_shl (z : ℕ) :
    ofK (BF64.ofBitVec (1#64 <<< z)) = eOfNat (2 ^ z) := by
  have h : (1#64 <<< z) = BitVec.ofNat 64 (2 ^ z) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp
  simp only [eOfNat, K.ofBits, h]

private theorem getD_zero_eq_headD (l : List E) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

/-- **`verify_keccak` returns wherever `verifyKeccak` runs**, on the shape `walk` hands it: a
point of `logSteps` coordinates, at least `4`, and `25` output lanes. -/
theorem Comp.verifyKeccak (logSteps : ℕ) (inst output : List E) (hl : 4 ≤ logSteps)
    (hi : inst.length = logSteps) (ho : output.length = 25) :
    Comp (verifyKeccakRust ⟨logSteps, 12⟩ inst output)
      (LeanVM.Protocol.Verifier.verifyKeccak logSteps inst output) := by
  rw [verifyKeccak_eq]
  unfold verifyKeccakRust keccakSpec
  simp only [segments_twelve, keccakSegments_eq, Nat.one_lt_two, ↓reduceIte, KeccakShape.packBits,
    pure_bind]
  rw [TM.require_of ⟨hi, ho, hl⟩, pure_bind]
  rw [show log2CeilRust (BitVec.ofNat 64 2) = keccakSegmentBits by
      rw [log2CeilRust_eq]; decide,
    grindingBitsRust_ofNat (by decide)]
  refine Comp.bindEq (Comp.grindCheck _) (Sim.grindCheck _) fun _ ↦ ?_
  refine Comp.bindPost (Comp.samples _) (Sim.samples _) (Returns.samples _) fun segment hseg ↦ ?_
  refine Comp.bindPost (Comp.samples _) (Sim.samples _) (Returns.samples _) fun lanePoint hlane ↦ ?_
  rw [eqKernelRust_eq lanePoint (by rw [hlane]; decide),
    eqKernelRust_eq segment (by rw [hseg]; decide)]
  refine Comp.ofOption_bind (dotRust_eq ?_) ?_
  · rw [List.length_take, eqKernel_length, hlane, ho]; decide
  refine Comp.bindEq Comp.nextScalar Sim.nextScalar fun committed ↦ ?_
  have hfirst : (⟨committed + (eqKernel segment).getD (2 - 1) 0 *
        dot ((eqKernel lanePoint).take 25) output,
      eqKernelRust (inst.take 4), inst.drop 4 ++ segment,
      (List.range 1600).map fun j ↦ mulKE ((eqKernel lanePoint).getD (j / 64) 0)
        (BF64.ofBitVec (1#64 <<< (j % 64)))⟩ : KeccakClaim) =
      keccakFirstClaim inst segment lanePoint output committed := by
    rw [eqKernelRust_eq (inst.take 4) (by simp)]
    simp only [keccakFirstClaim, mulKE_eq, eNew_shl, keccakSegments_eq]
    rfl
  rw [hfirst]
  have hsized :
      KeccakSized logSteps (keccakFirstClaim inst segment lanePoint output committed) := by
    refine ⟨by simp [keccakFirstClaim, keccakBits], ?_⟩
    show (inst.drop 4 ++ segment).length = logSteps - 4 + 1
    rw [List.length_append, List.length_drop, hi, hseg, keccakSegmentBits_eq]
  have hmu : (keccakFirstClaim inst segment lanePoint output committed).mu.length = 16 := by
    simp only [keccakFirstClaim, eqKernel_length, List.length_take, hi]
    rw [Nat.min_eq_left hl]; rfl
  rw [show List.range keccakDepth = 0 :: List.range' 1 (12 - 1) by decide,
    LeanVM.Protocol.Verifier.keccakLayers, VerifierProgram.bind_assoc']
  refine Comp.bind (Comp.verifyLayer logSteps 0 _ hsized)
    (SimR.and_returns (SimR.verifyLayer logSteps 0 _ hsized) (Returns.verifyLayer _ 0 _))
    fun c b hc ↦ ?_
  obtain ⟨⟨rfl, hc⟩, hmuc, -⟩ := hc
  refine Comp.keccakLayers logSteps (List.range' 1 (12 - 1)) c hc hmuc _ _ fun claim hcl hmucl ↦ ?_
  refine Comp.bindEq (Comp.keccakOpen logSteps _ 1 1 committed)
    (SimR.keccakOpen logSteps _ 1 1 committed hsized (by norm_num)) fun x ↦ ?_
  obtain ⟨slot, row, value⟩ := x
  refine Comp.bindEq Comp.nextScalar Sim.nextScalar fun word ↦ ?_
  refine Comp.whenChecked_bind (Comp.bindEq (Comp.require_iff ?h) (Sim.require_iff ?h) fun _ ↦ ?_)
  case h => rw [getD_zero_eq_headD]
  refine Comp.sumcheck_bind _ (by norm_num) (by norm_num) _ fun low v hlow ↦ ?_
  refine Comp.bindPost (Comp.keccakOpen logSteps claim 0 2 v)
    (SimR.keccakOpen logSteps claim 0 2 v hcl (by norm_num)) (Returns.keccakOpen _ claim 0 2 v)
    fun x' hx' ↦ ?_
  obtain ⟨slot', row', value'⟩ := x'
  refine Comp.bindPost (Comp.nextScalars _) (Sim.nextScalars _) (Returns.nextScalars _)
    fun slices hsl ↦ Comp.whenChecked_bind ?_
  simp only [bind_assoc]
  refine Comp.ofOption_bind (multilinearEvalRust_eq _ _ ⟨?_, ?_⟩) ?_
  · rw [hlow]; simp
  · rw [hmucl, hlow]; simp
  refine Comp.ofOption_bind (dotRust_eq ?_) ?_
  · rw [hx'.2, hsl]
  exact Comp.bindEq (Comp.require_iff Iff.rfl) (Sim.require_iff Iff.rfl) fun _ ↦ Comp.pure _ _

/-- **What `verify_keccak` returns**: the outputs' point and the ring point both have
`logSteps + 6` coordinates (`q_keccak`'s variables). -/
theorem Returns.verifyKeccak (logSteps : ℕ) (inst output : List E) :
    Returns (verifyKeccakRust ⟨logSteps, 12⟩ inst output) fun o ↦
      (∀ pw ∈ o.outputs, pw.1.length = logSteps + 6) ∧ o.inputs.1.length = logSteps + 6 := by
  unfold verifyKeccakRust
  simp only [segments_twelve, keccakSegments_eq, Nat.one_lt_two, ↓reduceIte, KeccakShape.packBits,
    pure_bind]
  refine Returns.bind (Returns.require _) fun _ hreq ↦ ?_
  obtain ⟨hinst, -, h4⟩ := hreq
  refine Returns.bindAll fun _ ↦ Returns.bind (Returns.samples _) fun segment hseg ↦ ?_
  have hseg' : segment.length = 1 := by rw [hseg, log2CeilRust_eq]; decide
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
    Returns.bind (Returns.verifyLayer _ 0 _) fun c0 hc0 ↦
    Returns.bind (Returns.keccakLayers _ _ c0) fun claim hcl ↦
    Returns.bind (Returns.keccakOpen _ _ 1 (2 - 1) _) fun x hx ↦
    Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦
    Returns.bind (Returns.sumcheck _ _ _) fun y hy ↦
    Returns.bind (Returns.keccakOpen _ claim 0 2 _) fun x' hx' ↦
    Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.pure ⟨?_, ?_⟩
  · intro pw hpw
    simp only [Option.mem_def, Option.some.injEq] at hpw
    subst hpw
    rw [List.length_append, hinst, hx.1, slotBits_twelve, qkeccakSlotBits_eq]
  · have hp : claim.point.length = logSteps - 4 + 1 := by
      rw [hcl, hc0.2, List.length_append, List.length_drop, hinst, hseg']
    simp only [List.length_append, List.length_take, hp, hx'.1, slotBits_twelve, qkeccakSlotBits_eq,
      hy, List.length_replicate]
    omega

/-! ## Step 6 -/

/-- The `KECCAK` table's row in shaped evaluations: present, its point of the table's height,
its `92` values. -/
theorem EvalShaped.keccak {l : LayoutRust} {evs : List (List E × List E)} (h : EvalShaped l evs) :
    ∃ pv, evs[opKeccakRust]? = some pv ∧ evs.getD opKeccak ([], []) = pv ∧
      pv.1.length = l.tableLogHeights.getD opKeccakRust 0 ∧ pv.2.length = 92 := by
  obtain ⟨hlen, pt, -, hf⟩ := h
  have h5 : 5 < evs.length := by omega
  have h5' : 5 < (tablesRust.zip l.tableLogHeights).length := by rw [← hf.length_eq]; omega
  have hr := hf.get h5 h5'
  simp only [List.get_eq_getElem, List.getElem_zip] at hr
  refine ⟨evs[5], List.getElem?_eq_getElem h5, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem?_getD, show opKeccak = 5 from rfl, List.getElem?_eq_getElem h5]
    rfl
  · rw [hr.2.1, List.getD_eq_getElem?_getD, show opKeccakRust = 5 from rfl,
      List.getElem?_eq_getElem (by simp at h5'; omega)]
    rfl
  · rw [hr.2.2]
    rfl

/-- A read of the stream's position, which the statement does not make. -/
private theorem Comp.streamPosition_left {γ δ : Type} {k : ℕ → TM γ} {Q : VerifierProgram δ}
    (hk : ∀ n, Comp (k n) Q) : Comp (TM.streamPosition >>= k) Q := by
  intro t b σ' hi h
  obtain ⟨a, t', h'⟩ := hk t.streamOffset t b σ' hi h
  exact ⟨a, t', by rw [StateT.run_bind]; exact h'⟩

private theorem output_eq (values : List E) (hlen : 65 ≤ values.length) :
    (values.drop keccakOutRust).take stateLanesRust =
      (List.range 25).map fun lane ↦ values.getD (keccakOut + lane) 0 := by
  have h40 : keccakOut = 40 := by decide +kernel
  rw [h40, show keccakOutRust = 40 from rfl, show stateLanesRust = 25 from rfl]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- **Step 6 is complete**: the Keccak phase returns wherever the statement's does, on shaped
evaluations. -/
theorem keccakPhaseComp : KeccakPhaseCompGoal := by
  intro l L hl hb evs hev
  obtain ⟨pv, hpv, hget, hpl, hvl⟩ := hev.keccak
  obtain ⟨-, -, h9, -, -⟩ := hb.shape
  unfold keccakPhaseRust LeanVM.Protocol.Verifier.keccakPhase
  refine Comp.ofOption_bind hpv ?_
  rw [hget]
  obtain ⟨point, values⟩ := pv
  refine Comp.streamPosition_left fun k0 ↦ ?_
  have hlen : keccakOutRust + stateLanesRust ≤ values.length := by
    dsimp only at hvl; rw [hvl]; decide
  rw [ite_eq_left hlen]
  simp only [TM.ofOption, pure_bind]
  rw [output_eq values hlen, hl.keccak, ← hl.heights]
  have h := Comp.bind (Comp.verifyKeccak (l.tableLogHeights.getD opKeccakRust 0) point
    ((List.range 25).map fun lane ↦ values.getD (keccakOut + lane) 0) (le_trans (by norm_num) h9) hpl (by simp))
    (SimR.verifyKeccak _ _ _)
    (k := fun o ↦ TM.streamPosition >>= fun k1 ↦ (Pure.pure (o, k0, k1) : TM _))
    (Q := VerifierProgram.ret) fun _ _ _ ↦ Comp.streamPosition_left fun _ ↦ Comp.pure _ _
  rw [VerifierProgram.bind_ret'] at h
  exact h

/-- `q_keccak`'s placement has the `KECCAK` table's height plus the slot bits of variables. -/
theorem LayoutBuilt.qkeccak_variableCount {l : LayoutRust} (hb : LayoutBuilt l) (p : PlacementRust)
    (hp : l.placements.getD 4 none = some p) :
    p.variableCount = l.tableLogHeights.getD opKeccakRust 0 + 6 := by
  obtain ⟨-, -, -, hv, -⟩ := hb.shape
  rw [hv 4 p hp, ← qkeccakSlotBits_eq]
  rfl

/-- **Step 6's result is sized**: the outputs' claim on `q_keccak` and the ring point have
`q_keccak`'s variables. -/
theorem keccakReturns : KeccakReturnsGoal := by
  intro l evs hb hev
  obtain ⟨pv, hpv, -, hpl, hvl⟩ := hev.keccak
  obtain ⟨-, hk, -, -, -⟩ := hb.shape
  unfold keccakPhaseRust
  rw [hpv]
  simp only [TM.ofOption, pure_bind]
  have hlen : keccakOutRust + stateLanesRust ≤ pv.2.length := by rw [hvl]; decide
  rw [ite_eq_left hlen]
  simp only [pure_bind]
  rw [hk]
  refine Returns.bindAll fun _ ↦ Returns.bind (Returns.verifyKeccak _ _ _) fun o ho ↦
    Returns.bindAll fun _ ↦ Returns.pure ⟨?_, fun p hp ↦ ?_⟩
  · intro c hc p hp
    simp only [List.mem_map, Option.mem_toList] at hc
    obtain ⟨pw, hpw, rfl⟩ := hc
    rw [hb.qkeccak_variableCount p hp]
    exact ho.1 pw hpw
  · rw [hb.qkeccak_variableCount p hp]
    exact ho.2


end

/-- info: 'Rv64mc.Model.Comp.verifyKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Comp.verifyKeccak

/-- info: 'Rv64mc.Model.keccakPhaseComp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccakPhaseComp

/-- info: 'Rv64mc.Model.keccakReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccakReturns

end Rv64mc.Model
