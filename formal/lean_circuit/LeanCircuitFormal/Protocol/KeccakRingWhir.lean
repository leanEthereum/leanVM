module

public import LeanCircuitFormal.Protocol.TablePhase
public import LeanVM.Protocol.Keccak.Gkr
public import LeanVM.Protocol.EndToEnd.Front.KeccakBridge
public import LeanVM.Protocol.EndToEnd.Front.RingSwitch
public import LeanVM.Protocol.EndToEnd.Front.RingFidelity
public import LeanVM.Protocol.EndToEnd.Front.RingMultilinear
public import LeanVM.Protocol.EndToEnd.Sound.Assemble
public import LeanVM.Protocol.EndToEnd.Sound.Theorem
public import LeanVM.Protocol.Whir.Params.Iface
import LeanVM.Protocol.Whir.Sound.Prob
import Common.Linear

/-!
# Keccak, ring switching, WHIR stacked opening, and whole-verifier assembly for leanCircuit

Composes the five phases of `Verifier.circuitVerifierProgram`:
1. `commitPhase` (rate check, stack root commitment, OOD sample),
2. `busPhase` (`busPhaseSpec`),
3. `tablePhase` (`tablePhaseSpec`),
4. `keccakPhase` (`verifyKeccak` via `KeccakGkr.gkrSpec` and `ringSwitchWith`),
5. `verifyStackedOpeningWith` (via `Whir.Sound.whirSpec` at arbitrary `claims.length ≤ maxBatchedClaims`),

into the whole-program specification `circuitSpec` and doom certificate `circuitCert`, with
`circuitCert_bound` giving per-group error `circuitMsgErr c'` (`= 2^-125` whenever
`nConstraints c' ∉ {5, 6}`, and `≤ 2^-124` unconditionally).
-/

@[expose] public section

namespace LeanCircuitFormal.Protocol

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Ring LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.Protocol.KeccakGkr
open scoped ENNReal NNReal

/-! ## Batch grinding arithmetic -/

theorem batchGrindingBitsAux_pos (claims : ℕ) :
    ∀ (fuel covered bits : ℕ), 0 < bits →
      0 < Verifier.batchGrindingBitsAux claims fuel covered bits
  | 0, _, _, hb => hb
  | fuel + 1, covered, bits, hb => by
    unfold Verifier.batchGrindingBitsAux
    split_ifs
    · exact batchGrindingBitsAux_pos claims fuel (2 * covered) (bits + 1) (by omega)
    · exact hb

theorem batchGrindingBitsFor_pos (claims : ℕ) : 0 < Verifier.batchGrindingBitsFor claims :=
  batchGrindingBitsAux_pos claims claims maxStackedClaims Whir.batchGrindingBits (by decide)

theorem batchGrindingBitsAux_bound (claims L : ℕ) :
    ∀ (fuel covered bits : ℕ), 0 < covered → claims ≤ covered + fuel →
      (covered + 1) * L ≤ 2 ^ (bits + 3) →
      (claims + 1) * L ≤ 2 ^ (Verifier.batchGrindingBitsAux claims fuel covered bits + 3)
  | 0, covered, bits, _, hle, hrow =>
    le_trans (Nat.mul_le_mul_right L (by omega)) hrow
  | fuel + 1, covered, bits, hcov, hle, hrow => by
    unfold Verifier.batchGrindingBitsAux
    split_ifs with hlt
    · refine batchGrindingBitsAux_bound claims L fuel (2 * covered) (bits + 1) (by omega)
        (by omega) ?_
      calc (2 * covered + 1) * L ≤ (2 * (covered + 1)) * L := Nat.mul_le_mul_right L (by omega)
        _ = 2 * ((covered + 1) * L) := by ring
        _ ≤ 2 * 2 ^ (bits + 3) := Nat.mul_le_mul_left 2 hrow
        _ = 2 ^ (bits + 1 + 3) := by rw [show bits + 1 + 3 = (bits + 3) + 1 by omega, pow_succ]; ring
    · exact le_trans (Nat.mul_le_mul_right L (by omega)) hrow

theorem batchGrindingBitsFor_row {μ R J bits : ℕ} (hadm : Whir.Admissible μ R)
    (hbits : Verifier.batchGrindingBitsFor J ≤ bits) :
    (J + 1) * listMax₀ μ R ≤ 2 ^ (bits + 3) := by
  unfold Verifier.batchGrindingBitsFor at hbits
  have h1 := batchGrindingBitsAux_bound J (listMax₀ μ R) J maxStackedClaims Whir.batchGrindingBits
    (by decide) (by omega) (openingIface.lambda_row hadm)
  exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem batchGrindingBitsAux_le_of_le_pow (claims : ℕ) :
    ∀ (k fuel covered bits : ℕ), claims ≤ 2 ^ k * covered →
      Verifier.batchGrindingBitsAux claims fuel covered bits ≤ bits + k
  | 0, fuel, covered, bits, hle => by
    cases fuel with
    | zero => simp [Verifier.batchGrindingBitsAux]
    | succ f =>
      simp only [pow_zero, one_mul] at hle
      simp [Verifier.batchGrindingBitsAux, Nat.not_lt.mpr hle]
  | k + 1, 0, covered, bits, _ => by
    simp [Verifier.batchGrindingBitsAux]
  | k + 1, fuel + 1, covered, bits, hle => by
    unfold Verifier.batchGrindingBitsAux
    split_ifs with hlt
    · have h1 := batchGrindingBitsAux_le_of_le_pow claims k fuel (2 * covered) (bits + 1)
        (by rw [pow_succ] at hle; linarith)
      omega
    · omega

theorem batchGrindingBitsFor_le_of_le_maxBatched {J : ℕ} (hJ : J ≤ Verifier.maxBatchedClaims) :
    Verifier.batchGrindingBitsFor J ≤ 17 := by
  unfold Verifier.batchGrindingBitsFor
  have h1 := batchGrindingBitsAux_le_of_le_pow J 4 J maxStackedClaims Whir.batchGrindingBits
    (by simp only [Verifier.maxBatchedClaims, maxStackedClaims] at hJ ⊢; omega)
  have hb : Whir.batchGrindingBits = 13 := by decide
  omega

/-- Ring switching + batching challenge error is at most `εmsg = 2^-125` after `bits` grinding bits
whenever `batchGrindingBitsFor J ≤ bits`. -/
theorem ring_eps_with {μ R J bits : ℕ} (hadm : Whir.Admissible μ R)
    (hbits : Verifier.batchGrindingBitsFor J ≤ bits) :
    (2 : ℝ≥0∞)⁻¹ ^ bits * (((1 : ℕ) : ℝ≥0∞) * (2 / Fintype.card E) + eBatch J (listMax₀ μ R)) ≤
      εmsg := by
  have hrow := batchGrindingBitsFor_row hadm hbits
  have hsum : ((1 : ℕ) : ℝ≥0∞) * (2 / Fintype.card E) + eBatch J (listMax₀ μ R) =
      ((2 + (J - 1) * listMax₀ μ R : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [eBatch, Nat.cast_one, one_mul, ENNReal.div_add_div_same, Nat.cast_add, Nat.cast_ofNat]
  rw [hsum]
  refine discount_le bits _ ?_
  cases J with
  | zero =>
    simp only [Nat.zero_sub, zero_mul, add_zero]
    exact Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ bits + 3)
  | succ k =>
    rcases Nat.eq_zero_or_pos (listMax₀ μ R) with h0 | hpos
    · rw [h0, mul_zero, add_zero]
      exact Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ bits + 3)
    · have : 2 + (k + 1 - 1) * listMax₀ μ R ≤ (k + 1 + 1) * listMax₀ μ R := by
        simp only [Nat.add_sub_cancel]; nlinarith
      exact le_trans this hrow

/-! ## Return shapes and claim counts -/

theorem retOK_verifyKeccak_len (logSteps : ℕ) (inst output : List E) :
    RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦ r.1.length = 1)
      (verifyKeccak logSteps inst output) := by
  unfold verifyKeccak
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ ?_
  simp only [show 1 < keccakSegments from by decide, ↓reduceIte]
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨slot, weights, value⟩ := r
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    (RetOK.ret (Q := fun cs : List Verifier.ColumnClaim ↦ cs.length = 1) (by simp)).bind
      fun cs hcs ↦ ?_
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨low, v⟩ := r
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨slot', weights', value'⟩ := r
  exact RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.ret hcs

private theorem length_filterMap_option {α β : Type} (l : List (Option α)) (f : ℕ → α → β) :
    (l.zipIdx.filterMap fun x ↦ x.1.map (f x.2)).length = (l.filter Option.isSome).length := by
  have hgen : ∀ (k : ℕ) (l : List (Option α)),
      ((l.zipIdx k).filterMap fun x ↦ x.1.map (f x.2)).length =
        (l.filter Option.isSome).length := by
    intro k l
    induction l generalizing k with
    | nil => simp
    | cons x xs ih =>
      cases x with
      | none => simp [List.zipIdx_cons, ih]
      | some a => simp [List.zipIdx_cons, ih]
  exact hgen 0 l

theorem length_columnClaims {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hlen : layout.placements.length = c'.tables.length)
    (point : List E) (evaluations : List (List E)) :
    (Verifier.columnClaims c' layout point evaluations).length =
      (layout.placements.flatten.filter Option.isSome).length := by
  unfold Verifier.columnClaims
  rw [List.length_flatMap, List.filter_flatten, List.length_flatten, List.map_map,
    list_sum_map_eq_finset, list_sum_map_eq_finset]
  have hzip : c'.tables.zipIdx.length = layout.placements.length := by simp [hlen]
  refine Finset.sum_equiv (finCongr hzip) (by simp) fun t _ ↦ ?_
  have ht' : t.val < layout.placements.length := hzip ▸ t.isLt
  simp only [finCongr_apply, Fin.getElem_fin, Fin.val_cast, List.getElem_zipIdx, zero_add,
    Function.comp_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
  exact length_filterMap_option layout.placements[t.val] (fun j p ↦
    (fun x ↦ eqEval (p.stackPoint (point.take c'.tables[t.val].logHeight) layout.stackLog) x,
      (evaluations[t.val]?.getD [])[j]?.getD 0))

theorem length_circuitClaims {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hlen : layout.placements.length = c'.tables.length)
    (ringClaim : StackClaim) (point : List E) (evaluations : List (List E))
    (outputClaims : List StackClaim) (hout : outputClaims.length = 1) (ood : StackClaim) :
    (ringClaim :: Verifier.columnClaims c' layout point evaluations ++ outputClaims ++ [ood]).length =
      Verifier.stackedClaims layout := by
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
    length_columnClaims hlen, hout, Verifier.stackedClaims,
    show 1 < keccakSegments from by decide, ↓reduceIte]
  omega

theorem keccakLogSteps_ge_nine {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout) :
    9 ≤ layout.keccakLogSteps := by
  have hcl := circuitLayout_valid hval hlay
  have hval' := hval
  simp only [Verifier.Circuit.validate, Bool.and_eq_true] at hval'
  cases hk : c'.tables[c'.keccakTable]? with
  | none => rw [hk] at hval'; simp at hval'
  | some kt =>
    rw [hk] at hval'
    have hkeq : kt = Verifier.keccakComponent c'.keccakChannels kt.rows := beq_iff_eq.mp hval'.2
    have hget : (c'.tables.getD c'.keccakTable default) = kt := by
      rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    rw [hcl.2.2.1, hget, hkeq]
    simp only [Verifier.keccakComponent, keccakMinStepsLog]
    exact le_max_right _ _

/-! ## Step 4a: Keccak GKR reduction -/

/-- Postcondition of `verifyKeccak` inside `Verifier.keccakPhase`. -/
def KeccakGkrPost (c' : Verifier.Circuit) (layout : Verifier.CircuitLayout)
    (S : Set (Column layout.stackLog)) (point : List E) (evaluations : List (List E))
    (r : List Verifier.ColumnClaim × List E × List E) (_ : List Ev) : Prop :=
  r.1.length = 1 ∧ r.2.1.length = layout.keccakLogSteps + 6 ∧ r.2.2.length = 64 ∧
    (∀ cl ∈ r.1, cl.point.length = layout.keccakLogSteps + 6) ∧
    ∀ q ∈ S, ¬ ((∀ cl ∈ Verifier.columnClaims c' layout point evaluations ++
        r.1.map (fun cl ↦ (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x,
          cl.value)), StackClaim.Holds layout.stackLog cl q) ∧
      ∀ i : Fin 64, sliceExt layout.keccakLogSteps (qkCol layout q) r.2.1 i = r.2.2.getD i 0)

theorem keccak_colTrue_of_stackClaim {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (q : Column layout.stackLog) (cl : Verifier.ColumnClaim)
    (hcol : cl.column = qkeccak) (hpt : cl.point.length = layout.keccakLogSteps + 6)
    (hhold : StackClaim.Holds layout.stackLog
      (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x, cl.value) q) :
    KeccakGkr.colTrue layout.keccakLogSteps (qkCol layout q) cl := by
  have hcl := circuitLayout_valid hval hlay
  have hpt' : cl.point.length = layout.keccak.variableCount := by rw [hcl.2.1]; exact hpt
  rw [stackClaim_placement_iff hcl.1 hpt'] at hhold
  refine ⟨hcol, hpt, ?_⟩
  rw [← hhold, hcl.2.1]
  rfl

open Classical in
/-- Specification of `verifyKeccak` inside `Verifier.keccakPhase`, at `L₀ = 1`. -/
noncomputable def circuitKeccakGkrSpec {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (S : Set (Column layout.stackLog)) (hcard : S.ncard ≤ 1)
    {ε T : ℝ≥0∞} (hε : εmsg ≤ ε) (hT : T ≤ ε)
    (point : List E) (evaluations : List (List E)) :
    Spec (verifyKeccak (c'.tables.getD c'.keccakTable default).logHeight
        (point.take (c'.tables.getD c'.keccakTable default).logHeight)
        (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
          (evaluations.getD c'.keccakTable [])))
      (TablePhasePost c' layout S (point, evaluations))
      (KeccakGkrPost c' layout S point evaluations) ε
      (((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 6) T :=
  haveI := finite_column layout.stackLog
  have hcl := circuitLayout_valid hval hlay
  have h9 := keccakLogSteps_ge_nine hval hlay
  have hP : layout.keccakLogSteps - 4 + 4 = layout.keccakLogSteps := by omega
  have hlog : (c'.tables.getD c'.keccakTable default).logHeight = layout.keccakLogSteps - 4 + 4 := by
    rw [← hcl.2.2.1, hP]
  let inst := point.take (layout.keccakLogSteps - 4 + 4)
  let output := Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
    (evaluations.getD c'.keccakTable [])
  let R : Column layout.stackLog → Prop := fun q ↦
    ∀ cl ∈ Verifier.columnClaims c' layout point evaluations, StackClaim.Holds layout.stackLog cl q
  if hi : inst.length = layout.keccakLogSteps - 4 + 4 then
    have ho : output.length = 25 := by simp [output, Verifier.outputLanes]
    have h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits - 1) *
        (((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 46) ≤ ε :=
      le_trans (by
        rw [KeccakGkr.grindingBits_product, mul_errE_one]
        exact discount_le 3 46 (by norm_num)) hε
    have h3 : ((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 3 ≤ ε :=
      le_trans (le_εmsg (mul_errE_one 3) (by norm_num)) hε
    Spec.congr (by rw [hlog]) <|
      (Spec.retInv
        ((KeccakGkr.gkrSpec (C := fun _ ↦ S) (fun _ _ _ ↦ rfl) (L₀ := 1) (fun _ ↦ hcard)
            R (qkCol layout) (layout.keccakLogSteps - 4) hi ho hT h46 h3).mono
          (Pre' := TablePhasePost c' layout S (point, evaluations))
          (fun _ hp q hq ⟨hout, hmid, hR⟩ ↦ by
            dsimp only [inst, output] at hout hmid
            rw [hP] at hout hmid
            exact hp.2.2.2 q hq ⟨hR, hout, hmid⟩)
          (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
        (fun r ↦ r.1.length = 1 ∧
          (∀ cl ∈ r.1, cl.column = qkeccak ∧ cl.point.length = inst.length + 6) ∧
          r.2.1.length = inst.length + 6 ∧ r.2.2.length = 64)
        (fun l r hl ↦ ⟨retOK_verifyKeccak_len _ _ _ l r hl,
          retOK_verifyKeccak _ _ _ l r hl,
          retOK_verifyKeccak_point _ _ _ (by omega) hi l r hl⟩)).mono
        (fun _ h ↦ h)
        (fun r _ ⟨hpost, hlen1, hsh, hpl, hsl⟩ ↦ by
          rw [hi, hP] at hsh hpl
          refine ⟨hlen1, hpl, hsl, fun cl hcl' ↦ (hsh cl hcl').2, fun q hq ⟨hcalls, hslice⟩ ↦ ?_⟩
          refine hpost q hq ⟨fun cl hcl' ↦ ?_, ?_, fun cl hcl' ↦ hcalls cl (List.mem_append_left _ hcl')⟩
          · rw [hP]
            have hmem : (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x, cl.value) ∈
                Verifier.columnClaims c' layout point evaluations ++
                  r.1.map (fun cl ↦ (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x,
                    cl.value)) :=
              List.mem_append_right _ (List.mem_map_of_mem hcl')
            exact keccak_colTrue_of_stackClaim hval hlay q cl (hsh cl hcl').1 (hsh cl hcl').2
              (hcalls _ hmem)
          · rw [hP]
            exact ⟨hpl, hsl, fun i hi' ↦ (hslice ⟨i, hi'⟩).symm⟩)
        le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hi (by
    rw [List.length_take_of_le]
    rw [hp.1, hP]
    exact (keccakLogSteps_le_tauMax hval hlay).1)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Step 4b: Ring switching with parameterized grinding bits -/

theorem ringSwitchWith_eq (bits : ℕ) (point s : List E) :
    Verifier.ringSwitchWith bits point s =
      (VerifierProgram.grindProofOfWork bits).bind fun _ ↦
        (VerifierProgram.sampleChallenges 16).bind fun ch ↦
          VerifierProgram.ret (Ring.ringTarget s (ch.take 8) (ch.drop 8),
            fun r' ↦ Verifier.ringWeight point r' (Ring.ringCoefficients (ch.take 8) (ch.drop 8))) := by
  rw [Verifier.ringSwitchWith, ← verifier_ringTarget, ← verifier_ringCoefficients]
  rfl

/-- Parameterized ring-switching specification (`bits > 0`). -/
noncomputable def ringSwitchWithSpec {β : Type} (S : Set β) (G : β → Prop)
    (z : β → Fin 64 → E) (sv : Fin 64 → E) (RC : E × (List E → E) → β → Prop)
    {bits : ℕ} (hbits : 0 < bits) {point : List E} (hRC : RingClaimBad z sv RC point)
    (hS : S.Finite) {L₀ : ℕ} (hL : S.ncard ≤ L₀)
    {εmax T : ℝ≥0∞} (he : (L₀ : ℝ≥0∞) * (2 / Fintype.card E) < 1)
    (hε : (2 : ℝ≥0∞)⁻¹ ^ bits * (L₀ * (2 / Fintype.card E) + T) ≤ εmax) :
    Spec (Verifier.ringSwitchWith bits point (List.ofFn sv))
      (RingPre S G z sv) (RingPost S G RC) εmax 0 T :=
  Spec.congr (ringSwitchWith_eq bits point (List.ofFn sv)).symm <|
    (Spec.grindPos (Post := fun _ h ↦ RingPre S G z sv h) (Nat.ne_of_gt hbits) (fun _ h ↦ h) hε).bind
      fun _ ↦ Spec.ofNoMove (((samplesOnly_sampleN 16).bind fun _ ↦ SamplesOnly.ret _).noMove) he
        fun h₀ hpre ↦ escRet_ring_le S G z sv RC hRC hS hL h₀ hpre

/-- The ring claim on a circuit layout's `q_keccak` placement. -/
def circuitRingClaim (layout : Verifier.CircuitLayout) (r : E × (List E → E)) : StackClaim :=
  (fun x ↦ layout.keccak.eqAbove x * r.2 (x.take layout.keccak.variableCount), r.1)

/-- Pairing the circuit ring claim with a stack gives `Σ_i x^i Φ(ẑ_i(point))`. -/
theorem pair_circuitRingClaim {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (q : Column layout.stackLog) {pt : List E} (hpt : pt.length = layout.keccakLogSteps + 6)
    (f g : Fin 8 → E) (target : E) :
    ∑ x : Fin (2 ^ layout.stackLog),
        (circuitRingClaim layout (target, fun rPrime ↦
          ringWeight pt rPrime (Ring.ringCoefficients (List.ofFn f) (List.ofFn g)))).1
          (boolPoint layout.stackLog x) * ofK (q.values.getD x 0) =
      ∑ i : Fin 64, ringW i * frobPhi 8 f g (sliceExt layout.keccakLogSteps (qkCol layout q) pt i) := by
  have hcl := circuitLayout_valid hval hlay
  have hpl : layout.keccak = { variableCount := layout.keccakLogSteps + 6, index := layout.keccak.index } := by
    cases hk : layout.keccak with
    | mk vc idx =>
      have hv := hcl.2.1
      rw [hk] at hv
      simpa using hv
  have hal : 2 ^ (layout.keccakLogSteps + 6) ∣ layout.keccak.index := by
    have := hcl.1.aligned; rwa [hcl.2.1] at this
  have hfit : layout.keccak.index + 2 ^ (layout.keccakLogSteps + 6) ≤ 2 ^ layout.stackLog := by
    have := hcl.1.fits; rwa [hcl.2.1] at this
  simp only [circuitRingClaim, hcl.2.1, ringWeight_eq_sum, Ring.length_ringCoefficients,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ k ∈ Finset.range 64,
      ∑ x : Fin (2 ^ layout.stackLog), layout.keccak.eqAbove (boolPoint layout.stackLog x) *
          ((Ring.ringCoefficients (List.ofFn f) (List.ofFn g)).getD k 0 *
            eqEval (pt.map (· ^ 2 ^ k)) ((boolPoint layout.stackLog x).take (layout.keccakLogSteps + 6))) *
          ofK (q.values.getD x 0) =
        (Ring.ringCoefficients (List.ofFn f) (List.ofFn g)).getD k 0 *
          ∑ i : Fin 64, ringW i * sliceExt layout.keccakLogSteps (qkCol layout q) pt i ^ 2 ^ k := by
    intro k _
    have hqk : qkAt layout.keccak.index q = qkCol layout q := by
      funext n; rfl
    rw [← colExt_frob, colExt, ← hqk,
      ← sum_placed hal hfit _ (by rw [List.length_map, hpt]) q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← hpl]
    ring
  rw [Finset.sum_congr rfl e]
  simp only [frobPhi_eq_idxSum, idxSum_eq_sum_range, Ring.length_ringCoefficients, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem ringClaimBad_circuitStack {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    {pt : List E} (hpt : pt.length = layout.keccakLogSteps + 6) (sv : Fin 64 → E) :
    RingClaimBad (fun q : Column layout.stackLog ↦ fun i ↦ sliceExt layout.keccakLogSteps (qkCol layout q) pt i)
      sv (fun r q ↦ StackClaim.Holds layout.stackLog (circuitRingClaim layout r) q) pt := by
  intro q ch hch hq
  rw [ringBad_iff hch]
  have hq' := hq
  simp only [Front.ringResult, take_eq_ofFn_fOf hch, drop_eq_ofFn_gOf hch] at hq'
  unfold StackClaim.Holds at hq'
  rw [pair_circuitRingClaim hval hlay q hpt _ _ _] at hq'
  exact hq'.symm

section RingMoves
attribute [local irreducible] Moves

theorem moves_ringSwitchWith {g : ℕ → Prop} {bits : ℕ} (hb : bits ≠ 0 → g bits)
    (point s : List E) :
    Moves g False (fun _ ↦ True) (fun _ ↦ False) (Verifier.ringSwitchWith bits point s) := by
  rw [ringSwitchWith_eq]
  refine Moves.bind (Moves.grindP hb) (fun _ _ ↦ Moves.bind (Moves.sampleN 16)
    (fun _ _ ↦ Moves.ret trivial) fun _ _ (h : False) ↦ h.elim) ?_
  intro _ _ _
  exact Moves.startsSample_sampleChallenges (by decide) _

theorem ringSwitchWith_multilinear (layout : Verifier.CircuitLayout) (bits : ℕ)
    (point sv : List E) :
    ∀ l y, (Verifier.ringSwitchWith bits point sv).after l = some (.ret y) →
      IsMultilinearFn layout.stackLog (circuitRingClaim layout y).1 := by
  have hm : Moves (fun _ ↦ True) False
      (fun y : E × (List E → E) ↦ ∃ cs, y.2 = fun r ↦ ringWeight point r cs)
      (fun _ ↦ False) (Verifier.ringSwitchWith bits point sv) := by
    rw [ringSwitchWith_eq]
    exact Moves.bind (Moves.grindP fun _ ↦ trivial)
      (fun _ _ ↦ Moves.bind (Moves.sampleN 16) (fun _ _ ↦ Moves.ret ⟨_, rfl⟩)
        fun _ _ (h : False) ↦ h.elim)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _
  intro l y hl
  obtain ⟨cs, hcs⟩ : ∃ cs, y.2 = fun r ↦ ringWeight point r cs := by
    have := hm.after hl
    unfold Moves at this
    exact this
  obtain ⟨t, w⟩ := y
  simp only at hcs
  subst hcs
  exact isMultilinearFn_ringWeight layout.stackLog layout.keccak point cs

end RingMoves

/-! ## Step 5: Ghost stacked opening with parameterized batch grinding -/

/-- Ghost version of `Verifier.verifyStackedOpeningWith`, returning the WHIR trace. -/
def verifyStackedOpeningWithG (bits stackLog logInvRate : ℕ) (claims : List StackClaim) :
    VerifierProgram WhirTrace :=
  (VerifierProgram.require
    (claims.length ≤ Verifier.maxBatchedClaims ∧ Verifier.batchGrindingBitsFor claims.length ≤ bits)).bind
    fun _ ↦ VerifierProgram.sampleChallenge.bind fun c ↦
      verifyWhirG stackLog logInvRate (dot (powers c claims.length) (claims.map (·.2)))
        fun point ↦ dot (powers c claims.length) (claims.map fun cl ↦ cl.1 point)

theorem verifyStackedOpeningWithG_unit (bits stackLog logInvRate : ℕ) (claims : List StackClaim) :
    (verifyStackedOpeningWithG bits stackLog logInvRate claims).bind (fun _ ↦ VerifierProgram.ret ()) =
      Verifier.verifyStackedOpeningWith bits stackLog logInvRate claims := by
  unfold verifyStackedOpeningWithG Verifier.verifyStackedOpeningWith
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦
    congrArg (VerifierProgram.bind _) (funext fun c ↦ ?_))
  exact verifyWhirG_unit _ _ _ _

open Classical in
/-- **Deployed stacked opening for arbitrary claim counts**: mirrors `Whir.Sound.stackedSpec` and
`Whir.Params.deployedStackedSpec` for `verifyStackedOpeningWithG`. -/
noncomputable def deployedStackedWithSpec {μ R : ℕ} (hadm : Whir.Admissible μ R) (bits : ℕ)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1)
    (Bad : Column μ → Prop) {ε : ℝ≥0∞} (hε : εmsg ≤ ε) :
    Spec (verifyStackedOpeningWithG bits μ R claims)
      (fun h ↦ StackedPre μ R (thr0Of μ R) claims Bad (commits h))
      (fun tr h ↦ traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr (commits h)) ε
      (eBatch claims.length (listMax₀ μ R)) 0 :=
  match hc : Whir.ladder μ R with
  | some (level :: rest) =>
    have F : Level0Facts μ R level rest := by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible hadm)
      have heq := F.hc
      rw [hc, Option.some.injEq, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact F
    have hℓ₀ : (codesOf μ R 0).ℓ = laneBits := by rw [← F.hA.head.1, F.hℓ]
    let Pre := fun h ↦ StackedPre μ R ((codesOf μ R 0).thr 0) claims Bad (commits h)
    let wρ := fun ρ : E ↦ fun point ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 point)
    let tρ := fun ρ : E ↦ dot (powers ρ claims.length) (claims.map (·.2))
    let S0 : Spec VerifierProgram.sampleChallenge Pre
        (fun ρ h ↦ WhirPre μ R (codesOf μ R 0) (wρ ρ) (tρ ρ) Bad (commits h))
        εmsg (eBatch claims.length (listMax₀ μ R) + 0) 0 :=
      Spec.sampleE (eBatch claims.length (listMax₀ μ R)) fun h₀ hp ↦ by
        have hfin : (Candidates μ R ((codesOf μ R 0).thr 0) (wordOf (commits h₀) 0)).Finite :=
          F.hthr₀ ▸ (candidates_facts hadm _).1
        have hL₀ : (Candidates μ R ((codesOf μ R 0).thr 0) (wordOf (commits h₀) 0)).ncard ≤
            listMax₀ μ R :=
          F.hthr₀ ▸ (candidates_facts hadm _).2
        have hfinB : {q ∈ Candidates μ R ((codesOf μ R 0).thr 0) (wordOf (commits h₀) 0) | Bad q}.Finite :=
          hfin.subset fun q hq ↦ hq.1
        rw [eBatch, ENNReal.div_eq_inv_mul]
        refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((Finset.card_le_card fun ρ hρ ↦ ?_).trans
          ((card_batch_bad_le claims _ hfinB (by intro q hq; exact hp.2 q hq.1 hq.2)).trans ?_)))
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, commits_sample] at hρ ⊢
          by_contra hno
          exact hρ ⟨shapeOK_of_shapeOK₀ F.hκ₀ F.hR₀ hℓ₀ hp.1, hp.1.1,
            fun q hq hb hh ↦ hno ⟨q, ⟨hq, hb⟩, hh⟩⟩
        · rw [mul_comm]
          exact Nat.mul_le_mul_left _
            ((Set.ncard_le_ncard (by intro q hq; exact hq.1) hfin).trans hL₀)
    let F0 : ∀ ρ, Spec (verifyWhirG μ R (tρ ρ) (wρ ρ))
        (fun h ↦ WhirPre μ R (codesOf μ R 0) (wρ ρ) (tρ ρ) Bad (commits h))
        (fun tr h ↦ traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr (commits h)) εmsg 0 0 :=
      fun ρ ↦ whirSpec (codes := codesOf μ R) F.hc F.hℓ F.hμ F.hκ₀ F.hR₀ F.hthr
        (isMultiaffine_batched claims hcl ρ) (deployedBounds (shapeOK_of_admissible hadm)) F.hA Bad
    let S1 := Spec.bind S0 F0
    let S2 : Spec (VerifierProgram.require
          (claims.length ≤ Verifier.maxBatchedClaims ∧ Verifier.batchGrindingBitsFor claims.length ≤ bits))
        Pre (fun _ ↦ Pre) εmsg
        (eBatch claims.length (listMax₀ μ R) + 0) (eBatch claims.length (listMax₀ μ R) + 0) :=
      Spec.require fun _ hp _ ↦ hp
    Spec.congr (show ((VerifierProgram.require
          (claims.length ≤ Verifier.maxBatchedClaims ∧ Verifier.batchGrindingBitsFor claims.length ≤ bits)).bind
          fun _ ↦ VerifierProgram.sampleChallenge.bind fun c ↦ verifyWhirG μ R (tρ c) (wρ c)) =
        verifyStackedOpeningWithG bits μ R claims from rfl) <|
      (Spec.bind S2 fun _ ↦ S1).mono
        (Pre' := fun h ↦ StackedPre μ R (thr0Of μ R) claims Bad (commits h))
        (L' := eBatch claims.length (listMax₀ μ R))
        (fun _ hp ↦ by show StackedPre μ R ((codesOf μ R 0).thr 0) claims Bad _; rw [F.hthr₀]; exact hp)
        (fun _ _ h ↦ h) hε (by simp) le_rfl
  | some [] => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible hadm)
      have h' := F.hc; rw [hc] at h'; simp at h')
  | none => False.elim (by
      obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible hadm)
      have h' := F.hc; rw [hc] at h'; simp at h')

/-! ## Prover moves of the leanCircuit verifier -/

section Moves

attribute [local irreducible] Moves

theorem moves_busPhase (c' : Verifier.Circuit) (pi : Digest256) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (Verifier.busPhase c' pi) := by
  unfold Verifier.busPhase
  refine Moves.seq' (Moves.require _) fun _ hlt ↦ ?_
  refine Moves.seq (Moves.grindP fun _ ↦ by
      have : busGrindingBits (Verifier.busDepth c') ≤ 64 := by
        unfold busGrindingBits grindingBits securityBits
        have hlog : Nat.log2 (2 ^ Verifier.busDepth c' - 1) ≤ Verifier.busDepth c' := by
          cases hd : Verifier.busDepth c' with
          | zero => simp
          | succ k =>
            have : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by have := Nat.two_pow_pos (k + 1); omega
            exact (Nat.log2_lt (by have := Nat.two_pow_pos (k + 1); omega)).mpr this |>.le
        split_ifs <;> omega
      exact this)
    (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦
      Moves.seq' Moves.sampleE fun _ _ ↦
        Moves.seq' (moves_verifyGkrGrandProducts_le (by decide) _) fun r _ ↦ by
          obtain ⟨cnt, zeta, vals⟩ := r
          exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by decide) _

private theorem mapM_cons_vp' {α β : Type} (f : α → VerifierProgram β) (a : α) (as : List α) :
    (a :: as).mapM f = (f a).bind fun b ↦ (as.mapM f).bind fun bs ↦ VerifierProgram.ret (b :: bs) := by
  have hloop : ∀ (l : List α) (acc : List β),
      List.mapM.loop f l acc =
        (List.mapM.loop f l []).bind fun bs ↦ VerifierProgram.ret (acc.reverse ++ bs) := by
    intro l
    induction l with
    | nil => intro acc; simp [List.mapM.loop, Pure.pure, VerifierProgram.ret_bind]
    | cons x xs ih =>
      intro acc
      simp only [List.mapM.loop, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
      refine congrArg (VerifierProgram.bind (f x)) (funext fun b ↦ ?_)
      rw [ih (b :: acc), ih [b]]
      simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind, List.reverse_cons,
        List.append_assoc, List.reverse_nil, List.nil_append, List.singleton_append]
  change List.mapM.loop f (a :: as) [] = _
  simp only [List.mapM.loop, VerifierProgram.bind_eq]
  refine congrArg (VerifierProgram.bind (f a)) (funext fun b ↦ ?_)
  rw [hloop as [b]]
  simp [List.mapM]

theorem moves_readTables : ∀ (ts : List Verifier.Table),
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False)
      (ts.mapM fun table ↦ VerifierProgram.readScalars table.width)
  | [] => Moves.pure trivial
  | t :: ts => by
    rw [mapM_cons_vp']
    exact Moves.bind (Moves.readN t.width)
      (fun _ _ ↦ Moves.bind (moves_readTables ts) (fun _ _ ↦ Moves.ret trivial)
        fun _ _ (h : False) ↦ h.elim)
      fun _ _ (h : False) ↦ h.elim

theorem moves_tablePhase {c' : Verifier.Circuit} (hn : nConstraints c' ≤ 2 ^ 66)
    (bus : Verifier.BusResult) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (Verifier.tablePhase c' bus) := by
  rw [tablePhase_eq]
  refine Moves.bind (Moves.grindP fun _ ↦ grindingBits_le_sixtyFour (by dsimp only [nPowers]; omega))
    (fun _ _ ↦ Moves.bind Moves.sampleE (fun _ _ ↦
      Moves.bind (moves_sumcheck (by decide) _ _) (fun sc _ ↦
        Moves.bind (moves_readTables c'.tables) (fun _ _ ↦
          Moves.bind (Moves.require _) (fun _ _ ↦
            Moves.bind (Moves.require _) (fun _ _ ↦ Moves.ret trivial)
              fun _ _ (h : False) ↦ h.elim)
          fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
      fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

theorem moves_keccakPhase {c' : Verifier.Circuit} {layout : Verifier.CircuitLayout}
    (hb : Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout) ≤ 64)
    (point : List E) (evaluations : List (List E)) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False)
      (Verifier.keccakPhase c' layout point evaluations) := by
  unfold Verifier.keccakPhase
  refine Moves.seq' (moves_verifyKeccak _ _ _) fun r _ ↦ ?_
  obtain ⟨outputs, inputPoint, slices⟩ := r
  refine Moves.seq' (moves_ringSwitchWith (g := G64) (fun _ ↦ hb) inputPoint slices) fun r' _ ↦ ?_
  obtain ⟨target, weight⟩ := r'
  exact Moves.pure trivial

theorem moves_verifyStackedOpeningWith (bits stackLog logInvRate : ℕ) (claims : List StackClaim) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False)
      (Verifier.verifyStackedOpeningWith bits stackLog logInvRate claims) := by
  unfold Verifier.verifyStackedOpeningWith
  exact Moves.seq' ((Moves.require _).mono (fun _ h ↦ h) False.elim (fun _ _ ↦ trivial)
    (fun _ h ↦ h)) fun _ _ ↦
      Moves.seq' Moves.sampleE fun _ _ ↦ moves_verifyWhir_le (by decide) _ _ _ _

theorem moves_commitPhase {layout : Verifier.CircuitLayout} (h0 : layout.stackLog ≠ 0) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (Verifier.commitPhase layout) := by
  unfold Verifier.commitPhase
  refine Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (Moves.require _) fun _ _ ↦
      Moves.seq' (Moves.require _) fun _ _ ↦
        Moves.seq' (moves_commitStack_le _ _) fun _ _ ↦
          Moves.seq' (Moves.lift (moves_readOod_le (by decide) h0)) fun _ _ ↦ Moves.pure trivial

theorem moves_circuitVerifierProgram {c' : Verifier.Circuit}
    (hn : nConstraints c' ≤ 2 ^ 66)
    (hbat : ∀ layout, Verifier.CircuitLayout.new c' = some layout →
      Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout) ≤ 64)
    (pi : Digest256) :
    Moves G64 True (fun _ ↦ True) (fun _ ↦ False) (Verifier.circuitVerifierProgram c' pi) := by
  unfold Verifier.circuitVerifierProgram
  refine Moves.seq' ((Moves.require _).lift) fun _ hval ↦ ?_
  refine Moves.seq' ((Moves.liftOption _).lift) fun layout hlay ↦ ?_
  have hcl := circuitLayout_valid hval hlay
  have h0 : layout.stackLog ≠ 0 := by
    have := hcl.2.2.2.1; simp only [Whir.minLogStack] at this; omega
  refine Moves.seq' (moves_commitPhase h0) fun r _ ↦ ?_
  obtain ⟨logInvRate, ood⟩ := r
  refine Moves.seq' (moves_busPhase c' pi).lift fun bus _ ↦ ?_
  refine Moves.seq' (moves_tablePhase hn bus).lift fun r2 _ ↦ ?_
  obtain ⟨point, evaluations⟩ := r2
  refine Moves.seq' (moves_keccakPhase (hbat layout hlay) point evaluations).lift fun r3 _ ↦ ?_
  obtain ⟨ringClaim, outputClaims⟩ := r3
  refine Moves.seq' (moves_verifyStackedOpeningWith _ _ _ _) fun _ _ ↦ Moves.pure trivial

theorem grindThenSample_circuitVerifierProgram (c' : Verifier.Circuit) (pi : Digest256) :
    GrindThenSample (Verifier.circuitVerifierProgram c' pi) := by
  have hm : Moves (fun _ ↦ True) True (fun _ ↦ True) (fun _ ↦ False)
      (Verifier.circuitVerifierProgram c' pi) := by
    unfold Verifier.circuitVerifierProgram
    refine Moves.seq' (Moves.require (g := fun _ ↦ True) (c := True) _) fun _ hval ↦ ?_
    refine Moves.seq' (Moves.liftOption (g := fun _ ↦ True) (c := True) _) fun layout hlay ↦ ?_
    have hcl := circuitLayout_valid hval hlay
    have h0 : layout.stackLog ≠ 0 := by
      have := hcl.2.2.2.1; simp only [Whir.minLogStack] at this; omega
    refine Moves.seq' ((moves_commitPhase h0).mono (fun _ _ ↦ trivial) id (fun _ h ↦ h)
        (fun _ h ↦ h)) fun r _ ↦ ?_
    obtain ⟨logInvRate, ood⟩ := r
    refine Moves.seq' ((moves_busPhase c' pi).mono (fun _ _ ↦ trivial) False.elim (fun _ h ↦ h)
        (fun _ h ↦ h)) fun bus _ ↦ ?_
    have htab : Moves (fun _ ↦ True) True (fun _ ↦ True) (fun _ ↦ False)
        (Verifier.tablePhase c' bus) := by
      rw [tablePhase_eq]
      refine Moves.bind (Moves.grindP fun _ ↦ trivial)
        (fun _ _ ↦ Moves.bind Moves.sampleE (fun _ _ ↦
          Moves.bind ((moves_sumcheck (by decide) _ _).mono (fun _ _ ↦ trivial) False.elim
              (fun _ h ↦ h) (fun _ h ↦ h)) (fun sc _ ↦
            Moves.bind ((moves_readTables c'.tables).mono (fun _ _ ↦ trivial) False.elim
                (fun _ h ↦ h) (fun _ h ↦ h)) (fun _ _ ↦
              Moves.bind (Moves.require _) (fun _ _ ↦
                Moves.bind (Moves.require _) (fun _ _ ↦ Moves.ret trivial)
                  fun _ _ (h : False) ↦ h.elim)
              fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
          fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
        fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
    refine Moves.seq' htab fun r2 _ ↦ ?_
    obtain ⟨point, evaluations⟩ := r2
    have hkec : Moves (fun _ ↦ True) True (fun _ ↦ True) (fun _ ↦ False)
        (Verifier.keccakPhase c' layout point evaluations) := by
      unfold Verifier.keccakPhase
      refine Moves.seq' ((moves_verifyKeccak _ _ _).mono (fun _ _ ↦ trivial) False.elim
          (fun _ h ↦ h) (fun _ h ↦ h)) fun r _ ↦ ?_
      obtain ⟨outputs, inputPoint, slices⟩ := r
      refine Moves.seq' ((moves_ringSwitchWith (g := fun _ ↦ True) (fun _ ↦ trivial)
          inputPoint slices).mono (fun _ _ ↦ trivial) False.elim (fun _ h ↦ h)
          (fun _ h ↦ h)) fun r' _ ↦ ?_
      obtain ⟨target, weight⟩ := r'
      exact Moves.pure trivial
    refine Moves.seq' hkec fun r3 _ ↦ ?_
    obtain ⟨ringClaim, outputClaims⟩ := r3
    refine Moves.seq' ((moves_verifyStackedOpeningWith _ _ _ _).mono (fun _ _ ↦ trivial) id
        (fun _ h ↦ h) (fun _ h ↦ h)) fun _ _ ↦ Moves.pure trivial
  exact hm.grindThenSample

end Moves

/-! ## Per-group message error -/

/-- The per-group message error bound for circuit `c'`: `2^-125` for every circuit with
`nConstraints c' ∉ {5, 6}` (including all deployed circuits), and at most `2^-124` for every
circuit. -/
noncomputable def circuitMsgErr (c' : Verifier.Circuit) : ℝ≥0∞ :=
  max εmsg (interpLead 1 2 (tableLead c'))

theorem εmsg_le_circuitMsgErr (c' : Verifier.Circuit) : εmsg ≤ circuitMsgErr c' :=
  le_max_left _ _

theorem tableLead_interp_le_circuitMsgErr (c' : Verifier.Circuit) :
    interpLead 1 2 (tableLead c') ≤ circuitMsgErr c' :=
  le_max_right _ _

theorem interpLead_tableLead_eq (c' : Verifier.Circuit) :
    interpLead 1 2 (tableLead c') =
      if grindingBits (nPowers c' - 1) = 0 then
        ((nConstraints c' + 4 : ℕ) : ℝ≥0∞) / Fintype.card E
      else ((2 : ℕ) : ℝ≥0∞) / Fintype.card E := by
  have h1 : interpLead 1 2 (tableLead c') = ((2 : ℕ) : ℝ≥0∞) / Fintype.card E + tableLead c' := by
    show unitError 1 + (unitError 1 + tableLead c') = _
    rw [unitError_one, ← add_assoc, div_E_add_div_E]
  rw [h1]
  unfold tableLead xiError nPowers
  split_ifs
  · rw [ENNReal.div_add_div_same]
    congr 1
    have : (2 : ℕ) + (nConstraints c' + 3 - 1) = nConstraints c' + 4 := by omega
    exact_mod_cast this
  · rw [add_zero]

private theorem grindingBits_eq_zero_iff (n : ℕ) : grindingBits n = 0 ↔ n ≤ 8 := by
  unfold grindingBits securityBits
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hge : 9 ≤ n := hgt
    have hnot : ¬ n ≤ 1 := by omega
    simp only [hnot, ↓reduceIte] at h
    have hlog : 3 ≤ Nat.log2 (n - 1) := by
      rw [Nat.le_log2 (by omega)]
      omega
    omega
  · intro hle
    interval_cases n <;> decide

theorem circuitMsgErr_eq_εmsg {c' : Verifier.Circuit}
    (h : nConstraints c' ≠ 5 ∧ nConstraints c' ≠ 6) :
    circuitMsgErr c' = εmsg := by
  unfold circuitMsgErr
  apply max_eq_left
  rw [interpLead_tableLead_eq]
  split_ifs with hg
  · have hle : nConstraints c' + 2 ≤ 8 := by
      have := (grindingBits_eq_zero_iff (nPowers c' - 1)).mp hg
      dsimp only [nPowers] at this; omega
    exact le_εmsg rfl (by omega)
  · exact le_εmsg rfl (by norm_num)

theorem circuitMsgErr_le_124 (c' : Verifier.Circuit) :
    circuitMsgErr c' ≤ (2 : ℝ≥0∞)⁻¹ ^ 124 := by
  unfold circuitMsgErr
  refine max_le ?_ ?_
  · unfold εmsg securityBits
    exact Common.inv_two_pow_le_of_le (by norm_num)
  · rw [interpLead_tableLead_eq]
    split_ifs with hg
    · have hle : nConstraints c' + 2 ≤ 8 := by
        have := (grindingBits_eq_zero_iff (nPowers c' - 1)).mp hg
        dsimp only [nPowers] at this; omega
      rw [LeanVM.Protocol.card_E, Nat.cast_pow, Nat.cast_ofNat]
      calc ((nConstraints c' + 4 : ℕ) : ℝ≥0∞) / 2 ^ 128
          ≤ ((16 : ℕ) : ℝ≥0∞) / 2 ^ 128 := by gcongr; exact_mod_cast (by omega : nConstraints c' + 4 ≤ 16)
        _ = (2 : ℝ≥0∞)⁻¹ ^ 124 := by
            rw [show ((16 : ℕ) : ℝ≥0∞) = 2 ^ 4 by norm_num,
              show (2 : ℝ≥0∞) ^ 128 = 2 ^ 4 * 2 ^ 124 by rw [← pow_add],
              ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp),
              mul_comm ((2 : ℝ≥0∞) ^ 4)⁻¹, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
              mul_one, ENNReal.inv_pow]
    · exact le_trans (le_εmsg rfl (by norm_num))
        (by unfold εmsg securityBits; exact Common.inv_two_pow_le_of_le (by norm_num))

/-! ## Whole-verifier assembly -/

section Assembly

attribute [local irreducible] Moves

variable (c' : Verifier.Circuit) (pi : Digest256)

/-- Bad stacks: those that do not satisfy `CircuitStackGood`. -/
def circuitBad (layout : Verifier.CircuitLayout) (q : Column layout.stackLog) : Prop :=
  ¬ CircuitStackGood c' pi layout q

/-- Doom created by the stack commitment: level-0 shape and a first committed word. -/
def CircuitRootDoom (layout : Verifier.CircuitLayout) (ρ : ℕ)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ShapeOK₀ layout.stackLog ρ cs ∧ ∃ W, firstWordC cs = some W

/-- Invariant carried past OOD: first committed word and level-0 shape. -/
def CircuitWordShape (layout : Verifier.CircuitLayout) (ρ : ℕ) (W : Word) (h : List Ev) : Prop :=
  firstWordC (commits h) = some W ∧ ShapeOK₀ layout.stackLog ρ (commits h)

/-- Candidates at level 0's threshold. -/
abbrev circuitCands₀ (layout : Verifier.CircuitLayout) (ρ : ℕ) (W : Word) :
    Set (Column layout.stackLog) :=
  Candidates layout.stackLog ρ (thr0Of layout.stackLog ρ) W

/-- The bad candidate left by OOD. -/
abbrev circuitLeftBad (layout : Verifier.CircuitLayout) (ρ : ℕ) (W : Word)
    (z : List E) (y : E) : Set (Column layout.stackLog) :=
  oodCands (circuitCands₀ layout ρ W) z y ∩ {q | circuitBad c' pi layout q}

theorem circuitLeftBad_finite {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hadm : Whir.Admissible layout.stackLog ρ) (W : Word) (z : List E) (y : E) :
    (circuitLeftBad c' pi layout ρ W z y).Finite :=
  (((candidates_facts hadm W).1).subset (oodCands_subset _ z y)).subset Set.inter_subset_left

theorem circuitLeftBad_ncard_le {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hadm : Whir.Admissible layout.stackLog ρ) (W : Word) (z : List E) (y : E) :
    (circuitLeftBad c' pi layout ρ W z y).ncard ≤ 1 :=
  (Set.ncard_le_ncard Set.inter_subset_left
    (((candidates_facts hadm W).1).subset (oodCands_subset _ z y))).trans (oodCands_ncard_le _ z y)

/-- Good WHIR trace from `circuitBad`. -/
abbrev circuitGoodTr (layout : Verifier.CircuitLayout) (ρ : ℕ)
    (tr : WhirTrace) (h : List Ev) : Prop :=
  traceGood (codesOf layout.stackLog ρ) 0 (lvl0Pred layout.stackLog (circuitBad c' pi layout)) tr
    (commits h)

/-- The ghost body after `commitPhase`'s rate check (from `commitStack` through stacked opening). -/
def circuitBodyG (layout : Verifier.CircuitLayout) (ρ : ℕ) : VerifierProgram WhirTrace :=
  (commitStack layout.stackLog ρ).bind fun _ ↦
    (readOod layout.stackLog).bind fun ood ↦
      (Verifier.busPhase c' pi).bind fun bus ↦
        (Verifier.tablePhase c' bus).bind fun r1 ↦
          (Verifier.keccakPhase c' layout r1.1 r1.2).bind fun r2 ↦
            verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
              layout.stackLog ρ
              (r2.1 :: Verifier.columnClaims c' layout r1.1 r1.2 ++ r2.2 ++ [ood])

/-- The ghost version of `circuitVerifierProgram`, returning `(true, layout, ρ, tr)`. -/
def circuitProgramG :
    VerifierProgram (Bool × (Verifier.CircuitLayout × ℕ × WhirTrace)) :=
  (VerifierProgram.require c'.validate).bind fun _ ↦
    (Verifier.liftOption (Verifier.CircuitLayout.new c')).bind fun layout ↦
      VerifierProgram.readScalar.bind fun rate ↦
        (VerifierProgram.require (rate.limb 1 = 0)).bind fun _ ↦
          (VerifierProgram.require (1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4)).bind fun _ ↦
            (circuitBodyG c' pi layout (kToNat (rate.limb 0))).bind fun tr ↦
              VerifierProgram.ret (true, (layout, kToNat (rate.limb 0), tr))

theorem circuitProgramG_eq :
    (circuitProgramG c' pi).bind (fun r ↦ VerifierProgram.ret r.1) =
      Verifier.circuitVerifierProgram c' pi := by
  unfold circuitProgramG circuitBodyG Verifier.circuitVerifierProgram Verifier.commitPhase
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun layout ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun rate ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun ood ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun bus ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun r1 ↦ ?_)
  obtain ⟨point, evaluations⟩ := r1
  refine congrArg (VerifierProgram.bind _) (funext fun r2 ↦ ?_)
  obtain ⟨ringClaim, outputClaims⟩ := r2
  dsimp only
  rw [← verifyStackedOpeningWithG_unit, VerifierProgram.bind_assoc]
  rfl

open Classical in
/-- Stacked opening part for `circuitVerifierProgram`. -/
noncomputable def circuitOpeningPart {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hlay_len : layout.placements.length = c'.tables.length)
    (hadm : Whir.Admissible layout.stackLog ρ) (W : Word) (z : List E) (y : E)
    (hsep : OodSep (circuitCands₀ layout ρ W) z)
    (point : List E) (evaluations : List (List E))
    (outputClaims : List StackClaim) (hout : outputClaims.length = 1)
    (hout_ma : ∀ cl ∈ outputClaims, IsMultiaffine layout.stackLog cl.1)
    (r : E × (List E → E)) :
    Spec (verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
        layout.stackLog ρ
        (circuitRingClaim layout r :: Verifier.columnClaims c' layout point evaluations ++
          outputClaims ++ [oodClaim z y]))
      (fun h ↦ (RingPost (circuitLeftBad c' pi layout ρ W z y)
          (fun q ↦ ∀ cl ∈ Verifier.columnClaims c' layout point evaluations ++ outputClaims,
            StackClaim.Holds layout.stackLog cl q)
          (fun r' q ↦ StackClaim.Holds layout.stackLog (circuitRingClaim layout r') q) r h ∧
          IsMultilinearFn layout.stackLog (circuitRingClaim layout r).1) ∧
        CircuitWordShape layout ρ W h)
      (circuitGoodTr c' pi layout ρ) (circuitMsgErr c')
      (eBatch (Verifier.stackedClaims layout) (listMax₀ layout.stackLog ρ)) 0 :=
  let claims := circuitRingClaim layout r :: Verifier.columnClaims c' layout point evaluations ++
    outputClaims ++ [oodClaim z y]
  have hlen : claims.length = Verifier.stackedClaims layout :=
    length_circuitClaims hlay_len _ point evaluations outputClaims hout _
  if hml : IsMultilinearFn layout.stackLog (circuitRingClaim layout r).1 then
    (deployedStackedWithSpec hadm (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
      claims
      (by
        intro cl hcl
        simp only [claims, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
          or_false] at hcl
        rcases hcl with rfl | (hcl' | hcl') | rfl
        · exact openingIface.multiaffine_of_multilinear hml
        · unfold Verifier.columnClaims at hcl'
          simp only [List.mem_flatMap, List.mem_filterMap] at hcl'
          obtain ⟨⟨table, t⟩, _, ⟨pl, j⟩, _, hsome⟩ := hcl'
          cases pl with
          | none => simp at hsome
          | some p =>
            simp only [Option.map_some, Option.some.injEq] at hsome
            subst hsome
            exact isMultiaffine_eqEval_any openingIface _ _
        · exact hout_ma cl hcl'
        · exact isMultiaffine_eqEval_any openingIface _ _)
      (circuitBad c' pi layout) (εmsg_le_circuitMsgErr c')).mono
      (fun h hp ↦ by
        obtain ⟨⟨hring, -⟩, hW, hshape⟩ := hp
        refine ⟨hshape, ?_⟩
        have hw : wordOf (commits h) 0 = W := by
          have := shape_word hshape
          rw [hW] at this
          exact (Option.some.inj this).symm
        rw [hw]
        intro q hq' hbad
        have hv := exists_violated_of_ood
          (hsep.mono (Set.inter_subset_left (t := {q | circuitBad c' pi layout q})))
          (circuitRingClaim layout r ::
            Verifier.columnClaims c' layout point evaluations ++ outputClaims)
          (fun q hq hall ↦ hring q
            ⟨mem_oodCands_of_sep hsep hq.1.1 hq.2.1, hq.1.2⟩
            ⟨fun cl hcl ↦ hall cl (List.mem_cons_of_mem _ hcl),
              hall _ List.mem_cons_self⟩) q ⟨hq', hbad⟩
        simpa only [claims, List.cons_append, List.append_assoc] using hv)
      (fun _ _ h ↦ h) le_rfl (by rw [hlen]) le_rfl
  else Spec.dead.mono (fun _ hp ↦ hml hp.1.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- Ring switching + stacked opening for a circuit. -/
noncomputable def circuitRingPart {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (hadm : Whir.Admissible layout.stackLog ρ) (W : Word) (z : List E) (y : E)
    (hsep : OodSep (circuitCands₀ layout ρ W) z)
    (point : List E) (evaluations : List (List E))
    (r : List Verifier.ColumnClaim × List E × List E) :
    Spec ((Verifier.ringSwitchWith (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
        r.2.1 r.2.2).bind fun y' ↦
          verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
            layout.stackLog ρ
            (circuitRingClaim layout y' :: Verifier.columnClaims c' layout point evaluations ++
              r.1.map (fun cl ↦ (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x,
                cl.value)) ++ [oodClaim z y]))
      (fun h ↦ KeccakGkrPost c' layout (circuitLeftBad c' pi layout ρ W z y) point evaluations r h ∧
        CircuitWordShape layout ρ W h)
      (circuitGoodTr c' pi layout ρ) (circuitMsgErr c') 0 0 :=
  let outputClaims : List StackClaim := r.1.map fun cl ↦
    (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x, cl.value)
  have hcl := circuitLayout_valid hval hlay
  if hr : r.1.length = 1 ∧ r.2.1.length = layout.keccakLogSteps + 6 ∧ r.2.2.length = 64 then
    have hsv : List.ofFn (fun i : Fin 64 ↦ r.2.2.getD i 0) = r.2.2 := by
      apply List.ext_getElem (by simp [hr.2.2])
      intro i _ h2
      rw [List.getElem_ofFn]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    have hmoves : Moves (fun _ ↦ True) False (fun _ ↦ True) (fun _ ↦ False)
        (Verifier.ringSwitchWith (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
          r.2.1 r.2.2) :=
      moves_ringSwitchWith (fun _ ↦ trivial) r.2.1 r.2.2
    (Spec.frame (Spec.retInv
      ((ringSwitchWithSpec (circuitLeftBad c' pi layout ρ W z y)
        (fun q ↦ ∀ cl ∈ Verifier.columnClaims c' layout point evaluations ++ outputClaims,
          StackClaim.Holds layout.stackLog cl q)
        (fun q i ↦ sliceExt layout.keccakLogSteps (qkCol layout q) r.2.1 i)
        (fun i ↦ r.2.2.getD i 0)
        (fun r' q ↦ StackClaim.Holds layout.stackLog (circuitRingClaim layout r') q)
        (batchGrindingBitsFor_pos _)
        (ringClaimBad_circuitStack hval hlay hr.2.1 _)
        (circuitLeftBad_finite c' pi hadm W z y)
        (circuitLeftBad_ncard_le c' pi hadm W z y)
        (by simpa using div_card_lt_one (N := 2) (by norm_num))
        (le_trans (ring_eps_with hadm le_rfl) (εmsg_le_circuitMsgErr c'))).congr (by rw [hsv]))
      _ (ringSwitchWith_multilinear layout _ r.2.1 r.2.2))
      (CircuitWordShape layout ρ W) (fun h₀ l hl hJ ↦ by
        have hc := hmoves.reach_commits hl
        exact ⟨by rw [commits_append, hc, List.append_nil]; exact hJ.1,
          by rw [commits_append, hc, List.append_nil]; exact hJ.2⟩)).mono
      (Pre' := fun h ↦ KeccakGkrPost c' layout (circuitLeftBad c' pi layout ρ W z y)
          point evaluations r h ∧ CircuitWordShape layout ρ W h)
      (fun _ hp ↦ ⟨fun q hq hG ↦ hp.1.2.2.2.2 q hq ⟨hG.1, fun i ↦ congrFun hG.2 i⟩, hp.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl |>.bind' fun y' ↦
        circuitOpeningPart c' pi hcl.2.2.2.2.2.1 hadm W z y hsep point evaluations outputClaims
          (by simp [outputClaims, hr.1])
          (fun cl hcl' ↦ by
            simp only [outputClaims, List.mem_map] at hcl'
            obtain ⟨_, _, rfl⟩ := hcl'
            exact isMultiaffine_eqEval_any openingIface _ _) y'
  else Spec.dead.mono (fun _ hp ↦ hr ⟨hp.1.1, hp.1.2.1, hp.1.2.2.1⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl

open Classical in
/-- Keccak + ring switching + stacked opening. -/
noncomputable def circuitKeccakPart {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (hadm : Whir.Admissible layout.stackLog ρ) (W : Word) (z : List E) (y : E)
    (hsep : OodSep (circuitCands₀ layout ρ W) z)
    (point : List E) (evaluations : List (List E)) :
    Spec ((Verifier.keccakPhase c' layout point evaluations).bind fun r2 ↦
        verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
          layout.stackLog ρ
          (r2.1 :: Verifier.columnClaims c' layout point evaluations ++ r2.2 ++ [oodClaim z y]))
      (fun h ↦ TablePhasePost c' layout (circuitLeftBad c' pi layout ρ W z y) (point, evaluations) h ∧
        CircuitWordShape layout ρ W h)
      (circuitGoodTr c' pi layout ρ) (circuitMsgErr c')
      (((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 6) 0 :=
  have hprog : ((Verifier.keccakPhase c' layout point evaluations).bind fun r2 ↦
        verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
          layout.stackLog ρ
          (r2.1 :: Verifier.columnClaims c' layout point evaluations ++ r2.2 ++ [oodClaim z y])) =
      (verifyKeccak (c'.tables.getD c'.keccakTable default).logHeight
          (point.take (c'.tables.getD c'.keccakTable default).logHeight)
          (Verifier.outputLanes (c'.tables.getD c'.keccakTable default)
            (evaluations.getD c'.keccakTable []))).bind fun r ↦
        (Verifier.ringSwitchWith (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
            r.2.1 r.2.2).bind fun y' ↦
          verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
            layout.stackLog ρ
            (circuitRingClaim layout y' :: Verifier.columnClaims c' layout point evaluations ++
              r.1.map (fun cl ↦ (fun x ↦ eqEval (layout.keccak.stackPoint cl.point layout.stackLog) x,
                cl.value)) ++ [oodClaim z y]) := by
    unfold Verifier.keccakPhase circuitRingClaim
    simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
    rfl
  Spec.congr hprog.symm <|
    (Spec.frame (circuitKeccakGkrSpec hval hlay (circuitLeftBad c' pi layout ρ W z y)
        (circuitLeftBad_ncard_le c' pi hadm W z y) (εmsg_le_circuitMsgErr c') zero_le point evaluations)
      (CircuitWordShape layout ρ W) (fun h₀ l hl hJ ↦
        ⟨keep_commits (moves_verifyKeccak _ _ _) (fun cs ↦ firstWordC cs = some W) h₀ l hl hJ.1,
         keep_commits (moves_verifyKeccak _ _ _) (ShapeOK₀ layout.stackLog ρ) h₀ l hl hJ.2⟩)).bind'
      fun r ↦ circuitRingPart c' pi hval hlay hadm W z y hsep point evaluations r

open Classical in
/-- Bus + table + Keccak + ring switching + stacked opening, after OOD. -/
noncomputable def circuitAfterOodPart {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (hadm : Whir.Admissible layout.stackLog ρ) (W : Word) (z : List E) (y : E)
    (hsep : OodSep (circuitCands₀ layout ρ W) z) :
    Spec ((Verifier.busPhase c' pi).bind fun bus ↦
        (Verifier.tablePhase c' bus).bind fun r1 ↦
          (Verifier.keccakPhase c' layout r1.1 r1.2).bind fun r2 ↦
            verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
              layout.stackLog ρ
              (r2.1 :: Verifier.columnClaims c' layout r1.1 r1.2 ++ r2.2 ++ [oodClaim z y]))
      (CircuitWordShape layout ρ W) (circuitGoodTr c' pi layout ρ) (circuitMsgErr c')
      (circuitMsgErr c') 0 :=
  have hbusLead : (if busGrindingBits (Verifier.busDepth c') = 0 then
      ((2 ^ Verifier.busDepth c' : ℕ) : ℝ≥0∞) / Fintype.card E + 0 else 0) ≤ circuitMsgErr c' := by
    split_ifs with hg
    · rw [add_zero]
      have hdisc := grindingBits_discount (2 ^ Verifier.busDepth c')
      have hg' : grindingBits (2 ^ Verifier.busDepth c') = 0 := hg
      rw [hg', pow_zero, one_mul] at hdisc
      exact le_trans hdisc (εmsg_le_circuitMsgErr c')
    · exact zero_le
  have hkeccakLead : ((1 : ℕ) : ℝ≥0∞) * KeccakGkr.errE 6 ≤ circuitMsgErr c' :=
    le_trans (le_εmsg (mul_errE_one 6) (by norm_num)) (εmsg_le_circuitMsgErr c')
  ((Spec.frame (busPhaseSpec hval (circuitLeftBad_finite c' pi hadm W z y)
      (circuitLeftBad_ncard_le c' pi hadm W z y) (εmsg_le_circuitMsgErr c')
      (tableLead_interp_le_circuitMsgErr c'))
    (CircuitWordShape layout ρ W) (fun h₀ l hl hJ ↦
      ⟨keep_commits (moves_busPhase c' pi) (fun cs ↦ firstWordC cs = some W) h₀ l hl hJ.1,
       keep_commits (moves_busPhase c' pi) (ShapeOK₀ layout.stackLog ρ) h₀ l hl hJ.2⟩)).mono
    (Pre' := CircuitWordShape layout ρ W)
    (fun _ hp ↦ ⟨⟨⟨W, hp.1⟩, fun q hq ↦ hq.2⟩, hp⟩) (fun _ _ h ↦ h) le_rfl hbusLead le_rfl).bind'
    fun bus ↦
      ((Spec.frame (tablePhaseSpec hval hlay bus (circuitLeftBad c' pi layout ρ W z y)
          (circuitLeftBad_finite c' pi hadm W z y) (circuitLeftBad_ncard_le c' pi hadm W z y)
          (εmsg_le_circuitMsgErr c') hkeccakLead)
        (CircuitWordShape layout ρ W) (fun h₀ l hl hJ ↦ by
          have htab : Moves (fun _ ↦ True) False (fun _ ↦ True) (fun _ ↦ False)
              (Verifier.tablePhase c' bus) := by
            rw [tablePhase_eq]
            exact Moves.bind (Moves.grindP fun _ ↦ trivial)
              (fun _ _ ↦ Moves.bind Moves.sampleE (fun _ _ ↦
                Moves.bind ((moves_sumcheck (by decide) _ _).mono (fun _ _ ↦ trivial) id
                    (fun _ h ↦ h) (fun _ h ↦ h)) (fun sc _ ↦
                  Moves.bind ((moves_readTables c'.tables).mono (fun _ _ ↦ trivial) id
                      (fun _ h ↦ h) (fun _ h ↦ h)) (fun _ _ ↦
                    Moves.bind (Moves.require _) (fun _ _ ↦
                      Moves.bind (Moves.require _) (fun _ _ ↦ Moves.ret trivial)
                        fun _ _ (h : False) ↦ h.elim)
                    fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
                fun _ _ (h : False) ↦ h.elim) fun _ _ (h : False) ↦ h.elim)
              fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
          have hc := htab.reach_commits hl
          exact ⟨by rw [commits_append, hc, List.append_nil]; exact hJ.1,
            by rw [commits_append, hc, List.append_nil]; exact hJ.2⟩)).mono
        (Pre' := fun h ↦ BusPhasePost c' layout (circuitLeftBad c' pi layout ρ W z y) bus h ∧
          CircuitWordShape layout ρ W h)
        (fun _ hp ↦ ⟨⟨⟨W, hp.2.1⟩, hp.1⟩, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
        fun r1 ↦ circuitKeccakPart c' pi hval hlay hadm W z y hsep r1.1 r1.2

open Classical in
/-- After `readOod`: unpacks `OodPost` and runs `circuitAfterOodPart`. -/
noncomputable def circuitOodThen {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (hadm : Whir.Admissible layout.stackLog ρ) (ood : StackClaim) :
    Spec ((Verifier.busPhase c' pi).bind fun bus ↦
        (Verifier.tablePhase c' bus).bind fun r1 ↦
          (Verifier.keccakPhase c' layout r1.1 r1.2).bind fun r2 ↦
            verifyStackedOpeningWithG (Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout))
              layout.stackLog ρ
              (r2.1 :: Verifier.columnClaims c' layout r1.1 r1.2 ++ r2.2 ++ [ood]))
      (OodPost (firstCands layout.stackLog ρ (thr0Of layout.stackLog ρ))
        (CircuitRootDoom layout ρ) ood)
      (circuitGoodTr c' pi layout ρ) (circuitMsgErr c') (circuitMsgErr c') 0 :=
  (Spec.exPre (ι := Word × List E × E)
    (Pre := fun i h ↦ ood = oodClaim i.2.1 i.2.2 ∧
      OodSep (circuitCands₀ layout ρ i.1) i.2.1 ∧ CircuitWordShape layout ρ i.1 h)
    fun i ↦
      if hc : ood = oodClaim i.2.1 i.2.2 ∧ OodSep (circuitCands₀ layout ρ i.1) i.2.1 then
        (circuitAfterOodPart c' pi hval hlay hadm i.1 i.2.1 i.2.2 hc.2).congr (by rw [hc.1]) |>.mono
          (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hc ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ by
      obtain ⟨z, y, hood, -, ⟨hshape, W, hW⟩, hsep⟩ := hp
      have hc : firstCands layout.stackLog ρ (thr0Of layout.stackLog ρ) (commits h) =
          circuitCands₀ layout ρ W :=
        firstCands_eq hW
      rw [hc] at hsep
      exact ⟨(W, z, y), hood, hsep, hW, hshape⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Full body specification (from `commitStack` through stacked opening), from no doom. -/
noncomputable def circuitBodySpec {layout : Verifier.CircuitLayout} {ρ : ℕ}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (hadm : Whir.Admissible layout.stackLog ρ) :
    Spec (circuitBodyG c' pi layout ρ) (fun _ ↦ False)
      (circuitGoodTr c' pi layout ρ) (circuitMsgErr c') 0 0 :=
  have hμ0 : layout.stackLog ≠ 0 := by
    have := hadm.1; simp only [Whir.minLogStack] at this; omega
  (commitSpec (fun _ h ↦ CircuitRootDoom layout ρ (commits h)) layout.stackLog ρ
      zero_le).bind' fun _ ↦
    (commitOodSpec (A := thr0Of) hμ0
        (fun W ↦ candidates_facts hadm W)
        (CircuitRootDoom layout ρ)
        (by unfold oodError
            exact div_card_lt_one ((openingIface.ood_row hadm).trans
              (Nat.pow_le_pow_right (by norm_num) (by decide))))
        (by rw [add_zero]; unfold oodError
            exact le_trans (discount_le Whir.oodGrindingBits _ (openingIface.ood_row hadm))
              (εmsg_le_circuitMsgErr c'))
        le_rfl).bind' fun ood ↦
      circuitOodThen c' pi hval hlay hadm ood

/-- An accepting run of `circuitVerifierProgram` is good: `circuitProgramG` returns `(true, layout, ρ, tr)`
with `layout` valid, `ρ` admissible, and `tr` good. -/
def CircuitGoodAt (d : Verifier.CircuitLayout × ℕ × WhirTrace) (cs : List (ℕ × ℕ × Word)) : Prop :=
  c'.validate = true ∧ Verifier.CircuitLayout.new c' = some d.1 ∧
    Whir.Admissible d.1.stackLog d.2.1 ∧
    traceGood (codesOf d.1.stackLog d.2.1) 0 (lvl0Pred d.1.stackLog (circuitBad c' pi d.1)) d.2.2 cs

/-- An accepting run of `circuitVerifierProgram` is good. -/
def CircuitGoodRun (h : List Ev) : Prop :=
  ∀ d, (circuitProgramG c' pi).after h = some (.ret (true, d)) →
    CircuitGoodAt c' pi d (commits h)

/-- Helper: specification of `circuitProgramG` after `validate`, `layout`, `rate` checks. -/
noncomputable def circuitAfterRateSpec {layout : Verifier.CircuitLayout}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (rate : E) :
    Spec ((VerifierProgram.require (rate.limb 1 = 0)).bind fun _ ↦
        (VerifierProgram.require (1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4)).bind fun _ ↦
          (circuitBodyG c' pi layout (kToNat (rate.limb 0))).bind fun tr ↦
            VerifierProgram.ret (true, (layout, kToNat (rate.limb 0), tr)))
      (fun _ ↦ False) (fun r h ↦ CircuitGoodAt c' pi r.2 (commits h)) (circuitMsgErr c') 0 0 :=
  (Spec.dead : Spec (VerifierProgram.require (rate.limb 1 = 0)) (fun _ ↦ False)
      (fun _ _ ↦ False) (circuitMsgErr c') 0 0).bind' fun _ ↦
    (Spec.dead : Spec (VerifierProgram.require (1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4))
        (fun _ ↦ False) (fun _ _ ↦ False) (circuitMsgErr c') 0 0).bind' fun _ ↦
      if hrate : 1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4 then
        have hcl := circuitLayout_valid hval hlay
        have hadm : Whir.Admissible layout.stackLog (kToNat (rate.limb 0)) :=
          ⟨hcl.2.2.2.1, hcl.2.2.2.2.1, hrate.1, hrate.2⟩
        ((circuitBodySpec c' pi hval hlay hadm).mono
            (Post' := fun tr h ↦ CircuitGoodAt c' pi (layout, kToNat (rate.limb 0), tr) (commits h))
            (fun _ h ↦ h) (fun _ _ htr ↦ ⟨hval, hlay, hadm, htr⟩)
            le_rfl le_rfl le_rfl).bind' fun tr ↦
          Spec.ret (Post := fun (r : Bool × (Verifier.CircuitLayout × ℕ × WhirTrace)) h ↦
              CircuitGoodAt c' pi r.2 (commits h)) (T := 0)
            (true, (layout, kToNat (rate.limb 0), tr))
      else Spec.dead

open Classical in
/-- Specification of `circuitProgramG`, from no doom. -/
noncomputable def circuitProgramGSpec :
    Spec (circuitProgramG c' pi) (fun _ ↦ False)
      (fun r h ↦ CircuitGoodAt c' pi r.2 (commits h)) (circuitMsgErr c') 0 0 :=
  (Spec.dead : Spec (VerifierProgram.require c'.validate) (fun _ ↦ False)
      (fun _ _ ↦ False) (circuitMsgErr c') 0 0).bind' fun _ ↦
    if hval : c'.validate = true then
      (Spec.dead : Spec (Verifier.liftOption (Verifier.CircuitLayout.new c')) (fun _ ↦ False)
          (fun _ _ ↦ False) (circuitMsgErr c') 0 0).bind' fun layout ↦
        if hlay : Verifier.CircuitLayout.new c' = some layout then
          (Spec.dead : Spec VerifierProgram.readScalar (fun _ ↦ False)
              (fun _ _ ↦ False) (circuitMsgErr c') 0 0).bind' fun rate ↦
            circuitAfterRateSpec c' pi hval hlay rate
        else Spec.dead
    else Spec.dead

/-- **Whole-program specification of `Verifier.circuitVerifierProgram`**. -/
@[irreducible] noncomputable def circuitSpec :
    Spec (Verifier.circuitVerifierProgram c' pi) (fun _ ↦ False)
      (fun b h ↦ b = false ∨ CircuitGoodRun c' pi h) (circuitMsgErr c') 0 0 :=
  ((Spec.atRoot (circuitProgramGSpec c' pi)).bind' fun r ↦
    (Spec.ret (Post := fun b h ↦ b = false ∨ CircuitGoodRun c' pi h) (T := 0) r.1).mono
      (fun _ hp ↦ Or.inr fun d hd ↦ by
        rw [hp.2] at hd
        obtain rfl := VerifierProgram.ret.inj (Option.some.inj hd)
        exact hp.1)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).congr (circuitProgramG_eq c' pi)

/-- Helper: `circuitProgramG` never returns without reading the rate scalar. -/
private theorem circuitProgramG_ne_ret (r : Bool × (Verifier.CircuitLayout × ℕ × WhirTrace)) :
    circuitProgramG c' pi ≠ .ret r := by
  unfold circuitProgramG
  intro h
  obtain ⟨_, _, h2⟩ := bind_eq_ret_iff h
  obtain ⟨_, _, h3⟩ := bind_eq_ret_iff h2
  obtain ⟨_, h4, _⟩ := bind_eq_ret_iff h3
  simp [VerifierProgram.readScalar] at h4

private theorem vp_after_nil {α : Type} (p : VerifierProgram α) : p.after [] = some p := by
  cases p <;> rfl

/-- Doom never holds at the empty history. -/
theorem circuitSpec_D_nil : ¬ (circuitSpec c' pi).D [] [] := by
  intro hD
  rw [circuitSpec] at hD
  erw [Spec.congr_D] at hD
  have h1 := (Spec.bindD_none (retSplit_eq_none_of_after (p := circuitProgramG c' pi)
    (vp_after_nil _) (circuitProgramG_ne_ret c' pi))).1 hD
  have h2 := h1.1
  unfold circuitProgramGSpec at h2
  by_cases hval : c'.validate = true
  · have hreq : VerifierProgram.require c'.validate = .ret () := by simp [VerifierProgram.require, hval]
    have hD1 := (Spec.bindD_some (a := ()) (VerifierProgram.retSplit_self (by rw [hreq]; rfl))).1 h2
    have hD2 := hD1.2
    simp only [hval, ↓reduceDIte] at hD2
    cases hlay : Verifier.CircuitLayout.new c' with
    | none =>
      have hne : ∀ a, Verifier.liftOption (Verifier.CircuitLayout.new c') ≠ .ret a := by
        simp [Verifier.liftOption, hlay]
      exact (Spec.bindD_none (retSplit_eq_none_of_after (vp_after_nil _) hne)).1 hD2
    | some layout =>
      have hlo : Verifier.liftOption (Verifier.CircuitLayout.new c') = .ret layout := by
        simp [Verifier.liftOption, hlay]
      have hD3 := (Spec.bindD_some (a := layout) (VerifierProgram.retSplit_self (by rw [hlo]; rfl))).1 hD2
      have hD4 := hD3.2
      simp only [hlay, ↓reduceDIte] at hD4
      have hne : ∀ a, VerifierProgram.readScalar ≠ .ret a := by simp [VerifierProgram.readScalar]
      exact (Spec.bindD_none (retSplit_eq_none_of_after (vp_after_nil _) hne)).1 hD4
  · have hne : ∀ a, VerifierProgram.require c'.validate ≠ .ret a := by
      simp [VerifierProgram.require, hval]
    exact (Spec.bindD_none (retSplit_eq_none_of_after (vp_after_nil _) hne)).1 h2

/-- **The doom certificate of `Verifier.circuitVerifierProgram`**. -/
noncomputable def circuitCert :
    CertG (Verifier.circuitVerifierProgram c' pi) (CircuitGoodRun c' pi) :=
  (circuitSpec c' pi).toCertG

/-- **The certificate's bound**: every escape bound, discounted by `min (grindBits h) 64`, is at
most `circuitMsgErr c'` (provided `nConstraints c' ≤ 2 ^ 66` and `batchGrindingBitsFor ≤ 64`). -/
theorem circuitCert_bound
    (hn : nConstraints c' ≤ 2 ^ 66)
    (hbat : ∀ layout, Verifier.CircuitLayout.new c' = some layout →
      Verifier.batchGrindingBitsFor (Verifier.stackedClaims layout) ≤ 64)
    (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (circuitCert c' pi).ε h ≤ circuitMsgErr c' := by
  by_cases hr : (Verifier.circuitVerifierProgram c' pi).Reachable h
  · have hle : grindBits h ≤ 64 := (moves_circuitVerifierProgram hn hbat pi).grindBits_le hr
    rw [min_eq_left hle]
    exact Spec.toCertG_bound _ (fun hD ↦ absurd hD (circuitSpec_D_nil c' pi)) h
  · change (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ circuitMsgErr c'
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

/-- After the stack's root commitment, `circuitSpec`'s doom is `CircuitRootDoom`. -/
theorem circuitSpec_D_commit {layout : Verifier.CircuitLayout} {rate : E}
    (hval : c'.validate = true) (hlay : Verifier.CircuitLayout.new c' = some layout)
    (hlimb : rate.limb 1 = 0)
    (hrate : 1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4)
    {e : Ev} (hce : (commitStack layout.stackLog (kToNat (rate.limb 0))).after [e] = some (.ret ()))
    (hpost : CircuitRootDoom layout (kToNat (rate.limb 0)) (commits [Ev.read rate, e])) :
    (circuitSpec c' pi).D [] [Ev.read rate, e] := by
  set ρ := kToNat (rate.limb 0)
  have hcl := circuitLayout_valid hval hlay
  have hadm : Whir.Admissible layout.stackLog ρ :=
    ⟨hcl.2.2.2.1, hcl.2.2.2.2.1, hrate.1, hrate.2⟩
  have hbody : ∀ {γ : Type} (g : WhirTrace → VerifierProgram γ),
      ∃ q, ((circuitBodyG c' pi layout ρ).bind g).after [e] = some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    simp only [circuitBodyG, VerifierProgram.bind_assoc]
    rw [show [e] = [e] ++ [] from rfl, VerifierProgram.after_bind_append _ hce]
    exact ⟨_, rfl, fun c hc ↦ readOod_bind_ne_ret _ _ c hc⟩
  have hreq1 : VerifierProgram.require c'.validate = .ret () := by simp [VerifierProgram.require, hval]
  have hlo : Verifier.liftOption (Verifier.CircuitLayout.new c') = .ret layout := by
    simp [Verifier.liftOption, hlay]
  have hreq2 : VerifierProgram.require (rate.limb 1 = 0) = .ret () := by simp [VerifierProgram.require, hlimb]
  have hreq3 : VerifierProgram.require (1 ≤ ρ ∧ ρ ≤ 4) = .ret () := by simp [VerifierProgram.require, hrate]
  have hread : VerifierProgram.readScalar.after [Ev.read rate] = some (.ret rate) := rfl
  have hprog_after : ∀ {γ : Type} (g : Bool × (Verifier.CircuitLayout × ℕ × WhirTrace) → VerifierProgram γ),
      ∃ q, ((circuitProgramG c' pi).bind g).after [Ev.read rate, e] = some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    obtain ⟨q, hq, hne⟩ := hbody (γ := γ) fun tr ↦ g (true, (layout, ρ, tr))
    refine ⟨q, ?_, hne⟩
    unfold circuitProgramG
    simp only [hreq1, hlo, VerifierProgram.ret_bind, VerifierProgram.bind_assoc]
    rw [show [Ev.read rate, e] = [Ev.read rate] ++ [e] from rfl,
      VerifierProgram.after_bind_append _ hread]
    simp only [show kToNat (rate.limb 0) = ρ from rfl, hreq2, hreq3, VerifierProgram.ret_bind]
    exact hq
  obtain ⟨q₁, hq₁, hne₁⟩ := hbody (γ := WhirTrace) VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₁
  have hs₁ := retSplit_eq_none_of_after hq₁ hne₁
  rw [circuitSpec]
  erw [Spec.congr_D]
  refine (Spec.bindD_none (by
    have hq' := hprog_after (γ := Bool × (Verifier.CircuitLayout × ℕ × WhirTrace)) VerifierProgram.ret
    rw [VerifierProgram.bind_ret] at hq'
    obtain ⟨q, hq, hne⟩ := hq'
    exact retSplit_eq_none_of_after hq hne)).2 ⟨?_, rfl⟩
  unfold circuitProgramGSpec
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ [] [Ev.read rate, e]
      (by rw [hreq1]; rfl)) (by simp)).2 ?_
  simp only [hval, ↓reduceDIte, List.nil_append]
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ [] [Ev.read rate, e]
      (by rw [hlo]; rfl)) (by simp)).2 ?_
  simp only [hlay, ↓reduceDIte, List.nil_append]
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ [Ev.read rate] [e] hread)
      (by simp)).2 ?_
  unfold circuitAfterRateSpec
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ [] [e]
      (by rw [hreq2]; rfl)) (by simp)).2 ?_
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ [] [e]
      (by rw [hreq3]; rfl)) (by simp)).2 ?_
  have hrate' : 1 ≤ kToNat (rate.limb 0) ∧ kToNat (rate.limb 0) ≤ 4 := hrate
  simp only [hrate', List.nil_append, List.append_nil]
  refine (Spec.bindD_none hs₁).2 ?_
  change (circuitBodySpec c' pi hval hlay hadm).D [Ev.read rate] [e]
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ ?_, Spec.start_D _ _ hpost⟩
  obtain ⟨q₀, rest, F⟩ := level0Facts (shapeOK_of_admissible hadm)
  exact (commitSpec_D _ _ F.hc [Ev.read rate] e).2 hpost

end Assembly

end LeanCircuitFormal.Protocol

end
