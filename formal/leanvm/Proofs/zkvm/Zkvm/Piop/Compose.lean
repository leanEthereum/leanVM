/-
  Zkvm.Piop.Compose

  leanVM's polynomial IOP as the generic stacked M3: the M3 core, the Keccak reduction, ring
  switching on `q_keccak`'s words, and stacking; its program is the verifier's, and its soundness
  and shape are the polynomial IOP's.
-/

module

public import Zkvm.Piop.Reductions
public import Pcs.Ring.Reduction
public import Iop.Interface.ClaimReduction.Comp
public import Iop.Interface.ClaimReduction.Refuting
public import Snark.M3.Generic.Stacked
public import Snark.Compiler.Program

/-!
# leanVM's polynomial IOP as the stacked M3

`leanVmLsi layout pd : LinearSigmaIop Unit` is the generic stacked M3 (`Snark.M3.Generic.stacked`) at leanVM's wire (`leanVmW`): the M3 core, then the derived columns' reduction, the public input and the Keccak phase (`pubKeccak`) with its result read as ring switching's statement beside the claims left (`toRingInput`), then ring switching (`Pcs.ringReduction`) beside them, then stacking with the ring claim first (`Snark.Piop.stackBeside`):

* `leanVmReduce_eq`: its program is the verifier's reduction `leanVmReduce` (the front phases with the bytecode check right after the bus, ring switching, the stacked claims), an equality of programs, on which the specification of the ghost `veBodyG` is proved (`veBodyG_eq`).
* `veBody_eq_compile`: `verify_execution` after the announced sizes, the bytecode check last, is the compiled IOP (`Snark.compileChecked`) of the same composition at the wire with no check in its hook (`leanVmLsiD`), returning the bus's bytecode point and claimed value, checked after the opening.
* `leanVmLsi_sound`: at the verifier's layout of admissible sizes, after any commitment, it is sound from the valid stacks to the stack claims, the entry error and every round within `εmsg`, for any continuation error `τ` that ring switching's group covers, `2^-13 · (2/|E| + τ) ≤ εmsg`. It is the generic stacked M3's soundness (`Snark.M3.Generic.stacked_sound`) at the leanISA instance read off the stack (`toI`): the core's hook by `leanVmHookSpec`, its table fidelity by `tableFid_leanIsa_gen`, the wire having no public phase, the table seam read as the input relation `PubKeccakIn` of the public input and the Keccak phase (`tablePost_pubPre`); the derived columns' reduction from `PubKeccakIn` to ring switching's input `RingIn` (`pubKeccak_sound`, then `toRingInput_sound` through `keccakOutR_of_ringIn`); ring switching on `q_keccak`'s words of the stack (`qkAt`); and the ring claim on the stack is the weighted claim on those words (`ringSwitchClaim_holds_iff`).
* `leanVmLsi_sound_batch`: sound for the stacked opening `O`'s batching entry error as continuation error, through `ring_eps`.
* `leanVmLsi_refuting`: with every claim list it returns of fewer than `maxStackedClaims` claims, of multiaffine weights (`retOK_leanVmLsi`), it refutes the candidates (`Sound.refuting`), as the compiler's proofs run it.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  Common.Parameters
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open _root_.Pcs Pcs.Parameters Snark.Gadgets
open _root_.Pcs (eBatchOf)
open Snark (isMultiaffine_eqEval_any isMultiaffine_of_multilinear)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open scoped ENNReal

@[expose] public section

/-! ## The composition -/

/-- **The Keccak reduction's result as ring switching's statement**: the point and the slices,
the claims left carried beside them. -/
def toRingInput : ClaimReduction (List Verifier.ColumnClaim × List E × List E)
    ((List E × List E) × List Verifier.ColumnClaim) :=
  ClaimReduction.pure fun r ↦ ((r.2.1, r.2.2), r.1)

/-- **leanVM's polynomial IOP as a linear Σ-IOP**: the generic stacked M3 at leanVM's wire, the
public input and the Keccak phase its derived columns' reduction, ring switching its statement's,
and the ring claim first on the stack. -/
def leanVmLsi (layout : Verifier.Layout) (pd : Digest256) : LinearSigmaIop Unit :=
  Snark.M3.Generic.stacked leanVmW layout ((pubKeccak layout pd).comp toRingInput)
    _root_.Pcs.ringReduction (fun y ↦ [ringSwitchClaim layout y.1 y.2]) (·.stackClaim layout)

/-- **The composition's program is the verifier's reduction.** -/
theorem leanVmReduce_eq (layout : Verifier.Layout) (pd : Digest256) :
    leanVmReduce computedBytecodeValue layout pd = (leanVmLsi layout pd).prog () := by
  simp only [leanVmLsi, Snark.M3.Generic.stacked, ClaimReduction.comp, ClaimReduction.pure,
    ClaimReduction.frame, Snark.Piop.stackBeside, m3Front_prog, m3FrontProg, pubKeccak,
    toRingInput, _root_.Pcs.ringReduction, leanVmReduce, frontProg, VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind, List.singleton_append]

/-- **The body after the announced sizes is the compiled run up to the opening, then the ghost
opening**, for stacked WHIR at any threshold, list bound and extractor. -/
theorem veBodyG_eq (thr listMax : ℕ → ℕ → ℕ) (ext : Pcs.OpeningExtractor) (pd : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) :
    veBodyG computedBytecodeValue pd layout ρ = Snark.openingClaims (Pcs.stackedWhir thr listMax ext)
      (leanVmLsi layout pd) layout.stackLog ρ layout.stackLanes >>=
        Whir.Sound.verifyStackedOpeningG layout.stackLog ρ := by
  simp only [veBodyG, Snark.openingClaims, Pcs.stackedWhir, ← Pcs.readOod_eq_oodSample,
    ← leanVmReduce_eq, leanVmReduce, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-! ## The compiled IOP, the bytecode check deferred

The verifier checks the bus's bytecode claim after the opening (`veBody`). The compiled IOP is the
stacked M3 at leanVM's wire with no check in its hook (`leanVmWD`), returning the bus's bytecode
point and claimed value beside its stack claims (`leanVmLsiD`, `Snark.M3.Generic.stackedExtra`),
then the opening, then the check on them (`Snark.compileChecked`).
-/

/-- No check: the hook's check when the bytecode claim is deferred. -/
def noCheck : List K → List E → E → VerifierProgram Unit := fun _ _ _ ↦ .ret ()

/-- **leanVM's wire, the bytecode check deferred**, at the public-input digest `pd`. -/
abbrev leanVmWD : Snark.M3.Generic.Wire Verifier.Layout :=
  leanVmWire noCheck (fun _ _ _ ↦ .ret ())

/-- The bus with no check is the bus. -/
theorem verifyBusBalanceEv_noCheck (layout : Verifier.Layout) :
    verifyBusBalanceEv noCheck layout = verifyBusBalance layout := by
  simp only [verifyBusBalanceEv, noCheck, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.ret_bind, VerifierProgram.bind_ret]

/-- **leanVM's linear Σ-IOP, the bytecode check deferred**: the stacked M3 at `leanVmWD`, returning
the bus's bytecode point and claimed value beside its stack claims. -/
def leanVmLsiD (layout : Verifier.Layout) (pd : Digest256) :
    ClaimReduction Unit (List StackClaim × (List E × E)) :=
  Snark.M3.Generic.stackedExtra leanVmWD layout ((pubKeccak layout pd).comp toRingInput)
    _root_.Pcs.ringReduction (fun y ↦ [ringSwitchClaim layout y.1 y.2]) (·.stackClaim layout)

/-- The verifier's phases from the bus to ring switching, returning the stack claims and the bus's
bytecode point and claimed value. -/
def leanVmReduceD (layout : Verifier.Layout) (pd : Digest256) :
    VerifierProgram (List StackClaim × (List E × E)) := do
  let bus ← verifyBusBalance layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicInputPhase layout pd
  let (claims, keccakPoint, keccakSlices) ← keccakPhaseClaims layout (claims ++ publicClaims)
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  return (ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout),
    (bus.bytecodePoint, bus.bytecodeValue))

/-- **The deferred composition's program is the verifier's phases.** -/
theorem leanVmReduceD_eq (layout : Verifier.Layout) (pd : Digest256) :
    leanVmReduceD layout pd = (leanVmLsiD layout pd).prog () := by
  have hbus : verifyBusBalance layout =
      (Snark.M3.Generic.wire leanVmWD layout).bind fun r ↦ .ret (toBusResult r) := by
    rw [← verifyBusBalanceEv_noCheck]
    exact verifyBusBalance_eq noCheck (fun _ _ _ ↦ .ret ()) layout
  rw [leanVmReduceD, hbus]
  simp only [leanVmLsiD, Snark.M3.Generic.stackedExtra]
  rw [coreExtra_prog_eq noCheck (fun _ _ _ ↦ .ret ())]
  simp only [ClaimReduction.comp, ClaimReduction.pure, ClaimReduction.frame, Snark.Piop.stackBeside,
    pubKeccak, toRingInput, _root_.Pcs.ringReduction,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind, List.singleton_append]
  refine congrArg (VerifierProgram.bind _) (funext fun r ↦ ?_)
  rw [tablePhaseClaims_eq noCheck (fun _ _ _ ↦ .ret ()) layout r]
  rfl

/-- **The body after the announced sizes is the compiled IOP** of leanVM's linear Σ-IOP with
stacked WHIR, the bytecode check deferred (`Snark.compileChecked`), at any threshold, list bound
and extractor. -/
theorem veBody_eq_compile (thr listMax : ℕ → ℕ → ℕ) (ext : Pcs.OpeningExtractor) (pd : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) :
    veBody computedBytecodeValue pd layout ρ =
      Snark.compileChecked (Pcs.stackedWhir thr listMax ext) (leanVmLsiD layout pd)
        (fun d ↦ computedBytecodeValue layout.bytecode d.1 d.2) layout.stackLog ρ
        layout.stackLanes := by
  rw [Snark.compileChecked_eq, ← leanVmReduceD_eq]
  simp only [veBody, leanVmReduceD, Pcs.stackedWhir, ← Pcs.readOod_eq_oodSample,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind, List.cons_append]

/-! ## The relations between the pieces -/

variable (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)

/-- **Ring switching's input relation at leanVM**: where there are 64 slices, they are those of
`q_keccak`'s words of the stack at the point; and the claims carried hold of the stack. -/
def RingIn (x : (List E × List E) × List Verifier.ColumnClaim) (q : Column (μs prog s)) : Prop :=
  (x.1.2.length = 64 → RingSlicesHold (s.τ 5) x.1 (qkAt (qkOff prog s) q)) ∧
    ColumnClaimsHold (verifierLayout prog s) x.2 q

variable {prog s} in
/-- **Ring switching's input gives the Keccak reduction's output**: where the point and the slices
have their lengths, slices of `q_keccak`'s words at the point are the Keccak reduction's. -/
theorem keccakOutR_of_ringIn {r : List Verifier.ColumnClaim × List E × List E}
    {q : Column (μs prog s)} (h : RingIn prog s ((r.2.1, r.2.2), r.1) q) :
    KeccakOutR prog s r q := fun hpl hsl ↦ by
  obtain ⟨-, hv⟩ := h.1 hsl
  refine ⟨h.2, hpl, hsl, fun i hi ↦ (hv i hi).trans ?_⟩
  rw [← sliceExt_eq_bitSliceExt hpl, qkOf_eq_qkAt, placement_qkeccak]
  rfl

/-- **The Keccak reduction's result as ring switching's statement is sound** in every context, from
the Keccak reduction's output relation to ring switching's input relation, with no error. -/
theorem toRingInput_sound :
    toRingInput.Sound (fun _ ↦ True) (KeccakOutR prog s) (RingIn prog s) 0 0 0 :=
  (ClaimReduction.sound_pure _ _ (RingIn prog s) 0).mono (fun _ h ↦ h)
    (fun _ _ h ↦ keccakOutR_of_ringIn h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **leanVM's linear Σ-IOP is sound** at the verifier's layout of admissible sizes, after any
commitment, from the valid stacks to the stack claims: the entry error and every round within
`εmsg`, for a continuation error `τ` that ring switching's group covers. The generic stacked
M3's soundness at the leanISA instance read off the stack, ring switching read on `q_keccak`'s
words. -/
theorem leanVmLsi_sound (hs : s.Admissible prog) {τ : ℝ≥0∞}
    (hτ : (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * (2 / Fintype.card E + τ) ≤ εmsg) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Sound (fun h ↦ commits h ≠ [])
      (fun _ q ↦ validOf prog input s q) (StackClaims (μs prog s)) εmsg εmsg τ :=
  have he := frontErrors (prog := prog) (s := s) hs
  have hl := ringLayoutHyp_verifierLayout prog s
  Snark.M3.Generic.stacked_sound leanVmW (verifierLayout prog s)
    (leanIsaWith prog s (some (keccakRegion prog s))) (leanIsaWith_conditions prog s _)
    (leanVmHookFid _) input (toI prog s)
    (qkAt (μ := μs prog s) (qkOff prog s)) (refClaim _ refCol) (Mid := PubKeccakIn prog input s)
    (In' := fun x col ↦ x.2.length = 64 → RingSlicesHold (s.τ 5) x col)
    (Out' := RingClaimHolds (s.τ 5)) (T := pubEntry) rfl le_rfl
    (μBus_ne_zero prog s) (busDepth_leanIsa prog s) he.1 he.2.1 he.2.2.1 he.2.2.2.1
    he.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2
    (fun _ ↦ leanVmHookSpec _ (leanIsaWith_conditions prog s _) input (verifierLayout prog s) _
      (candsStable_const _) (zeroOracle prog s) he.2.2.2.2.2.1
      (bytecode_length_leanIsa prog s) (logBytecode_le_μBus prog s))
    (tableFid_leanIsa_gen prog s input)
    (fun q cl ↦ (Spec.ret (Post := fun y _ ↦ ¬ PubKeccakIn prog input s y q) (cl ++ [])).mono
      (fun h hp hin ↦ by
        obtain ⟨pt, hv, hd⟩ := tablePost_pubPre prog s _ input (CS prog s {q})
          (fun _ q' hq' _ hC ↦ by
            cases hC
            rw [Set.mem_singleton_iff.1 hq']
            exact Set.mem_singleton _) cl h hp
        rw [List.append_nil] at hin
        exact hd q rfl (hin pt hv))
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
    (Snark.M3.Generic.grindEntry_le_of_discount he.2.1)
    (fun _ _ _ _ h ↦ by
      rw [m3Front_prog] at h
      exact ((moves_m3FrontProg _).after h).1)
    (ClaimReduction.ContinuationCovers.of_le pubEntry_le_εmsg pubEntry_le_εmsg)
    ((pubKeccak_sound prog input s).comp (fun _ _ _ ↦ trivial) (toRingInput_sound prog s))
    (Ring.ringSwitchSound_holds (s.τ 5) τ)
    (fun y q h ↦ (ringSwitchClaim_holds_iff hl.placement hl.aligned hl.fits q y).1
      (h _ List.mem_cons_self))
    (max_le le_rfl zero_le) hτ

/-- **Every claim list the composition returns** has fewer than `maxStackedClaims` claims, of
multiaffine weights: at most `193` from the bus and the table, two public, and the ring claim. -/
theorem retOK_leanVmLsi (layout : Verifier.Layout) (pd : Digest256) :
    RetOK (fun cs : List StackClaim ↦ cs.length < maxStackedClaims ∧
      ∀ c ∈ cs, IsMultiaffine layout.stackLog c.1) ((leanVmLsi layout pd).prog ()) := by
  have hm : RetOK (fun cl : List Verifier.ColumnClaim ↦ cl.length ≤ 193)
      ((Snark.M3.Generic.core leanVmW layout).prog ()) := m3Front_prog layout () ▸
    retOK_busTable _ layout
  have hk : ∀ cl : List Verifier.ColumnClaim, cl.length ≤ 193 →
      RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦ r.1.length ≤ 195)
        ((pubKeccak layout pd).prog cl) := fun cl hcl ↦
    (retOK_publicInputPhase layout pd).bind fun pc hpc ↦
      (retOK_keccakPhase layout (cl ++ pc)).mono fun r hr ↦ by
        rw [List.length_append] at hr
        omega
  have hr : RetOK (fun x : (E × (List E → E)) × List Verifier.ColumnClaim ↦ x.2.length ≤ 195 ∧
      IsMultilinearFn layout.stackLog (ringSwitchClaim layout x.1.1 x.1.2).1)
      ((((Snark.M3.Generic.core leanVmW layout).prog ()).bind
        ((pubKeccak layout pd).comp toRingInput).prog).bind
        (_root_.Pcs.ringReduction.frame (List Verifier.ColumnClaim)).prog) :=
    (hm.bind fun cl hcl ↦ (hk cl hcl).bind fun r hr ↦
      RetOK.ret (Q := fun xw : (List E × List E) × List Verifier.ColumnClaim ↦
        xw.2.length ≤ 195) (show r.1.length ≤ 195 from hr)).bind fun xw hxw ↦
      (show RetOK _ (ringSwitch xw.1.1 xw.1.2) from ringSwitch_multilinear layout _ _).bind
        fun y hy ↦ RetOK.ret ⟨hxw, hy⟩
  refine hr.bind fun x hx ↦ RetOK.ret ⟨?_, fun c hc ↦ ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      maxStackedClaims]
    omega
  · rcases List.mem_append.1 hc with hc | hc
    · rw [List.mem_singleton.1 hc]
      exact isMultiaffine_of_multilinear hx.2
    · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
      exact isMultiaffine_eqEval_any _ _

/-- **leanVM's linear Σ-IOP is sound for the stacked opening's batching entry error** as the
continuation error: every group within `εmsg`, entry error `εmsg`. -/
theorem leanVmLsi_sound_batch (O : OpeningIface) (hs : s.Admissible prog) {ρ : ℕ}
    (hadm : Whir.Admissible (μs prog s) ρ) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Sound (fun h ↦ commits h ≠ [])
      (fun _ q ↦ validOf prog input s q) (StackClaims (μs prog s)) εmsg εmsg
      (eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :=
  leanVmLsi_sound prog input s hs (by
    have h := ring_eps O hadm (J := maxStackedClaims) le_rfl
    rwa [Nat.cast_one, one_mul] at h)

/-- **leanVM's linear Σ-IOP refutes the candidates** (`Sound.refuting`): every group within
`εmsg`, entry error `εmsg`, the continuation error the opening's batching entry error. -/
theorem leanVmLsi_refuting (O : OpeningIface) (hs : s.Admissible prog) {ρ : ℕ}
    (hadm : Whir.Admissible (μs prog s) ρ) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Refuting
      maxStackedClaims (μs prog s) (validOf prog input s) εmsg εmsg
      (eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :=
  (leanVmLsi_sound_batch prog input s O hs hadm).refuting
    (retOK_leanVmLsi (verifierLayout prog s) (publicInputDigest input))

end

end LeanVM.Protocol.EndToEnd.Sound
