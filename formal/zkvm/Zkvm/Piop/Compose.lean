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
public import Iop.Interface.ClaimReduction.ToReduction
public import Snark.M3.Generic.Stacked

/-!
# leanVM's polynomial IOP as the stacked M3

`leanVmLsi layout pd : LinearSigmaIop Unit` is the generic stacked M3 (`Snark.M3.Generic.stacked`) at leanVM's wire (`leanVmW`): the M3 core, then the derived columns' reduction, the Keccak reduction (`keccakSub`) with its result read as ring switching's statement beside the claims left (`toRingInput`), then ring switching (`Pcs.ringReduction`) beside them, then stacking with the ring claim first (`Snark.Piop.stackBeside`):

* `leanVmReduce_eq`: its program is the verifier's reduction `leanVmReduce` (the front phases, ring switching, the stacked claims), an equality of programs; so `verify_execution` after the announced sizes is the compiled IOP of `(leanVmLsi layout pd).toReduction` (`veBody_eq_compile`).
* `leanVmLsi_sound`: at the verifier's layout of admissible sizes, after any commitment, it is sound from the valid stacks to the stack claims, lead and every round within `εmsg`, for any follower's allowance `τ` that ring switching's group covers, `2^-13 · (2/|E| + τ) ≤ εmsg`. It is the generic stacked M3's soundness (`Snark.M3.Generic.stacked_sound`) at the leanISA instance read off the stack (`toI`): the core's hook by `leanVmHookSpec`, its table fidelity by `tableFid_leanIsa_gen`, its public phase by `pubPart` from the table seam (`tablePost_pubPre`) to the Keccak phase's input relation `KeccakIn`; the derived columns' reduction from `KeccakIn` to ring switching's input `RingIn` (`keccakSub_sound`, then `toRingInput_sound` through `keccakOutR_of_ringIn`); ring switching on `q_keccak`'s words of the stack (`qkAt`); and the ring claim on the stack is the weighted claim on those words (`ringSwitchClaim_holds_iff`).
* `leanVmLsi_shape`: every claim list it returns has fewer than `maxStackedClaims` claims, of multiaffine weights.
* `leanVmLsi_reduction_sound`: as a polynomial IOP (`Sound.toReduction`), knowledge sound for the stacked opening `O`'s batching lead, through `ring_eps`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open _root_.Pcs Pcs.Parameters Snark.EndToEnd.Front
open _root_.Pcs (eBatchOf)
open Snark (isMultiaffine_eqEval_any isMultiaffine_of_multilinear)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open scoped ENNReal

@[expose] public section

/-- A program returns along some history whatever it may return. -/
theorem _root_.Iop.VerifierProgram.Returns.exists_after {α : Type} {p : VerifierProgram α} {a : α}
    (h : p.Returns a) : ∃ l, p.after l = some (.ret a) := by
  induction h with
  | ret a => exact ⟨[], rfl⟩
  | read x _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨Ev.read x :: l, hl⟩
  | sample x _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨Ev.sample x :: l, hl⟩
  | grind b _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.grind b :: l, by simp [VerifierProgram.after, hl]⟩
  | commit ht w _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.commit ht w (fun _ ↦ []) :: l, by simp [VerifierProgram.after, hl]⟩
  | query i ps rows _ ih => obtain ⟨l, hl⟩ := ih; exact ⟨Ev.query rows :: l, hl⟩

/-! ## The composition -/

/-- **The Keccak reduction's result as ring switching's statement**: the point and the slices,
the claims left carried beside them. -/
def toRingInput : ClaimReduction (List Verifier.ColumnClaim × List E × List E)
    ((List E × List E) × List Verifier.ColumnClaim) :=
  ClaimReduction.pure fun r ↦ ((r.2.1, r.2.2), r.1)

/-- **leanVM's polynomial IOP as a linear Σ-IOP**: the generic stacked M3 at leanVM's wire, the
Keccak reduction its derived columns' reduction, ring switching its statement's, and the ring
claim first on the stack. -/
def leanVmLsi (layout : Verifier.Layout) (pd : Digest256) : LinearSigmaIop Unit :=
  Snark.M3.Generic.stacked (leanVmW pd) layout ((keccakSub layout).comp toRingInput)
    _root_.Pcs.ringReduction (fun y ↦ [ringSwitchClaim layout y.1 y.2]) (·.stackClaim layout)

/-- **The composition's program is the verifier's reduction.** -/
theorem leanVmReduce_eq (layout : Verifier.Layout) (pd : Digest256) :
    leanVmReduce computedBytecodeValue layout pd = (leanVmLsi layout pd).prog () := by
  simp only [leanVmLsi, Snark.M3.Generic.stacked, ClaimReduction.comp, ClaimReduction.pure,
    ClaimReduction.frame, Snark.Piop.stackBeside, m3Front_prog, m3FrontProg, keccakSub,
    toRingInput, _root_.Pcs.ringReduction, leanVmReduce, frontProg, VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind, List.singleton_append]

/-- **The body after the announced sizes is the compiled run up to the opening, then the ghost
opening**, for stacked WHIR at any threshold, list bound and extractor. -/
theorem veBodyG_eq (thr listMax : ℕ → ℕ → ℕ) (ext : Pcs.OpeningExtractor) (pd : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) :
    veBodyG computedBytecodeValue pd layout ρ = Snark.openingClaims (Pcs.stackedWhir thr listMax ext)
      (leanVmLsi layout pd).toReduction layout.stackLog ρ >>=
        Whir.Sound.verifyStackedOpeningG layout.stackLog ρ := by
  simp only [veBodyG, Snark.openingClaims, Pcs.stackedWhir, ← Pcs.readOod_eq_oodSample,
    ClaimReduction.toReduction, ← leanVmReduce_eq, leanVmReduce, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The body after the announced sizes is the compiled IOP** of leanVM's linear Σ-IOP with
stacked WHIR (`Compiler.compile`), at any threshold, list bound and extractor. -/
theorem veBody_eq_compile (thr listMax : ℕ → ℕ → ℕ) (ext : Pcs.OpeningExtractor) (pd : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) :
    veBody computedBytecodeValue pd layout ρ = Snark.compile (Pcs.stackedWhir thr listMax ext)
      (leanVmLsi layout pd).toReduction layout.stackLog ρ := by
  rw [← veBodyG_unit, veBodyG_eq thr listMax ext]
  simp only [Snark.compile, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  exact congrArg (VerifierProgram.bind _)
    (funext fun _ ↦ Whir.Sound.verifyStackedOpeningG_unit _ _ _)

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
commitment, from the valid stacks to the stack claims: lead and every round within `εmsg`, for a
follower's allowance `τ` that ring switching's group covers. The generic stacked M3's soundness at
the leanISA instance read off the stack, ring switching read on `q_keccak`'s words. -/
theorem leanVmLsi_sound (hs : s.Admissible prog) {τ : ℝ≥0∞}
    (hτ : (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * (2 / Fintype.card E + τ) ≤ εmsg) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Sound (fun h ↦ commits h ≠ [])
      (fun _ q ↦ validOf prog input s q) (StackClaims (μs prog s)) εmsg εmsg τ :=
  have he := frontErrors (prog := prog) (s := s) hs
  have hl := ringLayoutHyp_verifierLayout prog s
  Snark.M3.Generic.stacked_sound (leanVmW (publicInputDigest input)) (verifierLayout prog s)
    (leanIsaWith prog s (some (keccakRegion prog s))) (leanIsaWith_conditions prog s _)
    (leanVmHookFid _ (publicInputDigest input)) input (toI prog s)
    (qkAt (μ := μs prog s) (qkOff prog s)) (refClaim _ refCol) (Mid := KeccakIn prog s)
    (In' := fun x col ↦ x.2.length = 64 → RingSlicesHold (s.τ 5) x col)
    (Out' := RingClaimHolds (s.τ 5)) (T := pubLead) rfl le_rfl
    (μBus_ne_zero prog s) (busDepth_leanIsa prog s) he.1 he.2.1 he.2.2.1 he.2.2.2.1
    he.2.2.2.2.1 he.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.1 he.2.2.2.2.2.2.2.2
    (fun _ ↦ leanVmHookSpec _ (leanIsaWith_conditions prog s _) input (verifierLayout prog s) _
      (publicInputDigest input) (candsStable_const _) (zeroOracle prog s) he.2.2.2.2.2.1
      (bytecode_length_leanIsa prog s) (logBytecode_le_μBus prog s))
    (tableFid_leanIsa_gen prog s input (publicInputDigest input))
    (fun q cl ↦ (Spec.exPre fun pt ↦ pubPart input (S := {q}) (Set.ncard_singleton q).le cl
      pt).mono
      (fun h hp ↦ tablePost_pubPre prog s (publicInputDigest input) _ input (CS prog s {q})
        (fun _ q' hq' _ hC ↦ by
          cases hC
          rw [Set.mem_singleton_iff.1 hq']
          exact Set.mem_singleton _) cl h hp)
      (fun _ _ ⟨_, pt, hout, hd⟩ hin ↦ hd q rfl (hin pt hout)) le_rfl le_rfl le_rfl)
    (Snark.M3.Generic.grindLead_le_of_discount he.2.1)
    (fun _ _ _ _ h ↦ by
      rw [m3Front_prog] at h
      exact ((moves_m3FrontProg _ _).after h).1)
    (ClaimReduction.TailCovers.of_le keccakLead_le_εmsg keccakLead_le_εmsg)
    ((keccakSub_sound prog s).comp (fun _ _ _ ↦ trivial) (toRingInput_sound prog s))
    (Ring.ringSwitchSound_holds (s.τ 5) τ)
    (fun y q h ↦ (ringSwitchClaim_holds_iff hl.placement hl.aligned hl.fits q y).1
      (h _ List.mem_cons_self))
    (max_le le_rfl zero_le) hτ

/-- **Every claim list the composition returns** has fewer than `maxStackedClaims` claims, of
multiaffine weights: at most `157` from the bus and the table, two public, one more from the
Keccak reduction, and the ring claim. -/
theorem retOK_leanVmLsi (layout : Verifier.Layout) (pd : Digest256) :
    RetOK (fun cs : List StackClaim ↦ cs.length < maxStackedClaims ∧
      ∀ c ∈ cs, IsMultiaffine layout.stackLog c.1) ((leanVmLsi layout pd).prog ()) := by
  have hm : RetOK (fun cl : List Verifier.ColumnClaim ↦ cl.length ≤ 159)
      ((Snark.M3.Generic.core (leanVmW pd) layout).prog ()) := m3Front_prog layout pd () ▸
    (retOK_busTable _ layout).bind fun cl hcl ↦ (retOK_publicInputPhase layout pd).bind
      fun pc hpc ↦ RetOK.ret (by rw [List.length_append]; omega)
  have hr : RetOK (fun x : (E × (List E → E)) × List Verifier.ColumnClaim ↦ x.2.length ≤ 160 ∧
      IsMultilinearFn layout.stackLog (ringSwitchClaim layout x.1.1 x.1.2).1)
      ((((Snark.M3.Generic.core (leanVmW pd) layout).prog ()).bind
        ((keccakSub layout).comp toRingInput).prog).bind
        (_root_.Pcs.ringReduction.frame (List Verifier.ColumnClaim)).prog) :=
    (hm.bind fun cl hcl ↦ (retOK_keccakPhase layout cl).bind fun r hr ↦
      RetOK.ret (Q := fun xw : (List E × List E) × List Verifier.ColumnClaim ↦
        xw.2.length ≤ 160) (show r.1.length ≤ 160 by omega)).bind fun xw hxw ↦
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

/-- **The composition's shape**: every claim list it may return has fewer than
`maxStackedClaims` claims, of multiaffine weights. -/
theorem leanVmLsi_shape (layout : Verifier.Layout) (pd : Digest256) :
    ∀ cs, ((leanVmLsi layout pd).prog ()).Returns cs →
      cs.length < maxStackedClaims ∧ ∀ c ∈ cs, IsMultiaffine layout.stackLog c.1 := fun cs h ↦
  have ⟨l, hl⟩ := h.exists_after
  retOK_leanVmLsi layout pd l cs hl

/-- **leanVM's polynomial IOP is knowledge sound** for the leanISA relation (`Sound.toReduction`):
every group within `εmsg`, lead `εmsg`, the follower's budget the opening's batching lead. -/
theorem leanVmLsi_reduction_sound (O : OpeningIface) (hs : s.Admissible prog) {ρ : ℕ}
    (hadm : Whir.Admissible (μs prog s) ρ) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).toReduction.Sound
      maxStackedClaims (μs prog s) (validOf prog input s) εmsg εmsg
      (eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :=
  ClaimReduction.Sound.toReduction
    (leanVmLsi_sound prog input s hs (by
      have h := ring_eps O hadm (J := maxStackedClaims) le_rfl
      rwa [Nat.cast_one, one_mul] at h))
    (leanVmLsi_shape _ _)

end

end LeanVM.Protocol.EndToEnd.Sound
