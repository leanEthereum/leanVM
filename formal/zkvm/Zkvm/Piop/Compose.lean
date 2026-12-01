/-
  Zkvm.Piop.Compose

  leanVM's polynomial IOP as a composition of claim reductions: the M3 front, the Keccak
  reduction, ring switching on `q_keccak`'s words, and stacking; its program is the verifier's,
  and its soundness and shape are the polynomial IOP's.
-/

module

public import Zkvm.Piop.Reductions
public import Pcs.Ring.Reduction
public import Iop.Interface.ClaimReduction.Comp
public import Iop.Interface.ClaimReduction.ToReduction

/-!
# leanVM's polynomial IOP as a composition

`leanVmLsi layout pd : LinearSigmaIop Unit` is the M3 front (`m3Front`), then the Keccak reduction (`keccakSub`), then its result read as ring switching's statement with the claims left carried (`toRingInput`), then ring switching (`Pcs.ringReduction`) beside them (`ringStep`, `ClaimReduction.frame`), then stacking with the ring claim first (`stackRing`):

* `leanVmReduce_eq`: its program is the verifier's reduction `leanVmReduce` (the front phases, ring switching, the stacked claims), an equality of programs; so `verify_execution` after the announced sizes is the compiled IOP of `(leanVmLsi layout pd).toReduction` (`veBody_eq_compile`).
* `leanVmLsi_sound`: at the verifier's layout of admissible sizes, after any commitment, it is sound from the valid stacks to the stack claims, lead and every round within `εmsg`, for any follower's allowance `τ` that ring switching's group covers, `2^-13 · (2/|E| + τ) ≤ εmsg`. The pieces meet at their relations (`Sound.comp`): `KeccakIn`, `KeccakOutR` (implied by ring switching's input `RingIn`, `keccakOutR_of_ringIn`), `RingIn`, `RingOut` (implied by stacking's input, `ringSwitchClaim_holds_iff`); ring switching's relations are read on `q_keccak`'s words of the stack (`qkAt`, `Sound.comap`) and carry the column claims (`Sound.frame`).
* `leanVmLsi_shape`: every claim list it returns has fewer than `maxStackedClaims` claims, of multiaffine weights.
* `leanVmLsi_reduction_sound`: as a polynomial IOP (`Sound.toReduction`), knowledge sound for the stacked opening `O`'s batching lead, through `ring_eps`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Iop.EndToEnd
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open _root_.Pcs Pcs.Parameters Pcs.EndToEnd.Sound Snark.EndToEnd.Front Snark.EndToEnd.Sound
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

/-- **Ring switching beside the claims left.** -/
def ringStep : ClaimReduction ((List E × List E) × List Verifier.ColumnClaim)
    ((E × (List E → E)) × List Verifier.ColumnClaim) :=
  _root_.Pcs.ringReduction.frame (List Verifier.ColumnClaim)

/-- **leanVM's polynomial IOP as a linear Σ-IOP**: the M3 front, the Keccak reduction, ring
switching beside the claims left, and stacking with the ring claim first. -/
def leanVmLsi (layout : Verifier.Layout) (pd : Digest256) : LinearSigmaIop Unit :=
  ((((m3Front layout pd).comp (keccakSub layout)).comp toRingInput).comp ringStep).comp
    (stackRing layout)

/-- **The composition's program is the verifier's reduction.** -/
theorem leanVmReduce_eq (layout : Verifier.Layout) (pd : Digest256) :
    leanVmReduce computedBytecodeValue layout pd = (leanVmLsi layout pd).prog () := by
  simp only [leanVmLsi, ClaimReduction.comp, ClaimReduction.pure, ClaimReduction.frame,
    m3Front_prog, m3FrontProg, keccakSub, toRingInput, ringStep, _root_.Pcs.ringReduction, stackRing,
    leanVmReduce, frontProg, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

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

/-- **Ring switching's output relation at leanVM**: the weighted claim holds of `q_keccak`'s words
of the stack, and the claims carried hold of the stack. -/
def RingOut (y : (E × (List E → E)) × List Verifier.ColumnClaim) (q : Column (μs prog s)) :
    Prop :=
  RingClaimHolds (s.τ 5) y.1 (qkAt (qkOff prog s) q) ∧
    ColumnClaimsHold (verifierLayout prog s) y.2 q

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

/-- **Ring switching beside the claims left is sound** in every context, on `q_keccak`'s words of
the stack (`Pcs.ringSwitchSound_holds`, pulled back along `qkAt`, framed with the claims). -/
theorem ringStep_sound (τ : ℝ≥0∞) :
    ringStep.Sound (fun _ ↦ True) (RingIn prog s) (RingOut prog s) 0
      ((2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * (2 / Fintype.card E + τ)) τ :=
  ((Ring.ringSwitchSound_holds (s.τ 5) τ).comap
    (qkAt (μ := μs prog s) (qkOff prog s))).frame (ColumnClaimsHold (verifierLayout prog s))

/-- **Stacking with the ring claim is sound** from ring switching's output relation: the ring claim
on the stack is the weighted claim on `q_keccak`'s words (`ringSwitchClaim_holds_iff`). -/
theorem stackStep_sound (τ : ℝ≥0∞) :
    (stackRing (verifierLayout prog s)).Sound (fun _ ↦ True) (RingOut prog s)
      (StackClaims (μs prog s)) τ 0 τ :=
  have hl := ringLayoutHyp_verifierLayout prog s
  (stackRing_sound (verifierLayout prog s) τ).mono (fun _ h ↦ h)
    (fun y q h ↦ ⟨(ringSwitchClaim_holds_iff hl.placement hl.aligned hl.fits q y.1).1 h.1, h.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Soundness -/

/-- The context of a history after a commitment is kept by every extension. -/
theorem commits_ne_nil_append {h : List Ev} (l : List Ev) (hc : commits h ≠ []) :
    commits (h ++ l) ≠ [] := by
  rw [commits_append]
  exact fun he ↦ hc (List.append_eq_nil_iff.1 he).1

/-- **leanVM's linear Σ-IOP is sound** at the verifier's layout of admissible sizes, after any
commitment, from the valid stacks to the stack claims: lead and every round within `εmsg`, for a
follower's allowance `τ` that ring switching's group covers. -/
theorem leanVmLsi_sound (hs : s.Admissible prog) {τ : ℝ≥0∞}
    (hτ : (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits * (2 / Fintype.card E + τ) ≤ εmsg) :
    (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).Sound (fun h ↦ commits h ≠ [])
      (fun _ q ↦ validOf prog input s q) (StackClaims (μs prog s)) εmsg εmsg τ :=
  have hC : ∀ h l, commits h ≠ [] → commits (h ++ l) ≠ [] := fun _ l hc ↦
    commits_ne_nil_append l hc
  ((((m3Front_sound prog input s hs).comp hC
    ((keccakSub_sound prog s).ctx fun _ _ ↦ trivial)).comp hC
    ((toRingInput_sound prog s).ctx fun _ _ ↦ trivial)).comp hC
    ((ringStep_sound prog s τ).ctx fun _ _ ↦ trivial)).comp hC
    ((stackStep_sound prog s τ).ctx fun _ _ ↦ trivial) |>.mono (fun _ h ↦ h) (fun _ _ h ↦ h)
    (fun _ _ h ↦ h) le_rfl (max_le (max_le (max_le (max_le le_rfl le_rfl) zero_le) hτ) zero_le)
    le_rfl

/-- **Every claim list the composition returns** has fewer than `maxStackedClaims` claims, of
multiaffine weights: at most `157` from the bus and the table, two public, one more from the
Keccak reduction, and the ring claim. -/
theorem retOK_leanVmLsi (layout : Verifier.Layout) (pd : Digest256) :
    RetOK (fun cs : List StackClaim ↦ cs.length < maxStackedClaims ∧
      ∀ c ∈ cs, IsMultiaffine layout.stackLog c.1) ((leanVmLsi layout pd).prog ()) := by
  have hm : RetOK (fun cl : List Verifier.ColumnClaim ↦ cl.length ≤ 159)
      ((m3Front layout pd).prog ()) := m3Front_prog layout pd ▸
    (retOK_busTable _ layout).bind fun cl hcl ↦ (retOK_publicInputPhase layout pd).bind
      fun pc hpc ↦ RetOK.ret (by rw [List.length_append]; omega)
  have hk : RetOK (fun r : List Verifier.ColumnClaim × List E × List E ↦ r.1.length ≤ 160)
      (((m3Front layout pd).prog ()).bind (keccakPhaseClaims layout)) :=
    hm.bind fun cl hcl ↦ (retOK_keccakPhase layout cl).mono fun _ hr ↦ by omega
  have hr : RetOK (fun x : (E × (List E → E)) × List Verifier.ColumnClaim ↦ x.2.length ≤ 160 ∧
      IsMultilinearFn layout.stackLog (ringSwitchClaim layout x.1.1 x.1.2).1)
      (((((m3Front layout pd).prog ()).bind (keccakPhaseClaims layout)).bind
        (toRingInput.prog)).bind ringStep.prog) :=
    (hk.bind fun r hr ↦ RetOK.ret (Q := fun xw : (List E × List E) × List Verifier.ColumnClaim ↦
      xw.2.length ≤ 160) hr).bind fun xw hxw ↦
      (show RetOK _ (ringSwitch xw.1.1 xw.1.2) from ringSwitch_multilinear layout _ _).bind
        fun y hy ↦ RetOK.ret ⟨hxw, hy⟩
  refine hr.bind fun x hx ↦ RetOK.ret ⟨?_, fun c hc ↦ ?_⟩
  · simp only [List.length_cons, List.length_map, maxStackedClaims]
    omega
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact isMultiaffine_of_multilinear hx.2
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
