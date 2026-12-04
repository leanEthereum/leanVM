/-
  Zkvm.EndToEnd.Sound.Assemble

  The pieces of the whole leanVM verifier program's specification: the opening's interface, the
  program after the announced sizes, leanVM's reduction program and ring switching's group error.
-/

module

public import Zkvm.Verifier.Claims
public import Pcs.Rom.SpecRules.CommitStack
public import Snark.Compiler.Sound
public import Pcs.Bridge.StackedWhir
public import Zkvm.PcsBridge.ReadOod
public import Zkvm.EndToEnd.Sound.Moves
import Zkvm.EndToEnd.Sound.Runs
public import Zkvm.EndToEnd.Front.CommitInvalid
public import Zkvm.EndToEnd.Front.RingFidelity
import Zkvm.EndToEnd.Front.RingMultilinear
public import Zkvm.EndToEnd.Front.LayoutBridgeB
public import Pcs.Whir.Sound.Sumcheck
public import Pcs.Whir.Sound.Spec
public import Snark.Rom.SpecRules.Cert
import Zkvm.Extraction.Extractor
public import Zkvm.Extraction.Defs
public import Zkvm.FiatShamir.WithHash

/-!
# The pieces of the leanVM verifier's specification

What the specification of `verifyExecutionClaims ev bytecode publicInput` (`Zkvm.Verifier.Claims`, the claim-list form of `Zkvm/Statement/Verifier/Lib.lean`'s `verifyExecution`, equal to it by `verifyExecution_claims`) is built from; the specification itself (`realSpec`, `veSpec`, `leanVmCert`) is in `Zkvm/EndToEnd/Sound/Theorem.lean`, after leanVM's reduction is composed (`Zkvm/Piop/Compose.lean`).

* `OpeningIface`: the stacked opening, taken at the boundary as the statement's contract `Pcs.StackedOpeningSoundWith` with its threshold, list bound and extractor, and its specification on the ghost program returning its trace (`OpeningIface.stackedSpec`).
* `veBody`, `veBodyG`: `verify_execution` after the announced sizes (`verifyExecutionClaims_eq`), the second returning the opening's trace; the front phases `frontProg` (the bus, the table sumcheck, the public input and the Keccak reduction), and their moves.
* `leanVmReduce`: the front phases, then ring switching, returning the ring claim and the column claims on the stack; it is the program of leanVM's linear Σ-IOP `leanVmLsi` (`leanVmReduce_eq`).
* `ring_eps`: ring switching's sixteen challenges and the opening's `λ`, one group under the batching grind, within `2^-125` by `Pcs.StackedOpeningSoundWith.lambda_row`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  _root_.Pcs Snark Common.Parameters
open _root_.Pcs (Candidates eBatchOf)
open Pcs.Whir.Sound (G64 Moves discount_le grindingBits_le_sixtyFour moves_sumcheck)
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front Iop
open scoped ENNReal

@[expose] public section

/-! ## The opening's interface -/

/-- **What the assembly takes of the stacked opening**: a level-0 threshold, a list bound and an
extractor for which the statement's contract holds (`Pcs.StackedOpeningSoundWith`). -/
structure OpeningIface : Type where
  /-- Level 0's agreement threshold `A₀`. -/
  thr₀ : ℕ → ℕ → ℕ
  /-- Level 0's list bound. -/
  listMax₀ : ℕ → ℕ → ℕ
  /-- The opening's extractor, reading the history before the opening and its transcript. -/
  ext : Pcs.OpeningExtractor
  /-- The statement's contract. -/
  sound : Pcs.StackedOpeningSoundWith thr₀ listMax₀ ext

/-- **The opening as the compiler's polynomial commitment scheme**: stacked WHIR at the
interface's threshold, list bound and extractor. -/
noncomputable abbrev OpeningIface.pcs (O : OpeningIface) : Iop.PolyCommitment :=
  Pcs.stackedWhir O.thr₀ O.listMax₀ O.ext

/-- The opening's scheme is sound, by the statement's contract. -/
theorem OpeningIface.pcs_sound (O : OpeningIface) : O.pcs.Sound := Pcs.stackedWhir_sound O.sound

/-- The interface of an opening the statement's contract holds of, its threshold, list bound and
extractor chosen. -/
noncomputable def OpeningIface.ofSound (h : Pcs.StackedOpeningSound) : OpeningIface where
  thr₀ := h.choose
  listMax₀ := h.choose_spec.choose
  ext := h.choose_spec.choose_spec.choose
  sound := h.choose_spec.choose_spec.choose_spec

/-- **An accepting opening is good** on the history `h`, from the bad stacks `Bad`: for some
claims, `h` is a history `h₀` followed by a run `l` of the opening returning the trace `tr` on
the ghost program, and the extractor reads from `h₀` and `l` a candidate of the stack's word at
level 0's threshold that is not bad. -/
def OpeningIface.TraceGood (O : OpeningIface) (μ R : ℕ) (Bad : Column μ → Prop)
    (tr : Whir.Sound.WhirTrace) (h : List Ev) : Prop :=
  ∃ claims h₀ l, h = h₀ ++ l ∧
    (Whir.Sound.verifyStackedOpeningG μ R claims).after l = some (.ret tr) ∧
    ∃ W, firstWordC (commits h) = some W ∧
      ∃ q, O.ext μ R claims h₀ l = some q ∧ q ∈ Candidates μ R (O.thr₀ μ R) W ∧ ¬ Bad q

/-- **A good opening ends on a good candidate**: some candidate of the stack's word at level 0's
threshold is not bad. -/
theorem OpeningIface.traceGood_cands (O : OpeningIface) {μ R : ℕ} {Bad : Column μ → Prop}
    {tr : Whir.Sound.WhirTrace} {h : List Ev} (hg : O.TraceGood μ R Bad tr h) :
    ∃ W, firstWordC (commits h) = some W ∧ ∃ q ∈ Candidates μ R (O.thr₀ μ R) W, ¬ Bad q := by
  obtain ⟨-, -, -, -, -, W, hW, q, -, hq, hb⟩ := hg
  exact ⟨W, hW, q, hq, hb⟩

/-- **The stacked opening, on the ghost program returning its trace**: the statement's contract
at every start history (`Spec.exPre`), read on `verifyStackedOpeningG` (`Spec.ofMapRet`), with
the run that returned (`Spec.atStart`). -/
noncomputable def OpeningIface.stackedSpec (O : OpeningIface) {μ R : ℕ}
    (hadm : Whir.Admissible μ R) (claims : List StackClaim)
    (hcl : claims.length ≤ maxStackedClaims) (hma : ∀ c ∈ claims, IsMultiaffine μ c.1)
    (Bad : Column μ → Prop) :
    Spec (Whir.Sound.verifyStackedOpeningG μ R claims)
      (fun h ↦ Pcs.Pooled μ R (O.thr₀ μ R) claims Bad (commits h))
      (fun tr h ↦ O.TraceGood μ R Bad tr h) εmsg (eBatchOf claims.length (O.listMax₀ μ R)) 0 :=
  (Spec.exPre (ι := List Ev)
    (Pre := fun h₀ h ↦ h = h₀ ∧ Pcs.Pooled μ R (O.thr₀ μ R) claims Bad (commits h))
    (Post := fun tr h ↦ O.TraceGood μ R Bad tr h) fun h₀ ↦
    (Spec.atStart h₀ (Spec.ofMapRet (fun _ ↦ ())
      ((Classical.choice (O.sound.opening hadm claims hcl hma Bad h₀)).congr
        (Whir.Sound.verifyStackedOpeningG_unit μ R claims).symm))).mono (fun _ hp ↦ hp)
      (fun tr h hp ↦ by
        obtain ⟨⟨l, rfl, W, hW, q, hq, hc, hb⟩, l', hl', ha⟩ := hp
        obtain rfl := List.append_cancel_left hl'
        exact ⟨claims, h₀, l, rfl, ha, W, hW, q, hq, hc, hb⟩) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ ⟨h, rfl, hp⟩) (fun _ _ hp ↦ hp) le_rfl le_rfl le_rfl

/-! ## The front phases' interface -/

/-- The front phases after the OOD sample: the bus, the table sumcheck, the public input and the
Keccak reduction, returning the column claims left, and the point and slices of `q_keccak`. -/
def frontProg (ev : List K → List E → E → VerifierProgram Unit) (layout : Verifier.Layout)
    (publicInput : Digest256) : VerifierProgram (List Verifier.ColumnClaim × List E × List E) := do
  let bus ← verifyBusBalance ev layout
  let claims ← tablePhaseClaims layout bus
  let publicClaims ← publicInputPhase layout publicInput
  keccakPhaseClaims layout (claims ++ publicClaims)

section Sizes

variable (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)

/-- `q_keccak`'s offset on the verifier's layout. -/
abbrev qkOff : ℕ := (blocks prog s).offset (keccakBlock prog s)

end Sizes

/-! ## The program after the announced sizes -/

/-- `verify_execution` after the announced sizes `(layout, ρ)`. -/
def veBody (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) : VerifierProgram Unit := do
  commitStack layout.stackLog ρ
  let ood ← readOod layout.stackLog
  let (claims, keccakPoint, keccakSlices) ← frontProg ev layout publicInput
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  verifyStackedOpening layout.stackLog ρ
    (ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout) ++ [ood])

/-- `veBody`, returning the opening's trace. -/
def veBodyG (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) : VerifierProgram Whir.Sound.WhirTrace := do
  commitStack layout.stackLog ρ
  let ood ← readOod layout.stackLog
  let (claims, keccakPoint, keccakSlices) ← frontProg ev layout publicInput
  let (ringTarget, ringWeight) ← ringSwitch keccakPoint keccakSlices
  Whir.Sound.verifyStackedOpeningG layout.stackLog ρ
    (ringSwitchClaim layout ringTarget ringWeight :: claims.map (·.stackClaim layout) ++ [ood])

/-- The ghost body, its trace dropped, is the body. -/
theorem veBodyG_unit (ev : List K → List E → E → VerifierProgram Unit) (publicInput : Digest256)
    (layout : Verifier.Layout) (ρ : ℕ) :
    (veBodyG ev publicInput layout ρ).bind (fun _ ↦ VerifierProgram.ret ()) =
      veBody ev publicInput layout ρ := by
  simp only [veBodyG, veBody, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun ood ↦ ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun r ↦ ?_)
  obtain ⟨cl, kp, ks⟩ := r
  refine congrArg (VerifierProgram.bind _) (funext fun y ↦ ?_)
  obtain ⟨t, w⟩ := y
  exact Whir.Sound.verifyStackedOpeningG_unit _ _ _

/-- `verify_execution` is the announced sizes, then `veBody`. -/
theorem verifyExecutionClaims_eq (ev : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (publicInput : Digest256) :
    verifyExecutionClaims ev bytecode publicInput =
      readAnnouncedSizes bytecode >>= fun a ↦ match a with
        | (layout, ρ) => veBody ev publicInput layout ρ := by
  simp only [verifyExecutionClaims, veBody, frontProg, VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc]

/-! ## Moves of the claim-list phases -/

/- The phases' programs are large closed terms; `Moves` is kept folded so that elaborating a
rule's conclusion does not unfold the program it is about. -/
attribute [local irreducible] Moves

theorem moves_tableTermsClaims (cP fP point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E) (claims : List Verifier.ColumnClaim),
      Moves G64 False (fun _ ↦ True) (fun _ ↦ False)
        (tableTermsClaims cP fP point rows cursor final claims)
  | [], _, _, _ => Moves.pure trivial
  | _ :: rest, _, _, _ =>
    Moves.seq' (Moves.readN _) fun _ _ ↦ moves_tableTermsClaims cP fP point rest _ _ _

theorem moves_tableSumcheckClaims (heights : List ℕ) (busForms : List (List Form))
    (cP fP equalityPoint : List E) (target : E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False)
      (tableSumcheckClaims heights busForms cP fP equalityPoint target) := by
  unfold tableSumcheckClaims
  refine Moves.seq' (moves_sumcheck (by norm_num) _ _) fun r _ ↦ ?_
  obtain ⟨challenges, claim⟩ := r
  refine Moves.seq' (moves_tableTermsClaims _ _ _ _ _ _ _) fun r _ ↦ ?_
  obtain ⟨final, claims⟩ := r
  exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

theorem moves_tablePhaseClaims (layout : Verifier.Layout) (bus : BusResult) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (tablePhaseClaims layout bus) := by
  unfold tablePhaseClaims
  refine Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_sixtyFour (by decide))
    (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ ?_)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  dsimp only
  exact Moves.seq' (Q := fun _ ↦ True) (moves_tableSumcheckClaims _ _ _ _ _ _) fun _ _ ↦
    Moves.pure trivial

theorem moves_keccakPhaseClaims (layout : Verifier.Layout) (claims : List Verifier.ColumnClaim) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (keccakPhaseClaims layout claims) := by
  unfold keccakPhaseClaims
  refine Moves.seq' (Moves.require _) fun _ _ ↦ ?_
  dsimp only
  refine Moves.seq' (moves_verifyKeccak _ _ _) fun r _ ↦ ?_
  obtain ⟨outputs, point, slices⟩ := r
  exact Moves.pure trivial

/-! ## leanVM's polynomial IOP and its compilation -/

section Phases

variable (O : OpeningIface) {prog : LeanIsaProgram} {s : Sizes} {ρ : ℕ}

/-- The stack's variable count. -/
abbrev μs (prog : LeanIsaProgram) (s : Sizes) : ℕ := (verifierLayout prog s).stackLog

/-- **The valid stacks**: those satisfying the leanISA relation at sizes `s`. -/
abbrev validOf (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)
    (q : Column (μs prog s)) : Prop :=
  (leanIsaInstance prog s).toOracle.Holds input (toI prog s q)

/-- **The bad stacks**: those not satisfying the leanISA relation. -/
def badOf (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) (q : Column (μs prog s)) :
    Prop :=
  ¬ (leanIsaInstance prog s).toOracle.Holds input (toI prog s q)

/-- **leanVM's polynomial IOP, as a reduction**: the front phases (`frontProg`) and ring
switching, returning the ring claim and the column claims on the stack. -/
def leanVmReduce (ev : List K → List E → E → VerifierProgram Unit) (layout : Verifier.Layout)
    (publicInput : Digest256) : VerifierProgram (List StackClaim) :=
  (frontProg ev layout publicInput).bind fun r ↦ (ringSwitch r.2.1 r.2.2).bind fun y ↦
    .ret (ringSwitchClaim layout y.1 y.2 :: r.1.map (·.stackClaim layout))

/-- An accepting opening's trace is good from the bad stacks. -/
abbrev goodTr (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) (ρ : ℕ)
    (tr : Whir.Sound.WhirTrace) (h : List Ev) : Prop :=
  O.TraceGood (μs prog s) ρ (badOf prog input s) tr h

/-- The ring switch's returned claim is multilinear. -/
theorem ringSwitch_multilinear (layout : Verifier.Layout) (point sv : List E) :
    ∀ l y, (ringSwitch point sv).after l = some (.ret y) →
      IsMultilinearFn layout.stackLog (ringSwitchClaim layout y.1 y.2).1 := by
  have hm : Moves G64 False
      (fun y : E × (List E → E) ↦ ∃ cs, y.2 = fun r ↦ ringWeight point r cs)
      (fun _ ↦ False) (ringSwitch point sv) := by
    rw [Ring.ringSwitch_eq]
    exact Moves.bind (Moves.grindP fun _ ↦ by decide)
      (fun _ _ ↦ Moves.bind (Moves.sampleN 16) (fun _ _ ↦ Moves.ret ⟨_, rfl⟩) fun _ _ h ↦ h.elim)
      fun _ _ _ ↦ trivial
  intro l y hl
  obtain ⟨cs, hcs⟩ : ∃ cs, y.2 = fun r ↦ ringWeight point r cs := by
    have := hm.after hl
    unfold Moves at this
    exact this
  obtain ⟨t, w⟩ := y
  simp only at hcs
  subst hcs
  exact isMultilinearFn_ringSwitchClaim layout t point cs

/-- The ring's group error with the opening's `λ` is at most `2^-125` after the batch grind. -/
theorem ring_eps (hadm : Whir.Admissible (μs prog s) ρ) {J : ℕ} (hJ : J ≤ maxStackedClaims) :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.batchGrindingBits *
        (((1 : ℕ) : ℝ≥0∞) * (2 / Fintype.card E) + eBatchOf J (O.listMax₀ (μs prog s) ρ)) ≤
      εmsg := by
  have hrow := O.sound.lambda_row hadm
  have hsum : ((1 : ℕ) : ℝ≥0∞) * (2 / Fintype.card E) + eBatchOf J (O.listMax₀ (μs prog s) ρ) =
      ((2 + (J - 1) * O.listMax₀ (μs prog s) ρ : ℕ) : ℝ≥0∞) / Fintype.card E := by
    rw [eBatchOf, Nat.cast_one, one_mul, ENNReal.div_add_div_same, Nat.cast_add, Nat.cast_ofNat]
  rw [hsum]
  refine discount_le Whir.batchGrindingBits _ ?_
  have : (J - 1) * O.listMax₀ (μs prog s) ρ ≤ (maxStackedClaims - 1) * O.listMax₀ (μs prog s) ρ :=
    Nat.mul_le_mul_right _ (by omega)
  rcases Nat.eq_zero_or_pos (O.listMax₀ (μs prog s) ρ) with h0 | hpos
  · rw [h0, mul_zero, add_zero]
    exact Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : 1 ≤ Whir.batchGrindingBits + 3)
  · simp only [maxStackedClaims, Nat.reduceAdd, Nat.reduceSub] at hrow this
    omega

end Phases


end
end LeanVM.Protocol.EndToEnd.Sound
