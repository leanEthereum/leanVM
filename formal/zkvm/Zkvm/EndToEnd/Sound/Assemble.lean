/-
  Zkvm.EndToEnd.Sound.Assemble

  The specification of the whole leanVM verifier program, composed from the
  phase specifications, every verifier message held to `2^-125` after its grind, and the doom
  certificate it gives.
-/

module

public import Zkvm.Verifier.Claims
public import Pcs.FiatShamir.Compile.SpecRules.CommitStack
public import Snark.Compiler.Sound
public import Pcs.Bridge.StackedWhir
public import Zkvm.PcsBridge.ReadOod
public import Zkvm.EndToEnd.Sound.Moves
import Zkvm.EndToEnd.Sound.Runs
public import Zkvm.EndToEnd.Front.CommitDoom
public import Zkvm.EndToEnd.Front.RingFidelity
import Zkvm.EndToEnd.Front.RingMultilinear
public import Zkvm.EndToEnd.Front.LayoutBridgeB
public import Pcs.Whir.Sound.Sumcheck
public import Pcs.Whir.Sound.Spec
public import Snark.FiatShamir.Compile.SpecRules.Cert
import Zkvm.Extraction.Extractor
public import Zkvm.Extraction.Defs
public import Zkvm.FiatShamir.WithHash

/-!
# The specification of the leanVM verifier

`veSpec` is a specification of `verifyExecutionClaims ev bytecode publicInput`
(`Zkvm.Verifier.Claims`, the claim-list form of `Zkvm/Statement/Verifier/Lib.lean`'s
`verifyExecution`, equal to it by `verifyExecution_claims`) from no doom, rejecting where it returns
in doom, every group of challenges at most `εmsg = 2^-125` after the grind before it.

After the announced sizes (dead: no doom; unless the announced value is the verifier's layout at
admissible sizes `s` with an admissible WHIR shape, the rest is dead), `verify_execution` is the
polynomial IOP compiler's verifier (`Compiler.compile`, `veBody_eq_compile`) for stacked WHIR as
a polynomial commitment scheme (`Pcs.stackedWhir`, `Pcs/Bridge/StackedWhir.lean`) and
leanVM's reduction (`leanVmReduction`): the front phases, the bus, the table sumcheck, the public
input and the Keccak reduction (`frontProg`), then ring switching, returning the ring claim and the
column claims on the stack. Its specification (`realSpec`) is the compiler's
(`Snark/Compiler/Sound.lean`):

1. the stack's root (`rootSpec`), creating `Compiler.RootDoom`: the commitments are the root
   alone, of level 0's shape;
2. the root's OOD sample (`commitOodSpec`): after its grind, the point separates the candidates
   except with probability `C(L₀, 2)·μ/|E|` (`Pcs.StackedOpeningSoundWith.ood_row`), and then at
   most one candidate answers `y₀` (`oodCands`);
3. leanVM's reduction on the invalid candidate left (`leanVmReduction_sound`): the front phases
   (`FrontIface.frontSpec`, W3's) on that one candidate (`L₀ = 1`), ending in "it does not meet
   the column claims with true slices", then ring switching (`ringSpec`), its sixteen challenges
   and the opening's `λ` one group under the batching grind: `2/|E|` for the candidate and at most
   `(maxStackedClaims − 1)·L₀/|E|` for `λ`, within `2^-125` by
   `Pcs.StackedOpeningSoundWith.lambda_row` (`ring_eps`); the reduction's claims refute the
   candidate;
4. the stacked opening (`OpeningIface.stackedSpec`, the statement's contract, on the ghost program
   returning its trace), from `Pcs.Pooled`: every member of the level-0 list violates one of
   `ring :: claims ++ [ood]`, the one left by the OOD sample a front claim or the ring claim, every
   other the OOD claim (`exists_violated_of_ood`), sequenced by `Compiler.appendOpening`.

The same composition, read through the compiler's statement, is `veBody_rootedKnowledgeSound`:
leanVM's verifier after the announced sizes is an instance of `Compiler.CompiledKnowledgeSound`.

The opening is taken at the boundary as the structure `OpeningIface`, the statement's contract
`Pcs.StackedOpeningSoundWith` with its threshold, list bound and extractor, and the front phases'
specifications as `FrontIface`, in the shape W3 delivers; the assembly is proved against them.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop _root_.Pcs Iop.EndToEnd Iop.EndToEnd.Sound Pcs.EndToEnd Pcs.EndToEnd.Sound Snark Snark.EndToEnd.Sound
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front Iop.EndToEnd.Front Snark.EndToEnd.Front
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

/-- **After the front phases**: the point and slices have their lengths, the claims fit the
opening, and no candidate of `S` meets the column claims with true slices. -/
def FrontPost (S : Set (Column (verifierLayout prog s).stackLog))
    (r : List Verifier.ColumnClaim × List E × List E) (_ : List Ev) : Prop :=
  r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64 ∧ r.1.length ≤ maxStackedClaims - 2 ∧
    ∀ q ∈ S, ¬ (ColumnClaimsHold (verifierLayout prog s) r.1 q ∧
      ∀ i : Fin 64, sliceExt (s.τ 5) (qkAt (qkOff prog s) q) r.2.1 i = r.2.2.getD i 0)

end Sizes

/-- **What the assembly takes of the front phases** (W3's bus, table, public-input and Keccak
specifications composed): for admissible sizes and any finite candidate set of at most one stack,
from "a stack is committed and no candidate satisfies the relation" to `FrontPost`, lead at most
`εmsg` (the bus's fingerprint group, charged at the OOD answer's boundary when the bus does not
grind). -/
structure FrontIface (ev : List K → List E → E → VerifierProgram Unit) (prog : LeanIsaProgram)
    (input : PublicInput) (publicInput : Digest256) : Type where
  frontSpec : ∀ (s : Sizes) (ρ : ℕ), s.Admissible prog →
    Whir.Admissible (verifierLayout prog s).stackLog ρ →
    ∀ (S : Set (Column (verifierLayout prog s).stackLog)), S.Finite → S.ncard ≤ 1 →
    ∀ T : ℝ≥0∞, T ≤ εmsg →
    Spec (frontProg ev (verifierLayout prog s) publicInput)
      (fun h ↦ (∃ W, firstWord h = some W) ∧
        ∀ q ∈ S, ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q))
      (FrontPost prog s S) εmsg εmsg T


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

theorem moves_frontProg {ev : List K → List E → E → VerifierProgram Unit}
    (hb : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v)) (layout : Verifier.Layout)
    (publicInput : Digest256) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (frontProg ev layout publicInput) :=
  Moves.seq' (moves_verifyBusBalance hb layout) fun _ _ ↦
    Moves.seq' (moves_tablePhaseClaims _ _) fun _ _ ↦
      Moves.seq' (moves_publicInputPhase _ _) fun _ _ ↦ moves_keccakPhaseClaims _ _

/-! ## leanVM's polynomial IOP and its compilation -/

section Phases

variable (O : OpeningIface) {ev : List K → List E → E → VerifierProgram Unit}
  {prog : LeanIsaProgram} {input : PublicInput} {pd : Digest256} (F : FrontIface ev prog input pd)
  {s : Sizes} {ρ : ℕ}

/-- The stack's variable count. -/
abbrev μs (prog : LeanIsaProgram) (s : Sizes) : ℕ := (verifierLayout prog s).stackLog

/-- **The valid stacks**: those satisfying the leanISA relation at sizes `s`. -/
abbrev validOf (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)
    (q : Column (μs prog s)) : Prop :=
  M3Holds (leanIsaInstance prog s) input (toI prog s q)

/-- **The bad stacks**: those not satisfying the leanISA relation. -/
def badOf (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) (q : Column (μs prog s)) :
    Prop :=
  ¬ M3Holds (leanIsaInstance prog s) input (toI prog s q)

/-- **leanVM's polynomial IOP, as a reduction**: the front phases (`frontProg`) and ring
switching, returning the ring claim and the column claims on the stack. -/
def leanVmReduce (ev : List K → List E → E → VerifierProgram Unit) (layout : Verifier.Layout)
    (publicInput : Digest256) : VerifierProgram (List StackClaim) :=
  (frontProg ev layout publicInput).bind fun r ↦ (ringSwitch r.2.1 r.2.2).bind fun y ↦
    .ret (ringSwitchClaim layout y.1 y.2 :: r.1.map (·.stackClaim layout))

theorem moves_leanVmReduce
    (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (layout : Verifier.Layout) (publicInput : Digest256) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (leanVmReduce ev layout publicInput) :=
  Moves.bind (moves_frontProg hev layout publicInput)
    (fun r _ ↦ Moves.bind (moves_ringSwitch r.2.1 r.2.2) (fun _ _ ↦ Moves.ret trivial)
      fun _ _ h ↦ h.elim) fun _ _ h ↦ h.elim

/-- **leanVM's reduction**, scalar-only as it touches no commitment (`Moves.scalarOnly`). -/
def leanVmReduction (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (layout : Verifier.Layout) (publicInput : Digest256) : Iop.Reduction where
  prog := leanVmReduce ev layout publicInput
  scalarOnly := (moves_leanVmReduce hev layout publicInput).scalarOnly

/-- The ring claim's reading on a candidate. -/
def ringRC (prog : LeanIsaProgram) (s : Sizes) (r : E × (List E → E)) (q : Column (μs prog s)) :
    Prop :=
  StackClaim.Holds (μs prog s) (ringSwitchClaim (verifierLayout prog s) r.1 r.2) q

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

open Classical in
/-- **Ring switching after the front phases' result `r`**, on a set `S` of at most one stack:
from `FrontPost` to the reduction's claims, the ring claim first, some of which is false of every
stack of `S`. The ring's sixteen challenges and the opening's `λ` are one group, the follower's
lead `T` at most `λ`'s for `maxStackedClaims` claims. -/
noncomputable def ringClaimsPart (hadm : Whir.Admissible (μs prog s) ρ)
    (S : Set (Column (μs prog s))) (hS : S.Finite) (hS1 : S.ncard ≤ 1) {T : ℝ≥0∞}
    (hT : T ≤ eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ))
    (r : List Verifier.ColumnClaim × List E × List E) :
    Spec ((ringSwitch r.2.1 r.2.2).bind fun y ↦
        .ret (ringSwitchClaim (verifierLayout prog s) y.1 y.2 ::
          r.1.map (·.stackClaim (verifierLayout prog s))))
      (FrontPost prog s S r)
      (fun cs _ ↦ cs.length < maxStackedClaims ∧ (∀ c ∈ cs, IsMultiaffine (μs prog s) c.1) ∧
        Iop.Refutes (μs prog s) S cs) εmsg 0 T :=
  if hr : r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64 ∧ r.1.length ≤ maxStackedClaims - 2 then
    have hsv : List.ofFn (fun i : Fin 64 ↦ r.2.2.getD i 0) = r.2.2 := by
      apply List.ext_getElem (by simp [hr.2.1])
      intro i h1 h2
      rw [List.getElem_ofFn]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    ((Spec.retInv
      ((ringSpec S (fun q ↦ ColumnClaimsHold (verifierLayout prog s) r.1 q)
        (fun q i ↦ sliceExt (s.τ 5) (qkAt (qkOff prog s) q) r.2.1 i) (fun i ↦ r.2.2.getD i 0)
        (ringRC prog s) (ringClaimBad_stack (ringLayoutHyp_verifierLayout prog s) hr.1 _) hS hS1
        (by simpa using div_card_lt_one (N := 2) (by norm_num))
        (le_trans (by gcongr) (ring_eps O hadm (J := maxStackedClaims) le_rfl))).congr
          (by rw [hsv]))
      _ (ringSwitch_multilinear (verifierLayout prog s) r.2.1 r.2.2)).mono
      (Pre' := FrontPost prog s S r)
      (fun _ hp q hq hG ↦ hp.2.2.2 q hq ⟨hG.1, fun i ↦ congrFun hG.2 i⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun y ↦
      (Spec.ret (Post := fun cs _ ↦ cs.length < maxStackedClaims ∧
          (∀ c ∈ cs, IsMultiaffine (μs prog s) c.1) ∧ Iop.Refutes (μs prog s) S cs)
        (εmax := εmsg) (T := T) _).mono
        (fun _ hp ↦ by
          obtain ⟨hring, hml⟩ := hp
          refine ⟨by
              have := hr.2.2
              simp only [List.length_cons, List.length_map, maxStackedClaims] at this ⊢
              omega,
            fun c hc ↦ ?_, fun q hq ↦ ?_⟩
          · rcases List.mem_cons.1 hc with rfl | hc
            · exact isMultiaffine_of_multilinear hml
            · obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
              exact isMultiaffine_eqEval_any _ _
          · by_contra hn
            push Not at hn
            exact hring q hq ⟨fun c hc ↦ hn _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)),
              hn _ List.mem_cons_self⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else Spec.dead.mono (fun _ hp ↦ hr ⟨hp.1, hp.2.1, hp.2.2.1⟩) (fun _ _ h ↦ h) le_rfl
    le_rfl le_rfl

/-- **leanVM's reduction on a set `S` of at most one invalid stack**: the front phases
(`FrontIface.frontSpec`), then ring switching, from any history after a commitment to claims some
of which is false of every stack of `S`. -/
noncomputable def leanVmReduceSpec (hs : s.Admissible prog)
    (hadm : Whir.Admissible (μs prog s) ρ) (S : Set (Column (μs prog s))) (hS : S.Finite)
    (hS1 : S.ncard ≤ 1) (hbad : ∀ q ∈ S, ¬ validOf prog input s q) {T : ℝ≥0∞}
    (hT : T ≤ eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :
    Spec (leanVmReduce ev (verifierLayout prog s) pd) (fun h ↦ commits h ≠ [])
      (fun cs _ ↦ cs.length < maxStackedClaims ∧ (∀ c ∈ cs, IsMultiaffine (μs prog s) c.1) ∧
        Iop.Refutes (μs prog s) S cs) εmsg εmsg T :=
  ((F.frontSpec s ρ hs hadm S hS hS1 0 zero_le).mono (Pre' := fun h ↦ commits h ≠ [])
      (fun h hp ↦ ⟨by
        rcases hc : commits h with _ | ⟨c, cs⟩
        · exact absurd hc hp
        · exact ⟨c.2.2, by simp [firstWord, hc]⟩, hbad⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun r ↦
    ringClaimsPart O hadm S hS hS1 hT r

include F in
/-- **leanVM's reduction is knowledge sound** for the leanISA relation: every group within
`εmsg`, lead `εmsg`, the follower's budget the opening's batching lead. -/
theorem leanVmReduction_sound
    (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) :
    (leanVmReduction hev (verifierLayout prog s) pd).Sound maxStackedClaims (μs prog s)
      (validOf prog input s) εmsg εmsg (eBatchOf maxStackedClaims (O.listMax₀ (μs prog s) ρ)) :=
  fun S hS hS1 hbad _ hT ↦ ⟨leanVmReduceSpec O F hs hadm S hS hS1 hbad hT⟩

/-- **The ghost body is the compiled run up to the opening, then the ghost opening**, for
stacked WHIR at any threshold, list bound and extractor (the program reads none of them). -/
theorem veBodyG_eq (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (thr listMax : ℕ → ℕ → ℕ) (ext : Pcs.OpeningExtractor) (layout : Verifier.Layout) (ρ : ℕ) :
    veBodyG ev pd layout ρ = Snark.openingClaims (Pcs.stackedWhir thr listMax ext)
      (leanVmReduction hev layout pd) layout.stackLog ρ >>=
        Whir.Sound.verifyStackedOpeningG layout.stackLog ρ := by
  simp only [veBodyG, Snark.openingClaims, Pcs.stackedWhir, ← Pcs.readOod_eq_oodSample,
    leanVmReduction, leanVmReduce, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The body after the announced sizes is the compiled IOP** of leanVM's reduction with stacked
WHIR (`Compiler.compile`), at any threshold, list bound and extractor. -/
theorem veBody_eq_compile
    (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (thr listMax : ℕ → ℕ → ℕ) (ext : Pcs.OpeningExtractor) (layout : Verifier.Layout) (ρ : ℕ) :
    veBody ev pd layout ρ = Snark.compile (Pcs.stackedWhir thr listMax ext)
      (leanVmReduction hev layout pd) layout.stackLog ρ := by
  rw [← veBodyG_unit, veBodyG_eq hev thr listMax ext]
  simp only [Snark.compile, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  exact congrArg (VerifierProgram.bind _)
    (funext fun _ ↦ Whir.Sound.verifyStackedOpeningG_unit _ _ _)

/-- **`verify_execution` after the announced sizes, at admissible sizes**: the compiled run up to
the opening (`Compiler.prefixSpec` for stacked WHIR: the root, its OOD sample, leanVM's reduction
on the invalid candidate left), then the ghost opening (`Compiler.appendOpening`). -/
noncomputable def realSpec
    (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) :
    Spec (veBodyG ev pd (verifierLayout prog s) ρ) (fun _ ↦ False) (goodTr O prog input s ρ) εmsg
      0 0 :=
  (Snark.appendOpening O.pcs_sound (X := fun _ _ ↦ True)
    (Whir.Sound.verifyStackedOpeningG (μs prog s) ρ)
    ((Snark.prefixSpec O.pcs_sound hadm (leanVmReduction hev (verifierLayout prog s) pd)
      (leanVmReduction_sound O F hev hs hadm) le_rfl le_rfl).mono (fun _ h ↦ h)
      (fun _ _ h ↦ ⟨h, trivial⟩) le_rfl le_rfl le_rfl)
    (fun cs hf ↦ (O.stackedSpec hadm cs hf.1 hf.2 (badOf prog input s)).mono (fun _ hp ↦ hp.1)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl) le_rfl).congr
    (veBodyG_eq hev O.thr₀ O.listMax₀ O.ext _ ρ).symm

include F in
/-- **leanVM instantiates the polynomial IOP compiler**: at admissible sizes, `verify_execution`
after the announced sizes is the compiled IOP of leanVM's reduction with stacked WHIR, knowledge
sound from the root with every group within `2^-125`, the composed extractor returning a candidate
of the root's word satisfying the leanISA relation (`Compiler.compiledKnowledgeSound_holds`). -/
theorem veBody_rootedKnowledgeSound
    (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))
    (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) :
    Snark.RootedKnowledgeSound O.pcs (veBody ev pd (verifierLayout prog s) ρ) (μs prog s) ρ
      (Snark.ExtractsValid O.pcs (leanVmReduction hev (verifierLayout prog s) pd) (μs prog s) ρ
        (validOf prog input s)) εmsg := by
  rw [veBody_eq_compile hev O.thr₀ O.listMax₀ O.ext]
  exact Snark.compiledKnowledgeSound_holds O.pcs O.pcs_sound hadm _ _ εmsg εmsg
    (leanVmReduction_sound O F hev hs hadm) le_rfl le_rfl

end Phases

/-! ## The whole program -/

section Whole

variable (O : OpeningIface) {ev : List K → List E → E → VerifierProgram Unit}
  {prog : LeanIsaProgram} {input : PublicInput} {pd : Digest256} (F : FrontIface ev prog input pd)
  (hev : ∀ w p v, Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (ev w p v))

/-- The announced value is at admissible sizes. -/
def AdmAt (prog : LeanIsaProgram) (a : Verifier.Layout × ℕ) : Prop :=
  ∃ s, a.1 = verifierLayout prog s ∧ s.Admissible prog ∧ Whir.Admissible a.1.stackLog a.2

open Classical in
/-- **An accepting run's data is good**: at admissible announced sizes, the opening's trace is
good from the stacks that do not satisfy the relation at those sizes. -/
def GoodAt (prog : LeanIsaProgram) (input : PublicInput) (a : Verifier.Layout × ℕ)
    (tr : Whir.Sound.WhirTrace) (h : List Ev) : Prop :=
  ∃ ha : AdmAt prog a, O.TraceGood (μs prog ha.choose) a.2 (badOf prog input ha.choose) tr h

open Classical in
/-- `verify_execution` after the announced value `a`: `realSpec` at admissible sizes, dead
otherwise. -/
noncomputable def bodySpec (a : Verifier.Layout × ℕ) :
    Spec (veBodyG ev pd a.1 a.2) (fun _ ↦ False) (fun tr h ↦ GoodAt O prog input a tr h)
      εmsg 0 0 :=
  if h : AdmAt prog a then
    ((realSpec O F (s := h.choose) (ρ := a.2) hev h.choose_spec.2.1
      (by rw [μs, ← h.choose_spec.1]; exact h.choose_spec.2.2)).congr
      (congrArg (fun l ↦ veBodyG ev pd l a.2) h.choose_spec.1.symm)).mono (fun _ h ↦ h)
      (fun _ _ hg ↦ ⟨h, hg⟩) le_rfl le_rfl le_rfl
  else Spec.dead

/-- At admissible announced sizes, `bodySpec`'s doom is `realSpec`'s at the chosen sizes. -/
theorem bodySpec_D (a : Verifier.Layout × ℕ) (h : AdmAt prog a) :
    (bodySpec O F hev a).D = (realSpec O F (s := h.choose) (ρ := a.2) hev h.choose_spec.2.1
      (by rw [μs, ← h.choose_spec.1]; exact h.choose_spec.2.2)).D := by
  unfold bodySpec
  simp only [h, ↓reduceDIte]
  exact (Spec.mono_D _ _ _ _ _ _).trans (Spec.congr_D _ _)

/-- `verify_execution` on the claim-list form, returning the announced value and the opening's
trace. -/
def verifyExecutionClaimsG (ev : List K → List E → E → VerifierProgram Unit) (bytecode : List K)
    (pd : Digest256) : VerifierProgram ((Verifier.Layout × ℕ) × Whir.Sound.WhirTrace) :=
  (readAnnouncedSizes bytecode).bind fun a ↦ (veBodyG ev pd a.1 a.2).bind fun tr ↦
    VerifierProgram.ret (a, tr)

theorem verifyExecutionClaimsG_unit (ev : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (pd : Digest256) :
    (verifyExecutionClaimsG ev bytecode pd).bind (fun _ ↦ VerifierProgram.ret ()) =
      verifyExecutionClaims ev bytecode pd := by
  rw [verifyExecutionClaimsG, verifyExecutionClaims_eq]
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  refine congrArg (VerifierProgram.bind _) (funext fun a ↦ ?_)
  obtain ⟨layout, ρ⟩ := a
  exact veBodyG_unit ev pd layout ρ

/-- **The specification of `verify_execution`**, on the claim-list form, returning its data. -/
noncomputable def veSpec (bytecode : List K) :
    Spec (verifyExecutionClaimsG ev bytecode pd) (fun _ ↦ False)
      (fun d h ↦ GoodAt O prog input d.1 d.2 h) εmsg 0 0 :=
  (readSizesSpec bytecode (fun _ _ ↦ False)).bind' fun a ↦
    (bodySpec O F hev a).bind' fun tr ↦
      Spec.ret (Post := fun d h ↦ GoodAt O prog input d.1 d.2 h) (a, tr)

end Whole

/-! ## The leanVM verifier and its certificate -/

section Program

variable (O : OpeningIface) {prog : LeanIsaProgram} {input : PublicInput} {pd : Digest256}
  (F : FrontIface computedBytecodeValue prog input pd)

/-- The leanVM verifier program, returning its verdict and its data. -/
def leanVmProgramG (bytecode : List K) (pd : Digest256) :
    VerifierProgram (Bool × ((Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)) :=
  (verifyExecutionClaimsG computedBytecodeValue bytecode pd).bind fun d ↦ VerifierProgram.ret (true, d)

theorem leanVmProgramG_eq (bytecode : List K) (pd : Digest256) :
    (leanVmProgramG bytecode pd).bind (fun r ↦ VerifierProgram.ret r.1) =
      leanVmVerifierProgram bytecode pd := by
  rw [leanVmProgram_eq, ← verifyExecutionClaimsG_unit, leanVmProgramG]
  simp only [VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **An accepting run is good**: wherever the leanVM verifier accepts after a history, the
data its ghost returns there is good. -/
def GoodRun (bytecode : List K) (pd : Digest256) (h : List Ev) : Prop :=
  ∀ d, (leanVmProgramG bytecode pd).after h = some (.ret (true, d)) →
    GoodAt O prog input d.1 d.2 h

/-- **The specification of the leanVM verifier program**: from no doom, every group at most
`2^-125` after its grind, lead `0`, and an accepting return in doom is a good run. -/
@[irreducible] noncomputable def leanVmSpec (bytecode : List K) :
    Spec (leanVmVerifierProgram bytecode pd) (fun _ ↦ False)
      (fun b h ↦ b = false ∨ GoodRun O (prog := prog) (input := input) bytecode pd h) εmsg 0 0 :=
  (Spec.anchor ((veSpec O F moves_computedBytecodeValue bytecode).bind' fun d ↦
    Spec.ret (Post := fun r h ↦ GoodAt O prog input r.2.1 r.2.2 h) (T := 0)
      (true, d)) |>.bind' fun r ↦
    (Spec.ret (Post := fun b h ↦ b = false ∨ GoodRun O (prog := prog) (input := input) bytecode pd h)
      (T := 0) r.1).mono (fun h hp ↦ Or.inr fun d hd ↦ by
        unfold leanVmProgramG at hd
        have h2 := hp.2
        simp only [VerifierProgram.bind_eq] at h2
        rw [h2] at hd
        obtain rfl := (VerifierProgram.ret.inj (Option.some.inj hd))
        exact hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).congr (leanVmProgramG_eq bytecode pd)

theorem verifyExecutionClaimsG_ne_ret (bytecode : List K) (pd : Digest256)
    (d : (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace) :
    verifyExecutionClaimsG computedBytecodeValue bytecode pd ≠ .ret d := by
  intro h
  obtain ⟨a, ha, -⟩ := bind_eq_ret_iff h
  exact readSizes_ne_ret bytecode a ha

theorem leanVmProgramG_ne_ret (bytecode : List K) (pd : Digest256)
    (r : Bool × (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace) :
    (verifyExecutionClaimsG computedBytecodeValue bytecode pd).bind
      (fun d ↦ VerifierProgram.ret (true, d)) ≠ .ret r := by
  intro h
  obtain ⟨d, hd, -⟩ := bind_eq_ret_iff h
  exact verifyExecutionClaimsG_ne_ret bytecode pd d hd

/-- Doom never holds at the empty history: the announced sizes are not at stake. -/
theorem leanVmSpec_D_nil (bytecode : List K) : ¬ (leanVmSpec O F bytecode).D [] [] := by
  intro hD
  rw [leanVmSpec] at hD
  erw [Spec.congr_D] at hD
  exact ((Spec.bindD_none
    (retSplit_eq_none_of_after rfl (leanVmProgramG_ne_ret bytecode pd))).1 hD).2.2 rfl

/-- **The doom certificate of the leanVM verifier**, accepting from doom only good runs. -/
noncomputable def leanVmCert (bytecode : List K) :
    CertG (leanVmVerifierProgram bytecode pd) (GoodRun O (prog := prog) (input := input) bytecode pd) :=
  (leanVmSpec O F bytecode).toCertG

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group (`2^-min(b, 64)`), is at most `2^-125`, the random-oracle theorem's hypothesis. -/
theorem leanVmCert_bound (bytecode : List K) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (leanVmCert O F bytecode).ε h ≤ εmsg := by
  by_cases hr : (leanVmVerifierProgram bytecode pd).Reachable h
  · rw [min_eq_left (grindBits_le_of_reachable _ _ hr)]
    exact Spec.toCertG_bound _ (fun hD ↦ absurd hD (leanVmSpec_D_nil O F bytecode)) h
  · change (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ εmsg
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

end Program

end
end LeanVM.Protocol.EndToEnd.Sound
