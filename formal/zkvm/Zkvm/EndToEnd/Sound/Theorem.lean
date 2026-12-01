/-
  Zkvm.EndToEnd.Sound.Theorem

  The specification of the whole leanVM verifier program, every verifier message held to `2^-125`
  after its grind, its doom certificate, and knowledge soundness in the random-oracle model.
-/

module

public import Zkvm.EndToEnd.Complete.BusLayout
public import Zkvm.Piop.Compose
import Zkvm.Extraction.Extractor
public import Zkvm.EndToEnd.Sound.Assemble
public import Zkvm.EndToEnd.Front.TableFidLeanIsa
public import Zkvm.EndToEnd.Front.KeccakBridge
public import Zkvm.EndToEnd.Front.PubPhase
public import Zkvm.EndToEnd.Complete.Public
import Zkvm.Verifier.Claims
import Zkvm.EndToEnd.Sound.Runs
import Pcs.Whir.Params.Opening
public import Zkvm.EndToEnd.Front.LayoutSizes
import Pcs.Whir.Complete.Opening
public import Zkvm.Verifier.Cost
public import Zkvm.FiatShamir.WithHash
import Zkvm.Extraction.Defs
import Snark.FiatShamir.Compile.Prover

open Iop Iop.EndToEnd.Sound Pcs Pcs.EndToEnd Pcs.EndToEnd.Sound Snark Snark.EndToEnd.Sound


-- Zkvm/EndToEnd/Sound/Assemble.lean: the specification of the whole program
section

/-!
# The specification of the leanVM verifier

`veSpec` is a specification of `verifyExecutionClaims computedBytecodeValue bytecode publicInput`
(`Zkvm.Verifier.Claims`, the claim-list form of `Zkvm/Statement/Verifier/Lib.lean`'s
`verifyExecution`, equal to it by `verifyExecution_claims`) from no doom, rejecting where it returns
in doom, every group of challenges at most `εmsg = 2^-125` after the grind before it.

After the announced sizes (dead: no doom; unless the announced value is the verifier's layout at
admissible sizes `s` with an admissible WHIR shape, the rest is dead), `verify_execution` is the
polynomial IOP compiler's verifier (`Compiler.compile`, `veBody_eq_compile`) for stacked WHIR as
a polynomial commitment scheme (`Pcs.stackedWhir`, `Pcs/Bridge/StackedWhir.lean`) and leanVM's
linear Σ-IOP (`leanVmLsi`, `Zkvm/Piop/Compose.lean`): the M3 front, the Keccak reduction, ring
switching and stacking, returning the ring claim and the column claims on the stack. Its
specification (`realSpec`) is the compiler's (`Snark/Compiler/Sound.lean`):

1. the stack's root (`rootSpec`), creating `Compiler.RootDoom`: the commitments are the root
   alone, of level 0's shape;
2. the root's OOD sample (`commitOodSpec`): after its grind, the point separates the candidates
   except with probability `C(L₀, 2)·μ/|E|` (`Pcs.StackedOpeningSoundWith.ood_row`), and then at
   most one candidate answers `y₀` (`oodCands`);
3. leanVM's linear Σ-IOP on the invalid candidate left (`leanVmLsi_reduction_sound`), its ring
   switching's sixteen challenges and the opening's `λ` one group under the batching grind
   (`ring_eps`); the reduction's claims refute the candidate;
4. the stacked opening (`OpeningIface.stackedSpec`, the statement's contract, on the ghost program
   returning its trace), from `Pcs.Pooled`: every member of the level-0 list violates one of
   `ring :: claims ++ [ood]`, the one left by the OOD sample a front claim or the ring claim, every
   other the OOD claim (`exists_violated_of_ood`), sequenced by `Compiler.appendOpening`.

The same composition, read through the compiler's statement, is `veBody_rootedKnowledgeSound`:
leanVM's verifier after the announced sizes is an instance of `Compiler.CompiledKnowledgeSound`.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open Iop.EndToEnd Iop.EndToEnd.Front Snark.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open scoped ENNReal

@[expose] public section

/-! ## After the announced sizes -/

section Phases

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput) {s : Sizes} {ρ : ℕ}

/-- **`verify_execution` after the announced sizes, at admissible sizes**: the compiled run up to
the opening (`Compiler.prefixSpec` for stacked WHIR: the root, its OOD sample, leanVM's linear
Σ-IOP on the invalid candidate left), then the ghost opening (`Compiler.appendOpening`). -/
noncomputable def realSpec (hs : s.Admissible prog) (hadm : Whir.Admissible (μs prog s) ρ) :
    Spec (veBodyG computedBytecodeValue (publicInputDigest input) (verifierLayout prog s) ρ)
      (fun _ ↦ False) (goodTr O prog input s ρ) εmsg 0 0 :=
  (Snark.appendOpening O.pcs_sound (X := fun _ _ ↦ True)
    (Whir.Sound.verifyStackedOpeningG (μs prog s) ρ)
    ((Snark.prefixSpec O.pcs_sound hadm
      (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).toReduction
      (leanVmLsi_reduction_sound prog input s O hs hadm) le_rfl le_rfl).mono (fun _ h ↦ h)
      (fun _ _ h ↦ ⟨h, trivial⟩) le_rfl le_rfl le_rfl)
    (fun cs hf ↦ (O.stackedSpec hadm cs hf.1 hf.2 (badOf prog input s)).mono (fun _ hp ↦ hp.1)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl) le_rfl).congr
    (veBodyG_eq O.thr₀ O.listMax₀ O.ext _ _ ρ).symm

/-- **leanVM instantiates the polynomial IOP compiler**: at admissible sizes, `verify_execution`
after the announced sizes is the compiled IOP of leanVM's linear Σ-IOP with stacked WHIR, knowledge
sound from the root with every group within `2^-125`, the composed extractor returning a candidate
of the root's word satisfying the leanISA relation (`Compiler.compiledKnowledgeSound_holds`). -/
theorem veBody_rootedKnowledgeSound (hs : s.Admissible prog)
    (hadm : Whir.Admissible (μs prog s) ρ) :
    Snark.RootedKnowledgeSound O.pcs
      (veBody computedBytecodeValue (publicInputDigest input) (verifierLayout prog s) ρ)
      (μs prog s) ρ
      (Snark.ExtractsValid O.pcs
        (leanVmLsi (verifierLayout prog s) (publicInputDigest input)).toReduction (μs prog s) ρ
        (validOf prog input s)) εmsg := by
  rw [veBody_eq_compile O.thr₀ O.listMax₀ O.ext]
  exact Snark.compiledKnowledgeSound_holds O.pcs O.pcs_sound hadm _ _ εmsg εmsg
    (leanVmLsi_reduction_sound prog input s O hs hadm) le_rfl le_rfl

end Phases

/-! ## The whole program -/

section Whole

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput)

/-- The announced value is at admissible sizes. -/
def AdmAt (prog : LeanIsaProgram) (a : Verifier.Layout × ℕ) : Prop :=
  ∃ s, a.1 = verifierLayout prog s ∧ s.Admissible prog ∧ Whir.Admissible a.1.stackLog a.2

open Classical in
/-- **An accepting run's data is good**: at admissible announced sizes, the opening's trace is
good from the stacks that do not satisfy the relation at those sizes. -/
def GoodAt (a : Verifier.Layout × ℕ) (tr : Whir.Sound.WhirTrace) (h : List Ev) : Prop :=
  ∃ ha : AdmAt prog a, O.TraceGood (μs prog ha.choose) a.2 (badOf prog input ha.choose) tr h

open Classical in
/-- `verify_execution` after the announced value `a`: `realSpec` at admissible sizes, dead
otherwise. -/
noncomputable def bodySpec (a : Verifier.Layout × ℕ) :
    Spec (veBodyG computedBytecodeValue (publicInputDigest input) a.1 a.2) (fun _ ↦ False)
      (fun tr h ↦ GoodAt O prog input a tr h) εmsg 0 0 :=
  if h : AdmAt prog a then
    ((realSpec O prog input (s := h.choose) (ρ := a.2) h.choose_spec.2.1
      (by rw [μs, ← h.choose_spec.1]; exact h.choose_spec.2.2)).congr
      (congrArg (fun l ↦ veBodyG computedBytecodeValue (publicInputDigest input) l a.2)
        h.choose_spec.1.symm)).mono (fun _ h ↦ h) (fun _ _ hg ↦ ⟨h, hg⟩) le_rfl le_rfl le_rfl
  else Spec.dead

/-- At admissible announced sizes, `bodySpec`'s doom is `realSpec`'s at the chosen sizes. -/
theorem bodySpec_D (a : Verifier.Layout × ℕ) (h : AdmAt prog a) :
    (bodySpec O prog input a).D = (realSpec O prog input (s := h.choose) (ρ := a.2)
      h.choose_spec.2.1 (by rw [μs, ← h.choose_spec.1]; exact h.choose_spec.2.2)).D := by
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
    Spec (verifyExecutionClaimsG computedBytecodeValue bytecode (publicInputDigest input))
      (fun _ ↦ False) (fun d h ↦ GoodAt O prog input d.1 d.2 h) εmsg 0 0 :=
  (readSizesSpec bytecode (fun _ _ ↦ False)).bind' fun a ↦
    (bodySpec O prog input a).bind' fun tr ↦
      Spec.ret (Post := fun d h ↦ GoodAt O prog input d.1 d.2 h) (a, tr)

end Whole

/-! ## The leanVM verifier and its certificate -/

section Program

variable (O : OpeningIface) {prog : LeanIsaProgram} {input : PublicInput}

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

variable (prog input) in
/-- **The specification of the leanVM verifier program**: from no doom, every group at most
`2^-125` after its grind, lead `0`, and an accepting return in doom is a good run. -/
@[irreducible] noncomputable def leanVmSpec (bytecode : List K) :
    Spec (leanVmVerifierProgram bytecode (publicInputDigest input)) (fun _ ↦ False)
      (fun b h ↦ b = false ∨
        GoodRun O (prog := prog) (input := input) bytecode (publicInputDigest input) h)
      εmsg 0 0 :=
  (Spec.anchor ((veSpec O prog input bytecode).bind' fun d ↦
    Spec.ret (Post := fun r h ↦ GoodAt O prog input r.2.1 r.2.2 h) (T := 0)
      (true, d)) |>.bind' fun r ↦
    (Spec.ret (Post := fun b h ↦ b = false ∨
        GoodRun O (prog := prog) (input := input) bytecode (publicInputDigest input) h)
      (T := 0) r.1).mono (fun h hp ↦ Or.inr fun d hd ↦ by
        unfold leanVmProgramG at hd
        have h2 := hp.2
        simp only [VerifierProgram.bind_eq] at h2
        rw [h2] at hd
        obtain rfl := (VerifierProgram.ret.inj (Option.some.inj hd))
        exact hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).congr
    (leanVmProgramG_eq bytecode (publicInputDigest input))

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

variable (prog input) in
/-- Doom never holds at the empty history: the announced sizes are not at stake. -/
theorem leanVmSpec_D_nil (bytecode : List K) : ¬ (leanVmSpec O prog input bytecode).D [] [] := by
  intro hD
  rw [leanVmSpec] at hD
  erw [Spec.congr_D] at hD
  exact ((Spec.bindD_none
    (retSplit_eq_none_of_after rfl (leanVmProgramG_ne_ret bytecode _))).1 hD).2.2 rfl

variable (prog input) in
/-- **The doom certificate of the leanVM verifier**, accepting from doom only good runs. -/
noncomputable def leanVmCert (bytecode : List K) :
    CertG (leanVmVerifierProgram bytecode (publicInputDigest input))
      (GoodRun O (prog := prog) (input := input) bytecode (publicInputDigest input)) :=
  (leanVmSpec O prog input bytecode).toCertG

variable (prog input) in
/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group (`2^-min(b, 64)`), is at most `2^-125`, the random-oracle theorem's hypothesis. -/
theorem leanVmCert_bound (bytecode : List K) (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (leanVmCert O prog input bytecode).ε h ≤ εmsg := by
  by_cases hr : (leanVmVerifierProgram bytecode (publicInputDigest input)).Reachable h
  · rw [min_eq_left (grindBits_le_of_reachable _ _ hr)]
    exact Spec.toCertG_bound _ (fun hD ↦ absurd hD (leanVmSpec_D_nil O prog input bytecode)) h
  · change (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * Spec.certε _ h ≤ εmsg
    simp only [Spec.certε, hr, false_and, ↓reduceIte, mul_zero, zero_le]

end Program

end
end LeanVM.Protocol.EndToEnd.Sound

end

-- Zkvm/EndToEnd/Sound/Theorem.lean
section

/-!
# Knowledge soundness of the leanVM verifier in the random-oracle model

For one statement, `P = leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)` the
verifier program and `σ = leanVmSeed …` its Fiat-Shamir seed: the doom certificate and its bound,
the extractor, and the step from an accepted proof without a witness to doom. The probability
statements, for an adversary that chooses the statement, are in
`Zkvm.EndToEnd.Sound.Statements`. Everything is stated against the stacked opening's
interface `O : OpeningIface` (`Sound.Assemble`: the statement's contract
`Pcs.StackedOpeningSoundWith` with its threshold, list bound and extractor); leanVM's reduction is
the composed linear Σ-IOP (`leanVmLsi`).

* `stmtCert_bound`: every escape bound of `stmtCert O prog input` (`leanVmCert`), discounted by the
  proof of work before its group, is at most `2^-125`.
* `extractStack O prog input c π`: **the extractor**. It reads the extracted history of `π` under
  the cache `c`, the announced sizes `(s, ρ)` (the value `readAnnouncedSizes` returned along it; a
  classical choice, unique by `announced_eq`) and the stack's committed word `W₀` (the first
  commitment), and returns a candidate of `W₀` at level 0's threshold `O.thr₀` satisfying
  `M3Holds (leanIsaInstance prog s) input`, if one exists (a classical choice; the extractor is a
  specification of what is extracted, not an algorithm).
* `doomed_of_not_extracted`: a proof accepted while the extractor finds no good candidate has a
  doomed boundary prefix: right after the stack's root the certificate's doom is
  `Compiler.RootDoom` (`leanVmSpec_D_commit`), "level 0's shape"; the shape is the root's
  (`Whir.Params.shape_commitStack`), on the run's well-shaped commitment.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile Snark.Rom LeanVM.Protocol.Verifier Pcs.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front Snark.EndToEnd.Front
open LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumeration of `Digest256` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest

variable (O : OpeningIface) (prog : LeanIsaProgram) (input : PublicInput)

/-! ## The certificate of a statement -/

/-- **A statement's good runs**: `GoodRun` of its verifier program. -/
abbrev stmtG : List Ev → Prop :=
  GoodRun O (prog := prog) (input := input) (bytecodeWords prog) (publicInputDigest input)

/-- **The doom certificate of a statement's verifier program**: `leanVmCert` with the front
phases built, accepting from doom only good runs. -/
noncomputable abbrev stmtCert :
    CertG (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (stmtG O prog input) :=
  leanVmCert O prog input (bytecodeWords prog)

/-- **The certificate's bound**: every escape bound, discounted by the proof of work before its
group, is at most `2^-125`. -/
theorem stmtCert_bound (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (stmtCert O prog input).ε h ≤ εmsg :=
  leanVmCert_bound O prog input (bytecodeWords prog) h

/-- Some boundary prefix of the extracted history of the seeded verifier's run of `P` on `π`,
under the answers of the cache `c` to both oracles, is doomed. -/
def DoomedRun {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G) (σ : Seed) (π : Proof)
    (c : KeccakCalls.QueryCache) : Prop :=
  ∃ h₀, h₀ <+: extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) σ P π ∧
    Boundary h₀ ∧ C.D h₀

/-! ## The announced sizes -/

/-- What the announced value is on a run: the verifier's layout at admissible sizes, and an
admissible WHIR shape. -/
def Good (a : Verifier.Layout × ℕ) (s : Sizes) : Prop :=
  a.1 = verifierLayout prog s ∧ s.Admissible prog ∧ Whir.Admissible a.1.stackLog a.2

variable {prog} in
/-- **The announced value of a run is good**, after reads only. -/
theorem good_of_readSizes {l : List Ev} {a : Verifier.Layout × ℕ}
    (h : (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret a)) :
    ∃ s, Good prog a s ∧ l = (announce s a.2).map Ev.read := by
  obtain ⟨s, hs, -, hl, hreads⟩ := readSizes_ret_sizes prog h
  obtain ⟨xs, -, -, -, hρ1, hρ2, -, -, hμ1, hμ2⟩ := readSizes_ret h
  exact ⟨s, ⟨hl, hs, ⟨hμ1, hμ2, hρ1, hρ2⟩⟩, hreads⟩

/-! ## The doom after the stack's root -/

/-- The commitment's OOD sample starts with its grind: it does not return without an event. -/
theorem readOod_bind_ne_ret {β : Type} (μ : ℕ) (f : StackClaim → VerifierProgram β) (b : β) :
    (readOod μ).bind f ≠ .ret b := by
  intro h
  obtain ⟨c, hc, -⟩ := bind_eq_ret_iff h
  simp [readOod, VerifierProgram.grindProofOfWork, Whir.oodGrindingBits, VerifierProgram.bind] at hc

/-- The doom of `verify_execution` after the announced sizes, right after the stack's root: the
root's postcondition. -/
theorem realSpec_D {s : Sizes} {ρ : ℕ} (hs : s.Admissible prog)
    (hadm : Whir.Admissible (μs prog s) ρ) {h₀ : List Ev} {e : Ev}
    (hce : (commitStack (μs prog s) ρ).after [e] = some (.ret ()))
    (hpost : Snark.RootDoom O.pcs (μs prog s) ρ (commits (h₀ ++ [e]))) :
    (realSpec O prog input hs hadm).D h₀ [e] := by
  rw [realSpec, Spec.congr_D]
  refine (Spec.bindD_none (Snark.openingClaims_retSplit_root (C := O.pcs) _ hce)).2 ?_
  rw [Spec.mono_D]
  exact Snark.prefixSpec_D O.pcs_sound hadm _ _ le_rfl le_rfl hce hpost

/-- **After the stack's root, the certificate's doom is the root's**: along a history where
`readAnnouncedSizes` returned the layout of admissible sizes `s` and the root was committed by `e`,
the doom holds if the commitments have level 0's shape. -/
theorem leanVmSpec_D_commit {l₁ : List Ev} {s : Sizes} {ρ : ℕ}
    (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ =
      some (.ret (verifierLayout prog s, ρ)))
    (hg : Good prog (verifierLayout prog s, ρ) s) {e : Ev}
    (hce : (commitStack (μs prog s) ρ).after [e] = some (.ret ()))
    (hpost : Snark.RootDoom O.pcs (μs prog s) ρ (commits (l₁ ++ [e]))) :
    (leanVmSpec O prog input (bytecodeWords prog)).D [] (l₁ ++ [e]) := by
  -- After the root, the ghost body is at its OOD sample, which does not return at once.
  have hbody : ∀ {γ : Type} (g : Whir.Sound.WhirTrace → VerifierProgram γ),
      ∃ q, ((veBodyG computedBytecodeValue (publicInputDigest input) (verifierLayout prog s)
        ρ).bind g).after [e] =
        some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    simp only [veBodyG, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
    rw [show [e] = [e] ++ [] from rfl, VerifierProgram.after_bind_append _ hce]
    exact ⟨_, rfl, fun c hc ↦ readOod_bind_ne_ret _ _ c hc⟩
  have hveG : ∀ {γ : Type} (g : (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace → VerifierProgram γ),
      ∃ q, ((verifyExecutionClaimsG computedBytecodeValue (bytecodeWords prog)
        (publicInputDigest input)).bind g).after
        (l₁ ++ [e]) = some q ∧ ∀ c, q ≠ .ret c := by
    intro γ g
    obtain ⟨q, hq, hne⟩ := hbody (γ := γ) fun tr ↦ g ((verifierLayout prog s, ρ), tr)
    refine ⟨q, ?_, hne⟩
    simp only [verifyExecutionClaimsG, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
    rw [VerifierProgram.after_bind_append _ hl₁]
    exact hq
  obtain ⟨q₀, hq₀, hne₀⟩ := hveG (γ := Bool × (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)
    fun d ↦ VerifierProgram.ret (true, d)
  have hs₀ := retSplit_eq_none_of_after hq₀ hne₀
  obtain ⟨q₁, hq₁, hne₁⟩ := hveG (γ := (Verifier.Layout × ℕ) × Whir.Sound.WhirTrace)
    VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₁
  have hs₁ := retSplit_eq_none_of_after hq₁ hne₁
  obtain ⟨q₂, hq₂, hne₂⟩ := hbody (γ := Whir.Sound.WhirTrace) VerifierProgram.ret
  rw [VerifierProgram.bind_ret] at hq₂
  have hs₂ := retSplit_eq_none_of_after hq₂ hne₂
  rw [leanVmSpec]
  erw [Spec.congr_D]
  refine (Spec.bindD_none hs₀).2 ⟨?_, rfl, by simp⟩
  refine (Spec.bindD_none hs₁).2 ?_
  rw [veSpec]
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ l₁ [e] hl₁)
    (List.cons_ne_nil _ _)).2 ?_
  apply (Spec.bindD_none hs₂).2
  have hex : AdmAt prog (verifierLayout prog s, ρ) := ⟨s, rfl, hg.2.1, hg.2.2⟩
  have hs' : hex.choose = s := verifierLayout_injective prog hex.choose_spec.1.symm
  rw [bodySpec_D O prog input _ hex]
  refine realSpec_D O prog input _ _ ?_ ?_
  · rw [hs']; exact hce
  · rw [hs', List.nil_append]; exact hpost

/-! ## The extractor -/

open Classical in
/-- The sizes and rate a history announced: the value `(verifierLayout prog s, ρ)` that
`readAnnouncedSizes` returned along a prefix of it (a classical choice; unique, `announced_eq`). -/
noncomputable def announced (hist : List Ev) : Option (Sizes × ℕ) :=
  if h : ∃ p : Sizes × ℕ, ∃ l₁, l₁ <+: hist ∧
      (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret (verifierLayout prog p.1,
          p.2)) then
    some h.choose
  else none

/-- **The announced sizes are the sizes the run announced.** -/
theorem announced_eq {hist l₁ : List Ev} {a : Verifier.Layout × ℕ} {s : Sizes}
    (hpre : l₁ <+: hist) (hl₁ : (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret a))
    (ha : a.1 = verifierLayout prog s) : announced prog hist = some (s, a.2) := by
  have hex : ∃ p : Sizes × ℕ, ∃ l₁, l₁ <+: hist ∧
      (readAnnouncedSizes (bytecodeWords prog)).after l₁ = some (.ret (verifierLayout prog p.1,
          p.2)) :=
    ⟨(s, a.2), l₁, hpre, by rw [hl₁, ← ha]⟩
  simp only [announced, hex, ↓reduceDIte, Option.some.injEq]
  obtain ⟨l', hl'pre, hl'⟩ := hex.choose_spec
  obtain rfl := ret_prefix_unique hl'pre hpre hl' hl₁
  rw [hl₁] at hl'
  simp only [Option.some.injEq, VerifierProgram.ret.injEq] at hl'
  have h1 : verifierLayout prog hex.choose.1 = verifierLayout prog s := by rw [← ha, hl']
  have h2 := verifierLayout_injective prog h1
  exact Prod.ext h2 (by rw [hl'])

open Classical in
/-- **The extractor.** From the cache `c` and the proof `π`: the extracted history of the
verifier's run, the sizes `s` and rate `ρ` it announced, and the stack's committed word `W₀`
(its first commitment); a candidate of `W₀` at level 0's threshold satisfying
`M3Holds (leanIsaInstance prog s) input`, if one exists. The candidate is a classical choice:
the extractor specifies what is extracted, with no claim of efficiency. -/
noncomputable def extractStack (c : KeccakCalls.QueryCache) (π : Proof) :
    Option (Σ s : Sizes, Column (leanIsaμ prog s)) :=
  let hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
    (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π
  match announced prog hist, firstWord hist with
  | some (s, ρ), some W =>
    if hq : ∃ q ∈ Candidates (leanIsaμ prog s) ρ (O.thr₀ (leanIsaμ prog s) ρ) W,
        M3Holds (leanIsaInstance prog s) input q then
      some ⟨s, hq.choose⟩
    else none
  | _, _ => none

/-- **The extractor succeeds**: it returns admissible sizes and a stack satisfying the leanISA
relation. -/
def Extracted (c : KeccakCalls.QueryCache) (π : Proof) : Prop :=
  ∃ (s : Sizes) (q : Column (leanIsaμ prog s)), extractStack O prog input c π = some ⟨s, q⟩ ∧
    s.Admissible prog ∧ M3Holds (leanIsaInstance prog s) input q

/-! ## Accepted without extraction is doomed -/

/-- A stack read on equal variables is a candidate exactly when it is one. -/
theorem mem_candidates_castColumn {a b : ℕ} (e : a = b) (R : ℕ) (A : ℕ → ℕ → ℕ) (W : Word)
    (q : Column a) : castColumn e q ∈ Candidates b R (A b R) W ↔ q ∈ Candidates a R (A a R) W := by
  subst e
  simp [castColumn]

/-- **A good run's announced sizes and good candidate**: on a history along which the verifier
accepts and which is a good run, the sizes announced are admissible and some candidate of the
stack's word at level 0's threshold satisfies the relation. -/
theorem goodRun_cand {hist : List Ev}
    (hafter : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist =
      some (.ret true))
    (hG : stmtG O prog input hist) :
    ∃ s ρ W, s.Admissible prog ∧ announced prog hist = some (s, ρ) ∧ firstWord hist = some W ∧
      ∃ q ∈ Candidates (leanIsaμ prog s) ρ (O.thr₀ (leanIsaμ prog s) ρ) W,
        M3Holds (leanIsaInstance prog s) input q := by
  rw [← leanVmProgramG_eq] at hafter
  obtain ⟨r, m, m', rfl, hg, hret⟩ := after_bind_ret hafter
  obtain ⟨rfl, hr1⟩ := after_ret_eq hret
  rw [List.append_nil] at hG ⊢
  -- The ghost's data: the announced value and the trace.
  have hg' := hg
  unfold leanVmProgramG at hg'
  obtain ⟨d, m₁, m₂, rfl, hd, hretd⟩ := after_bind_ret hg'
  obtain ⟨rfl, hrd⟩ := after_ret_eq hretd
  rw [verifyExecutionClaimsG] at hd
  obtain ⟨a, l₁, l₂, rfl, hl₁, hbody⟩ := after_bind_ret hd
  obtain ⟨tr, l₃, l₄, rfl, -, hrt⟩ := after_bind_ret hbody
  obtain ⟨rfl, hdt⟩ := after_ret_eq hrt
  have hrt' : r = (true, (a, tr)) := by rw [← hrd, ← hdt]
  obtain ⟨hadm, hT⟩ := hG (a, tr) (by rw [← hrt']; exact hg)
  obtain ⟨hlay, hs, -⟩ := hadm.choose_spec
  obtain ⟨W, hW, q, hq, hnb⟩ := O.traceGood_cands hT
  refine ⟨hadm.choose, a.2, W, hs,
    announced_eq prog (by rw [List.append_assoc]; exact List.prefix_append _ _) hl₁ hlay, hW,
    toI prog hadm.choose q, ?_, not_not.mp hnb⟩
  exact (mem_candidates_castColumn (stackLog_verifierLayout prog hadm.choose) a.2 O.thr₀ W q).2 hq

/-- **A good run is extracted**: on an accepted proof whose extracted history is a good run, the
announced sizes are admissible and a candidate of the stack's word satisfies the relation. -/
theorem extracted_of_goodRun {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG O prog input (extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π)) :
    Extracted O prog input c π := by
  obtain ⟨hafter, -⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  obtain ⟨s, ρ, W, hs, hann, hfw, hq'⟩ := goodRun_cand O prog input hafter hG
  refine ⟨s, hq'.choose, ?_, hs, hq'.choose_spec.2⟩
  simp only [extractStack, hann, hfw, hq', ↓reduceDIte]

/-- **An accepted proof is doomed at the stack's root**: the prefix of the extracted history up to
the stack's root is a boundary at which the certificate's doom holds. -/
theorem doomedRun_of_verify {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true) :
    DoomedRun (stmtCert O prog input) (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      π c := by
  set hist := extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
    (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π with hhist
  obtain ⟨hafter, hws⟩ := after_extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) hv
  rw [← hhist] at hafter hws
  rw [leanVmProgram_eq] at hafter
  -- The run: the announced sizes, the root, the rest.
  obtain ⟨u, m, m', hm, hve, -⟩ := after_bind_ret hafter
  rw [verifyExecutionClaims_eq, VerifierProgram.bind_eq] at hve
  obtain ⟨a, l₁, r, rfl, hl₁, hbody⟩ := after_bind_ret hve
  obtain ⟨lay, ρ⟩ := a
  obtain ⟨s, hg, hreads⟩ := good_of_readSizes hl₁
  obtain ⟨hlay, hs, hadm⟩ := hg
  simp only at hlay hadm
  subst hlay
  simp only [veBody, VerifierProgram.bind_eq] at hbody
  obtain ⟨v, r₁, r₂, rfl, hce, -⟩ := after_bind_ret hbody
  obtain ⟨level, rest, W', -, rfl⟩ := commitStack_after_ret hce
  set e := Ev.commit (levelShape (verifierLayout prog s).stackLog level (2 ^ level.fold)).1
    (levelShape (verifierLayout prog s).stackLog level (2 ^ level.fold)).2 W' with he
  have hce' : (commitStack (μs prog s) ρ).after [e] = some (.ret ()) := by cases v; exact hce
  have hpre : l₁ ++ [e] <+: hist := by
    rw [hm]
    exact ⟨r₂ ++ m', by simp⟩
  -- The root's shape and word.
  have hcomm : commits (l₁ ++ [e]) = commits [e] := by
    rw [Iop.commits_append, hreads, commits_map_read, List.nil_append]
  have hwell : ∀ ht w W, e = Ev.commit ht w W → WellShaped w W := by
    intro ht w W hw
    refine hws ht w W ?_
    rw [hm, ← hw]
    simp
  have hshape : Whir.Sound.ShapeOK₀ (μs prog s) ρ (commits (l₁ ++ [e])) := by
    rw [hcomm]; exact Whir.Params.shape_commitStack hadm hwell hce'
  have hdoom : Snark.RootDoom O.pcs (μs prog s) ρ (commits (l₁ ++ [e])) :=
    ⟨hshape, firstWordC_of_shape hshape⟩
  exact ⟨l₁ ++ [e], hpre, by rw [he]; exact boundary_append_commit _ _ _ _,
    leanVmSpec_D_commit O prog input hl₁ ⟨rfl, hs, hadm⟩ hce' hdoom⟩


/-- **Accepted, and the extractor fails, is doomed and not a good run**: the prefix of the
extracted history up to the stack's root is a boundary at which the certificate's doom holds
(`doomedRun_of_verify`), and the extracted history is not a good run (`extracted_of_goodRun`). -/
theorem doomed_of_not_extracted {c : KeccakCalls.QueryCache} {π : Proof}
    (hv : Rom.verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hne : ¬ Extracted O prog input c π) :
    DoomedRun (stmtCert O prog input) (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      π c ∧
    ¬ stmtG O prog input (extractedHistory (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s))
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π) :=
  ⟨doomedRun_of_verify O prog input hv, fun hG ↦ hne (extracted_of_goodRun O prog input hv hG)⟩

end
end LeanVM.Protocol.EndToEnd.Sound

end
