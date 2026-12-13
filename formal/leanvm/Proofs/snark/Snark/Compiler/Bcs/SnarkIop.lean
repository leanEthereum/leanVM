/-
  Snark.Compiler.Bcs.SnarkIop

  The SNARK of a polynomial IOP as an IOP in WHIR's terms (`Theory/Snark/Compiler/SnarkIop.lean`):
  its round-by-round knowledge soundness past the announcement, the agreement of the scheme's
  extractor with WHIR's on good runs, and the argument's knowledge soundness for an extractor of
  its cut.
-/

module

public import Snark.Compiler.Bcs.Announce
public import Snark.Compiler.Bcs.Sound
public import Snark.Compiler.Whir
public import Snark.Compiler.Program
public import Theory.Iop.Interface.ClaimReduction

/-!
# The SNARK of a polynomial IOP in WHIR's terms

* `snarkIopKnowledgeSound_holds`: the accepting program is the announcement then the compiled IOP with the check after the opening (`accepts_toIop`), which fails more than the compiled IOP of the linear Σ-IOP (`compileChecked_failsMore`, `RbrKnowledgeSound.of_failsMore`); the compiled IOP is round-by-round knowledge sound in WHIR's sense at every announcement (`whirCompiledKnowledgeSound_holds`, the reduction's entry error raised to `ε`), and the announcement reads only (`rbrKnowledgeSound_bind`).
* `snarkIopAgrees_holds`: the specification `programSpecA` of the program without the check (`SnarkPiop.program0`), carried to the program, which fails more (`Spec.ofFailsMore`): the announcement dead; the root and its out-of-domain sample invalid only at an answer whose decoded candidates leave exactly one consistent with the out-of-domain claim, decoding to a witness (`Spec.atRet`, `AgreeW`); the reduction from no refuted stack (its soundness at the empty set) carrying that agreement to the claims, its start restricted to the runs of the announcement (`Spec.restrictStart`); the opening by the scheme's agreement (`PolyCommitment.ExtractorAgrees`), returning in an invalid state only on runs on which the scheme's extractor returns the consistent candidate. WHIR's extractor finds its first witness exactly at the out-of-domain answer, where this invalid state holds (`programSpecA_invalid_first`).
* `snarkArgumentKnowledgeSound_holds`: the two, through `ExtractorTransfer`.
-/

namespace Snark

open Common.Parameters Iop Iop.VerifierProgram
open Iop.Prover (Script)
open scoped ENNReal

@[expose] public section

/-! ## An invalid state at a return only -/

open Classical in
/-- **An invalid state at a return only**: a specification of `p` from no invalid state whose
invalid state holds exactly at the returns satisfying `Q`, with the continuation error `T`. -/
noncomputable def _root_.Iop.Spec.atRet {α : Type} (p : VerifierProgram α)
    (Q : α → List Ev → Prop) {εmax T : ℝ≥0∞} (hT : T ≤ εmax) :
    Spec p (fun _ ↦ False) Q εmax 0 T where
  Invalid h₀ l := ∃ a, p.after l = some (.ret a) ∧ Q a (h₀ ++ l)
  V h₀ l := if ∃ a, p.after l = some (.ret a) ∧ Q a (h₀ ++ l) then min 1 T else 1
  le_one _ _ := by split_ifs <;> simp
  start_invalid _ h := h.elim
  start_V _ h := h.elim
  read _ _ ha hD := by obtain ⟨_, ha', -⟩ := hD; simp [ha] at ha'
  grind _ ha hD := by obtain ⟨_, ha', -⟩ := hD; simp [ha] at ha'
  commit _ _ ha _ hD := by obtain ⟨_, ha', -⟩ := hD; simp [ha] at ha'
  sample {h₀ l k} _ ha := by
    rw [ite_eq_right (by rintro ⟨_, ha', -⟩; simp [ha] at ha')]
    exact avg_le_one _ fun _ ↦ by split_ifs <;> simp
  query {h₀ l i ps k rows} _ ha _ := by
    have hn : ¬ ∃ a, p.after l = some (.ret a) ∧ Q a (h₀ ++ l) := by
      rintro ⟨_, ha', -⟩; simp [ha] at ha'
    rw [ite_eq_right hn]
    split_ifs <;> simp
  moveEnd _ _ _ hD := by rw [ite_eq_right hD]
  retEnd _ _ hD := by rw [ite_eq_right hD]
  retInvalid _ _ hD := by rw [ite_eq_left hD]
  post {h₀ l a} _ ha hD := by
    obtain ⟨a', ha', hq⟩ := hD
    obtain rfl := VerifierProgram.ret.inj (Option.some.inj (ha.symm.trans ha'))
    exact hq
  bound _ _ _ hD := by
    rw [ite_eq_left hD]
    calc (2 : ℝ≥0∞)⁻¹ ^ _ * min 1 T ≤ 1 * T :=
          mul_le_mul' (pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)) (min_le_right _ _)
      _ ≤ εmax := by rw [one_mul]; exact hT

/-! ## Runs -/

/-- A run is a run of each of its prefixes. -/
theorem reach_of_append {α : Type} {p : VerifierProgram α} {h₀ l : List Ev} :
    ∀ m, p.Reach h₀ (l ++ m) → p.Reach h₀ l := by
  intro m
  induction m using List.reverseRecOn with
  | nil => simp
  | append_singleton m e ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih (reach_snoc_prefix h).1

/-- **A scalar-only program commits nothing** along a history. -/
theorem _root_.Iop.ScalarOnly.commits_nil {α : Type} {p q : VerifierProgram α}
    (hp : ScalarOnly p) : ∀ {l : List Ev}, p.after l = some q → commits l = [] := by
  intro l
  induction l generalizing p with
  | nil => intro _; rfl
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      simpa [commits] using ih (hk _) h
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      simpa [commits] using ih (hk _) h
    | grind b hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · simpa [commits] using ih hk h
      · cases h

/-- The out-of-domain sample is scalar-only. -/
theorem scalarOnly_oodSample (bits μ : ℕ) : ScalarOnly (oodSample bits μ) := by
  rw [oodSample_eq]
  refine Iop.ScalarOnly.bind ?_ fun _ ↦ Iop.ScalarOnly.bind ?_ fun z ↦
    Iop.ScalarOnly.bind (.read fun _ ↦ .ret _) fun y ↦ .ret _
  · unfold grindProofOfWork
    split_ifs
    exacts [.ret _, .grind _ (.ret _)]
  · induction μ with
    | zero => exact .ret _
    | succ n ih =>
      simp only [sampleChallenges, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
      exact ScalarOnly.bind (.sample fun _ ↦ .ret _) fun _ ↦ ScalarOnly.bind ih fun _ ↦ .ret _

/-- **At the out-of-domain answer**: the root alone, with a word, and the out-of-domain claim's
weight multiaffine. -/
theorem rootOod_ret_data {C : PolyCommitment} {μ R lanes : ℕ}
    (hc : C.commit μ R lanes =
      readCommitment (C.rootShape μ R).1 (C.rootShape μ R).2 (C.rootRow μ R lanes))
    {h₀ l : List Ev} {ood : StackClaim} (hr : (rootOod C μ R lanes).Reach h₀ l)
    (ha : (rootOod C μ R lanes).after l = some (.ret ood)) :
    OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 (commits l) ∧
      IsMultiaffine μ ood.1 := by
  obtain ⟨_, n₁, n₂, rfl, h1, h2⟩ := after_bind_ret ha
  rw [hc] at h1
  obtain ⟨W, rfl⟩ := readCommitment_after_ret h1
  have hn₂ := (scalarOnly_oodSample C.oodGrind μ).commits_nil h2
  have hr₁ : (rootOod C μ R lanes).Reach h₀ ([] ++ [Ev.commit (C.rootShape μ R).1
      (C.rootShape μ R).2 W]) := reach_of_append n₂ (by simpa using hr)
  have hroot : (rootOod C μ R lanes).after [] = some (.commit (C.rootShape μ R).1
      (C.rootShape μ R).2 (C.rootRow μ R lanes)
      ((VerifierProgram.ret ()).bind fun _ ↦ oodSample C.oodGrind μ)) := by
    rw [rootOod, hc]; rfl
  obtain ⟨W', he, hw⟩ := reach_snoc_commit hr₁ hroot
  obtain rfl : W = W' := by injection he
  refine ⟨⟨by simp [commits, hn₂], W, by simp [commits, hn₂], hw⟩, ?_⟩
  rw [oodSample_eq] at h2
  obtain ⟨_, m₁, m₂, rfl, -, h3⟩ := after_bind_ret h2
  obtain ⟨z, o₁, o₂, rfl, -, h4⟩ := after_bind_ret h3
  obtain ⟨y, p₁, p₂, rfl, -, h5⟩ := after_bind_ret h4
  obtain ⟨-, rfl⟩ := after_ret_eq h5
  exact isMultiaffine_eqEval_any z μ

namespace SnarkPiop

variable (S : SnarkPiop)

/-- The announcement along a history is its `retSplit`. -/
theorem annSplit_eq (x : S.Statement) (h : List Ev) :
    S.annSplit x h = (S.announce x).retSplit h := by
  unfold annSplit
  split_ifs with hs
  · exact (retSplit_eq_some_iff.2 hs.choose_spec).symm
  · rcases hr : (S.announce x).retSplit h with _ | ⟨a, l₁, l₂⟩
    · rfl
    · exact absurd ⟨(a, l₁, l₂), retSplit_eq_some_iff.1 hr⟩ hs

/-- **The accepting program** of the SNARK's IOP is the announcement then the compiled IOP with
the check after the opening. -/
theorem accepts_toIop (C : PolyCommitment) (prover : (x : S.Statement) → S.Witness x → Script Unit)
    (x : S.Statement) :
    (S.toIop C prover).accepts x = (S.announce x).bind fun a ↦
      compileChecked C (S.reduction x a) (S.check x a) (S.stackLog x a) (S.rate x a)
        (S.lanes x a) := by
  have hret : (fun _ : Unit ↦ (VerifierProgram.ret true).bind fun b ↦
      VerifierProgram.require (b = true)) = VerifierProgram.ret := by
    funext u
    cases u
    rfl
  simp only [Iop.accepts, toIop, program_eq_bind, VerifierProgram.bind_assoc, hret,
    VerifierProgram.bind_ret]

/-- The linear Σ-IOP at an announcement, with its entry error raised to `ε`. -/
theorem reduction_sound {C : PolyCommitment} {ε : ℝ≥0∞} (hS : S.Sound C ε) {x : S.Statement}
    {l : List Ev} {a : S.Announcement} (ha : (S.announce x).after l = some (.ret a)) :
    (S.lsi x a).Sound (fun h ↦ commits h ≠ []) (fun _ q ↦ S.Valid x a q)
      (StackClaims (S.stackLog x a)) ε ε (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims) := by
  obtain ⟨L, hL, hP⟩ := hS.reduction ha
  exact hP.mono (fun _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) hL le_rfl le_rfl

/-- The linear Σ-IOP at an announcement refutes the candidates, with its entry error raised to
`ε`. -/
theorem reduction_refuting {C : PolyCommitment} {ε : ℝ≥0∞} (hS : S.Sound C ε)
    {x : S.Statement} {l : List Ev} {a : S.Announcement}
    (ha : (S.announce x).after l = some (.ret a)) :
    (S.lsi x a).Refuting C.maxClaims (S.stackLog x a) (S.Valid x a) ε ε
      (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims) :=
  (S.reduction_sound hS ha).refuting (hS.shape ha)

/-! ## Knowledge soundness -/

/-- **The SNARK's IOP is round-by-round knowledge sound in WHIR's sense**:
`SnarkIopKnowledgeSound`. -/
theorem _root_.Snark.snarkIopKnowledgeSound_holds : SnarkIopKnowledgeSound := by
  intro S C dec ε hC hε hS hro hg prover x
  show RbrKnowledgeSound ((S.toIop C prover).accepts x) [] (S.Relation x) _ _
  rw [S.accepts_toIop C prover x]
  have hf : ∀ a, FailsMore
      (compileChecked C (S.reduction x a) (S.check x a) (S.stackLog x a) (S.rate x a) (S.lanes x a))
      (compile C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)) := fun a ↦
    compileChecked_failsMore C (S.reduction x a) (hS.checkDecides x a) _ _ _
  refine RbrKnowledgeSound.of_failsMore (FailsMore.bind_right hf _) ?_
  refine rbrKnowledgeSound_bind (hro x)
    (ε := fun a ↦ whirErrors C (S.stackLog x a) (S.rate x a) (S.lanes x a) ε ε)
    (E := fun a h ↦ (whirExtractor C dec (S.stackLog x a) (S.rate x a) (S.lanes x a) h).bind (S.decode x a))
    (fun h a l₁ l₂ hs ↦ ⟨by simp [whirErrs, S.annSplit_eq, hs],
      by simp [whirExt, S.annSplit_eq, hs]⟩) fun l a ha ↦ ?_
  have hadm := hS.admissible ha
  refine whirCompiledKnowledgeSound_holds C dec hC.whirSound hadm (S.lanes x a) _ (S.Valid x a) ε ε
    (S.reduction_sound hS ha) (hS.shape ha) hε (hC.ood_lt_one hadm)
    (fun m b k hm ↦ ?_) (S.Relation x) (S.decode x a) fun q hq ↦ hS.decode q ha hq
  obtain ⟨q', hq', hfq⟩ := (hf a).after_rev hm
  cases hfq with
  | @grind _ k' _ _ =>
    refine hg x (l ++ m) b (k'.bind fun _ ↦ .ret true) ?_
    rw [program_eq_bind, after_bind_append _ ha, after_bind_of_after _ _ _ hq']
    rfl

/-- The errors past the announcement are within `ε`. -/
theorem whirErrs_le {C : PolyCommitment} {dec : ListDecoder} {ε : ℝ≥0∞} (hC : C.WhirReady dec)
    (hε : C.err ≤ ε) (hS : S.Sound C ε) (x : S.Statement) (h : List Ev) :
    S.whirErrs C ε ε x h ≤ ε := by
  unfold whirErrs
  rw [S.annSplit_eq]
  rcases hs : (S.announce x).retSplit h with _ | ⟨a, l₁, l₂⟩
  · exact zero_le
  · simp only
    have hadm := hS.admissible (retSplit_eq_some_iff.1 hs).2
    unfold whirErrors
    split
    · exact (hC.ood_row hadm).trans hε
    · exact le_rfl
    · exact le_rfl

/-! ## The agreement's specification -/

section Agree

variable {C : PolyCommitment} {dec : ListDecoder} (hC : C.WhirReady dec) {ε : ℝ≥0∞}
  (hε : C.err ≤ ε) (x : S.Statement) (a : S.Announcement)

/-- **The out-of-domain claim's agreement** on the commitments `cs`: the root alone, with a word,
exactly one candidate `dec` lists for it satisfying `ood`, decoding to a witness, and `ood`'s
weight multiaffine. -/
def AgreeW (C : PolyCommitment) (dec : ListDecoder) (ood : StackClaim)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ∃ W q, firstWordC cs = some W ∧
    OnlyRoot (C.rootShape (S.stackLog x a) (S.rate x a)).1
      (C.rootShape (S.stackLog x a) (S.rate x a)).2 cs ∧
    q ∈ dec (S.stackLog x a) (S.rate x a) W ∧ StackClaim.Holds (S.stackLog x a) ood q ∧
    (∀ q' ∈ dec (S.stackLog x a) (S.rate x a) W,
      StackClaim.Holds (S.stackLog x a) ood q' → q' = q) ∧
    IsMultiaffine (S.stackLog x a) ood.1 ∧ ∃ w, S.decode x a q = some w ∧ S.Relation x w

/-- **The claims carry an agreement**: one of them, the out-of-domain claim, agrees, and they fit
the opening. -/
def AgreeC (C : PolyCommitment) (dec : ListDecoder) (claims : List StackClaim) (h : List Ev) :
    Prop :=
  ∃ ood ∈ claims, S.AgreeW x a C dec ood (commits h) ∧ Fit C (S.stackLog x a) claims

/-- **The reduction after an agreeing out-of-domain answer**: its soundness at the empty set of
stacks, the agreement carried along (the reduction commits nothing), to the claims with the
out-of-domain claim last. -/
noncomputable def redSpecA
    (hP : (S.lsi x a).Refuting C.maxClaims (S.stackLog x a) (S.Valid x a) ε ε
      (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims)) (ood : StackClaim) :
    Spec (((S.lsi x a).prog ()).bind fun cs ↦ .ret (cs ++ [ood]))
      (fun h ↦ S.AgreeW x a C dec ood (commits h)) (S.AgreeC x a C dec) ε ε
      (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims) :=
  ((Spec.frameInv (Classical.choice (hP ∅ Set.finite_empty (by simp) (by simp) _ le_rfl))
      (fun h ↦ S.AgreeW x a C dec ood (commits h)) fun h₀ l hl hJ ↦
        ((S.lsi x a).scalarOnly ()).keep (S.AgreeW x a C dec ood) h₀ l hl hJ).mono
      (Pre' := fun h ↦ S.AgreeW x a C dec ood (commits h))
      (fun h hp ↦ ⟨fun hn ↦ by
        obtain ⟨W, q, -, ⟨hlen, -⟩, -⟩ := hp
        rw [hn] at hlen
        simp at hlen, hp⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun cs ↦
    (Spec.ret (Post := S.AgreeC x a C dec) (εmax := ε)
      (T := C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims) (cs ++ [ood])).mono
      (fun h hp ↦ by
        obtain ⟨⟨hlen, hma, -⟩, hag⟩ := hp
        refine ⟨ood, List.mem_append_right _ (List.mem_singleton_self _), hag,
          by rw [List.length_append, List.length_singleton]; omega, fun c hc ↦ ?_⟩
        rcases List.mem_append.1 hc with hc | hc
        · exact hma c hc
        · rw [List.mem_singleton.1 hc]
          exact hag.choose_spec.choose_spec.2.2.2.2.2.1)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **Up to the opening**: the root and its out-of-domain sample invalid only at an agreeing
answer, then the reduction carrying the agreement to the claims. -/
noncomputable def prefixSpecA
    (hP : (S.lsi x a).Refuting C.maxClaims (S.stackLog x a) (S.Valid x a) ε ε
      (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims)) :
    Spec (openingClaims C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)) (fun _ ↦ False)
      (S.AgreeC x a C dec) ε 0 (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims) :=
  Spec.congr (openingClaims_eq_rootOod C _ _ _ _).symm
    ((Spec.atRet (rootOod C (S.stackLog x a) (S.rate x a) (S.lanes x a))
      (fun ood h ↦ S.AgreeW x a C dec ood (commits h)) (le_refl ε)).bind
      (S.redSpecA x a hP))

/-- The opening's start: the claims carry an agreement, after the announcement `a` and the run up
to the opening returning them. -/
def OpenPreA (C : PolyCommitment) (dec : ListDecoder) (claims : List StackClaim) (h : List Ev) :
    Prop :=
  S.AgreeC x a C dec claims h ∧ ∃ h₀ l, h = h₀ ++ l ∧ (S.announce x).after h₀ = some (.ret a) ∧
    (openingClaims C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).after l = some (.ret claims)

/-- The data of one opening start. -/
def OpenAt (C : PolyCommitment) (dec : ListDecoder) (claims : List StackClaim)
    (i : (List Ev × List Ev) × StackClaim × Word × Column (S.stackLog x a)) : Prop :=
  (S.announce x).after i.1.1 = some (.ret a) ∧
    (openingClaims C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).after i.1.2 =
      some (.ret claims) ∧ i.2.1 ∈ claims ∧ Fit C (S.stackLog x a) claims ∧
    firstWordC (commits (i.1.1 ++ i.1.2)) = some i.2.2.1 ∧
    OnlyRoot (C.rootShape (S.stackLog x a) (S.rate x a)).1
      (C.rootShape (S.stackLog x a) (S.rate x a)).2 (commits (i.1.1 ++ i.1.2)) ∧
    i.2.2.2 ∈ dec (S.stackLog x a) (S.rate x a) i.2.2.1 ∧
    StackClaim.Holds (S.stackLog x a) i.2.1 i.2.2.2 ∧
    (∀ q' ∈ dec (S.stackLog x a) (S.rate x a) i.2.2.1,
      StackClaim.Holds (S.stackLog x a) i.2.1 q' → q' = i.2.2.2) ∧
    ∃ w, S.decode x a i.2.2.2 = some w ∧ S.Relation x w

include hC hε in
open Classical in
/-- **The opening, then acceptance**: by the scheme's agreement for the out-of-domain claim at the
opening's start, returning in an invalid state only on runs on which the scheme's extractor finds
a witness. -/
noncomputable def openSpecA (hS : S.Sound C ε) (claims : List StackClaim) :
    Spec ((C.opening (S.stackLog x a) (S.rate x a) claims).bind fun _ ↦ .ret true)
      (S.OpenPreA x a C dec claims) (fun b h ↦ b = false ∨ S.SchemeWitness C x h) ε
      (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims) 0 :=
  (Spec.exPre (ι := (List Ev × List Ev) × StackClaim × Word × Column (S.stackLog x a))
      (Pre := fun i h ↦ h = i.1.1 ++ i.1.2 ∧ S.OpenAt x a C dec claims i) fun i ↦
    if hc : S.OpenAt x a C dec claims i then
      ((Classical.choice (hC.agrees (hS.admissible hc.1) claims i.2.1 hc.2.2.1 hc.2.2.2.1.1
          hc.2.2.2.1.2 (i.1.1 ++ i.1.2) i.2.2.1 i.2.2.2 hc.2.2.2.2.2.1 hc.2.2.2.2.1
          hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1)).mono
        (Pre' := fun h ↦ h = i.1.1 ++ i.1.2 ∧ S.OpenAt x a C dec claims i)
        (fun _ hp ↦ hp.1)
        (fun _ h hg ↦ by
          obtain ⟨m, rfl, hq⟩ := hg
          obtain ⟨w, hw, hR⟩ := hc.2.2.2.2.2.2.2.2.2
          exact Or.inr ⟨a, claims, i.1.1, i.1.2, m, rfl, hc.1, hc.2.1, i.2.2.2, w, hq, hw, hR⟩)
        hε (hC.whirSound.lead_mono hc.2.2.2.1.1) le_rfl).bind fun _ ↦
        Spec.ret (Post := fun b h ↦ b = false ∨ S.SchemeWitness C x h) (εmax := ε) (T := 0) true
    else Spec.dead.mono (fun _ hp ↦ hc hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ by
      obtain ⟨⟨ood, hmem, ⟨W, q, hW, hroot, hq, hcq, huniq, -, hdec⟩, hfit⟩, h₀, l, rfl, ha,
        hcl⟩ := hp
      exact ⟨((h₀, l), ood, W, q), rfl, ha, hcl, hmem, hfit, hW, hroot, hq, hcq, huniq, hdec⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

include hC hε in
/-- **After the announcement `a`**: up to the opening, its start restricted to the runs of the
announcement returning `a`, then the opening and acceptance. -/
noncomputable def tailSpecA (hS : S.Sound C ε)
    (hP : (S.lsi x a).Refuting C.maxClaims (S.stackLog x a) (S.Valid x a) ε ε
      (C.entryError (S.stackLog x a) (S.rate x a) C.maxClaims)) :
    Spec ((compile C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).bind fun _ ↦ .ret true)
      (fun _ ↦ False) (fun b h ↦ b = false ∨ S.SchemeWitness C x h) ε 0 0 :=
  Spec.congr (by rw [compile_eq, VerifierProgram.bind_assoc])
    (((S.prefixSpecA (dec := dec) x a hP).restrictStart
      fun h₀ ↦ (S.announce x).after h₀ = some (.ret a)).bind
      (S.openSpecA hC hε x a hS))

include hC hε in
open Classical in
/-- **After the announcement `a`**: `tailSpecA` where the announcement returns `a` along some
history, dead otherwise. -/
noncomputable def bodySpecA (hS : S.Sound C ε) :
    Spec ((compile C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).bind fun _ ↦ .ret true)
      (fun _ ↦ False) (fun b h ↦ b = false ∨ S.SchemeWitness C x h) ε 0 0 :=
  if h : ∃ l, (S.announce x).after l = some (.ret a) then
    S.tailSpecA hC hε x a hS (S.reduction_refuting hS h.choose_spec)
  else Spec.dead

include hC hε in
/-- **The agreement's specification of the program without the check**: the announcement dead,
then `bodySpecA`. -/
noncomputable def programSpecA (hS : S.Sound C ε) :
    Spec (S.program0 C x) (fun _ ↦ False) (fun b h ↦ b = false ∨ S.SchemeWitness C x h) ε 0 0 :=
  (Spec.dead (p := S.announce x) (Post := fun _ _ ↦ False) (L := 0) (T := 0)).bind
    fun a ↦ S.bodySpecA hC hε x a hS

/-- No invalid state at the empty history. -/
theorem programSpecA_invalid_nil (hS : S.Sound C ε) : ¬ (S.programSpecA hC hε x hS).Invalid [] [] := by
  intro hD
  unfold programSpecA at hD
  rw [Spec.bind_invalid] at hD
  rcases hs : (S.announce x).retSplit [] with _ | ⟨a, l₁, l₂⟩
  · exact (Spec.bindInvalid_none hs).1 hD
  · exact ((Spec.bindInvalid_some hs).1 hD).1
      (List.append_eq_nil_iff.1 (VerifierProgram.retSplit_eq_some_iff.1 hs).1.symm).2

/-- **An invalid state at an agreeing out-of-domain answer**: past the announcement `a` along
`l₀`, at the out-of-domain answer `ood` along `l`, where the out-of-domain claim agrees. -/
theorem programSpecA_invalid_ood (hS : S.Sound C ε) {l₀ l : List Ev} {ood : StackClaim}
    (hr : (S.program0 C x).Reach [] (l₀ ++ l)) (ha : (S.announce x).after l₀ = some (.ret a))
    (ho : (rootOod C (S.stackLog x a) (S.rate x a) (S.lanes x a)).after l = some (.ret ood))
    (hag : S.AgreeW x a C dec ood (commits (l₀ ++ l))) :
    (S.programSpecA hC hε x hS).Invalid [] (l₀ ++ l) := by
  have hadm := hS.admissible ha
  have hne : l ≠ [] :=
    ne_nil_of_retSplit (hC.whirSound.commit_eq hadm (S.lanes x a)) (retSplit_self ho)
  -- The runs of the parts.
  have hbody := (reach_of_reach_bind_of_retSplit hr (retSplit_of_after _ l₀ l ha)).2
  rw [List.nil_append] at hbody
  have hcomp : (compile C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).Reach l₀ l := by
    refine reach_of_bind_after hbody (q := restOf C (S.lsi x a) (S.stackLog x a)
      (S.rate x a) ood) ?_
    rw [compile_eq_rootOod, ← List.append_nil l, after_bind_append _ ho]
    simp only [VerifierProgram.after]
  have hoafter : (openingClaims C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).after l =
      some (((S.lsi x a).prog ()).bind fun cs ↦ .ret (cs ++ [ood])) := by
    rw [openingClaims_eq_rootOod, ← List.append_nil l, after_bind_append _ ho]
    simp only [VerifierProgram.after]
  have hoc : (openingClaims C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).Reach l₀ l :=
    reach_of_bind_after (f := C.opening (S.stackLog x a) (S.rate x a)) hcomp hoafter
  have hroot : (rootOod C (S.stackLog x a) (S.rate x a) (S.lanes x a)).Reach l₀ l := by
    rw [openingClaims_eq_rootOod] at hoc
    exact reach_of_bind_after hoc ho
  -- The invalid state along the parts.
  unfold programSpecA
  rw [Spec.bind_invalid]
  refine (Spec.bindInvalid_after (VerifierProgram.retSplit_of_after _ l₀ _ ha) hne).2 ?_
  rw [List.nil_append]
  unfold bodySpecA
  rw [dite_eq_left ⟨l₀, ha⟩]
  unfold tailSpecA
  rw [Spec.congr_invalid]
  obtain ⟨q, hq⟩ := hcomp.after_isSome
  refine Spec.bind_invalid_of_invalid _ _ hoc hoafter ⟨?_, ha⟩
  unfold prefixSpecA
  rw [Spec.congr_invalid]
  exact Spec.bind_invalid_of_invalid _ _ hroot ho ⟨ood, ho, hag⟩

/-- **Where WHIR's extractor first finds a witness**, the agreement's invalid state holds: that is
the out-of-domain answer, at which the out-of-domain claim agrees. -/
theorem programSpecA_invalid_first (hS : S.Sound C ε) (hro : ReadsOnly (S.announce x)) {h : List Ev}
    (hr : (S.program0 C x).Reach [] h) (hw : (S.toIop C (fun _ _ ↦ .ret ())).FirstWitness x
      (S.whirExt C dec x) h) :
    (S.programSpecA hC hε x hS).Invalid [] h := by
  obtain ⟨⟨w, hpe, hR⟩, hfirst⟩ := hw
  unfold whirExt at hpe
  rw [S.annSplit_eq] at hpe
  rcases hs : (S.announce x).retSplit h with _ | ⟨a, l₀, l⟩
  · simp [hs] at hpe
  simp only [hs] at hpe
  obtain ⟨rfl, ha⟩ := retSplit_eq_some_iff.1 hs
  have hadm := hS.admissible ha
  have hcm := hC.whirSound.commit_eq hadm (S.lanes x a)
  obtain ⟨q, hpq, hdq⟩ := Option.bind_eq_some_iff.1 hpe
  rcases hs₂ : (rootOod C (S.stackLog x a) (S.rate x a) (S.lanes x a)).retSplit l with _ | ⟨ood, l₁, l₂⟩
  · simp [whirExtractor, oodSplit_eq, hs₂] at hpq
  obtain ⟨rfl, ho⟩ := retSplit_eq_some_iff.1 hs₂
  rw [whirExtractor_of_split hs₂] at hpq
  -- The first witness is at the out-of-domain answer.
  obtain rfl : l₂ = [] := by
    by_contra hne
    refine hfirst (l₀ ++ l₁) ⟨l₂, by simp⟩ (fun he ↦ hne (by simpa using he)) (.inr ?_)
      ⟨w, ?_, hR⟩
    · obtain ⟨W, m, y, rfl⟩ := rootOod_ret hcm ho
      exact (endsMove_append (List.cons_ne_nil _ _)).2 endsMove_rootOod
    · unfold whirExt
      rw [S.annSplit_eq, retSplit_of_after _ l₀ l₁ ha]
      simp only
      rw [whirExtractor_of_split (retSplit_self ho), hpq]
      exact hdq
  rw [List.append_nil] at hr ⊢
  -- The agreement there.
  obtain ⟨W, hW, hdec⟩ := Option.bind_eq_some_iff.1 hpq
  unfold oodDecode at hdec
  split_ifs at hdec with hu
  obtain rfl := Option.some.inj hdec
  have hbody := (reach_of_reach_bind_of_retSplit hr (retSplit_of_after _ l₀ l₁ ha)).2
  rw [List.nil_append] at hbody
  have hroot : (rootOod C (S.stackLog x a) (S.rate x a) (S.lanes x a)).Reach l₀ l₁ := by
    have hcomp : (compile C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).Reach l₀ l₁ := by
      refine reach_of_bind_after hbody (q := restOf C (S.lsi x a) (S.stackLog x a)
        (S.rate x a) ood) ?_
      rw [compile_eq_rootOod, ← List.append_nil l₁, after_bind_append _ ho]
      simp only [VerifierProgram.after]
    rw [compile_eq_rootOod] at hcomp
    exact reach_of_bind_after hcomp ho
  obtain ⟨honly, hma⟩ := rootOod_ret_data hcm hroot ho
  have hc₀ : commits (l₀ ++ l₁) = commits l₁ := by
    rw [commits_append, hro.commits_nil ha, List.nil_append]
  refine S.programSpecA_invalid_ood hC hε x a hS hr ha ho ?_
  rw [hc₀]
  obtain ⟨hmem, hhold⟩ := hu.exists.choose_spec
  exact ⟨W, _, hW, honly, hmem, hhold,
    fun q' hq' hh ↦ hu.unique ⟨hq', hh⟩ ⟨hmem, hhold⟩, hma, w, hdq, hR⟩

end Agree

end SnarkPiop

/-- **The scheme's extractor agrees with WHIR's on good runs**: `SnarkIopAgrees`. -/
theorem snarkIopAgrees_holds : SnarkIopAgrees := by
  intro S C dec ε hC hε hS hro prover x
  have hf := S.program_failsMore C hS.checkDecides x
  refine ⟨(S.programSpecA hC hε x hS).ofFailsMore hf,
    fun hD ↦ absurd hD (S.programSpecA_invalid_nil hC hε x hS),
    fun h hr _ hw ↦ S.programSpecA_invalid_first hC hε x hS (hro x) (hf.reach hr) hw⟩

/-- **The SNARK's argument is knowledge sound for an extractor of its cut**:
`SnarkArgumentKnowledgeSound`. -/
theorem snarkArgumentKnowledgeSound_holds : SnarkArgumentKnowledgeSound := by
  intro S C dec D cut extract ε δ height n hC hε hS hro hσ hres hprog hfq hext
  let prover : (x : S.Statement) → S.Witness x → Script Unit := fun _ _ ↦ .ret ()
  exact extractorTransfer_holds (S.toIop C prover) S.seeding cut extract (S.whirErrs C ε ε) ε δ
    (S.whirExt C dec) (S.SchemeWitness C) height n hσ
    (snarkIopKnowledgeSound_holds S C dec ε hC hε hS hro
      (fun x l b k h ↦ (hres x).grindBits l b k h) prover)
    (fun x l ↦ S.whirErrs_le hC hε hS x l) hprog hfq
    (snarkIopAgrees_holds S C dec ε hC hε hS hro prover) hext hres

end

end Snark
