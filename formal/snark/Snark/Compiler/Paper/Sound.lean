/-
  Snark.Compiler.Paper.Sound

  The polynomial IOP compiler in WHIR's terms (`Compiler.PaperCompiledKnowledgeSound`), the
  agreement of the two extractors on good runs (`Compiler.ExtractorsAgree`), and a sound scheme
  as a scheme in WHIR's sense (`PolyCommitment.paperSound_of_sound`).
-/

module

public import Snark.Compiler.Paper.Flip
public import Snark.Compiler.Sound
public import Snark.Statement.Compiler.Paper

/-!
# The compiler in WHIR's terms

The compiled verifier is `rootOod` (the root and its out-of-domain sample, returning the
out-of-domain claim `ood`) followed by `restOf ood` (the reduction, then the opening of its claims
with `ood` last), `compile_eq_rootOod`. Its state function (`paperState`), `0` on the empty
history:

* before the out-of-domain answer, outside the doom of `preSpec` (the root, then the out-of-domain
  sample, every round within `2^-g·C(L, 2)·μ/|E|`): `0` from the root on, `1` where the point does
  not separate the root's candidates;
* after the answer `ood`, if WHIR's extractor returns a valid stack (the one candidate consistent
  with `ood` is valid): `1` once a challenge has been drawn after the answer. Every prefix before
  that is a prefix at which the extractor succeeds, and the opening draws a challenge before it
  accepts;
* after the answer otherwise (no consistent candidate is valid): outside the doom of `restSpec`,
  the reduction on the consistent candidates (at most one, none valid, `Reduction.Sound`) and then
  the opening from every candidate refuted (the reduction's claims refute the consistent one, the
  out-of-domain claim the others), its round-by-round soundness made a specification
  (`Spec.ofRbrSound`). The opening never accepts there.

A round in doom flips within the potential (`flipProb_le_V`), the potential within the round's
error after its grind (the specifications' `bound`, every grind at most `64` bits); WHIR's
extractor is constant along a round past the answer (`rootOod` returns right after a read,
`rootOod_ret`).
-/

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
open scoped ENNReal

@[expose] public section

/-! ## The compiled verifier, split at the out-of-domain answer -/

/-- **The compiled verifier after the out-of-domain claim** `ood`: the reduction, then the opening
of its claims with `ood` last. -/
def restOf (C : PolyCommitment) (P : Reduction) (μ R : ℕ) (ood : StackClaim) :
    VerifierProgram Unit :=
  (P.prog.bind fun cs ↦ .ret (cs ++ [ood])).bind (C.opening μ R)

theorem compile_eq_rootOod (C : PolyCommitment) (P : Reduction) (μ R : ℕ) :
    compile C P μ R = (rootOod C μ R).bind (restOf C P μ R) := by
  show (openingClaims C P μ R).bind (C.opening μ R) =
    (rootOod C μ R).bind fun ood ↦ (P.prog.bind fun cs ↦ .ret (cs ++ [ood])).bind (C.opening μ R)
  simp only [openingClaims_eq, rootOod, VerifierProgram.bind_assoc]

theorem openingClaims_eq_rootOod (C : PolyCommitment) (P : Reduction) (μ R : ℕ) :
    openingClaims C P μ R =
      (rootOod C μ R).bind fun ood ↦ P.prog.bind fun cs ↦ .ret (cs ++ [ood]) := by
  simp only [openingClaims_eq, rootOod, VerifierProgram.bind_assoc]

theorem readScalar_after_ret {y : E} {o : List Ev} (h : readScalar.after o = some (.ret y)) :
    o = [Ev.read y] := by
  rcases o with _ | ⟨e, es⟩
  · simp [readScalar, VerifierProgram.after] at h
  · cases e with
    | read x =>
      obtain ⟨rfl, rfl⟩ := after_ret_eq (by simpa [readScalar, VerifierProgram.after] using h)
      rfl
    | _ => simp [readScalar, VerifierProgram.after] at h

theorem sampleChallenge_after_ret {c : E} {o : List Ev}
    (h : sampleChallenge.after o = some (.ret c)) : o = [Ev.sample c] := by
  rcases o with _ | ⟨e, es⟩
  · simp [sampleChallenge, VerifierProgram.after] at h
  · cases e with
    | sample x =>
      obtain ⟨rfl, rfl⟩ := after_ret_eq (by simpa [sampleChallenge, VerifierProgram.after] using h)
      rfl
    | _ => simp [sampleChallenge, VerifierProgram.after] at h

theorem readCommitment_after_ret {ht w : ℕ} {a : List Ev}
    (h : (readCommitment ht w).after a = some (.ret ())) : ∃ W, a = [Ev.commit ht w W] := by
  rcases a with _ | ⟨e, es⟩
  · simp [readCommitment, VerifierProgram.after] at h
  · cases e with
    | commit ht' w' W =>
      simp only [readCommitment, VerifierProgram.after] at h
      split_ifs at h with hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨rfl, -⟩ := after_ret_eq h
      exact ⟨W, rfl⟩
    | _ => simp [readCommitment, VerifierProgram.after] at h

/-- **`rootOod` returns right after the out-of-domain answer**: its runs to a return are the root's
commitment, then the grind and the point, then the prover's read. -/
theorem rootOod_ret {C : PolyCommitment} {μ R ht w : ℕ} (hc : C.commit μ R = readCommitment ht w)
    {l : List Ev} {ood : StackClaim} (h : (rootOod C μ R).after l = some (.ret ood)) :
    ∃ W m y, l = Ev.commit ht w W :: (m ++ [Ev.read y]) := by
  obtain ⟨_, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret h
  rw [hc] at h1
  obtain ⟨W, rfl⟩ := readCommitment_after_ret h1
  rw [oodSample_eq] at h2
  obtain ⟨_, m₁, m₂, rfl, -, h3⟩ := after_bind_ret h2
  obtain ⟨_, n₁, n₂, rfl, -, h4⟩ := after_bind_ret h3
  obtain ⟨y, o₁, o₂, rfl, h5, h6⟩ := after_bind_ret h4
  obtain ⟨rfl, -⟩ := after_ret_eq h6
  obtain rfl := readScalar_after_ret h5
  exact ⟨W, m₁ ++ n₁, y, by simp⟩

theorem endsMove_rootOod {W : Word} {ht w : ℕ} {m : List Ev} {y : E} :
    EndsMove (Ev.commit ht w W :: (m ++ [Ev.read y])) := by
  rw [← List.cons_append, endsMove_append (List.cons_ne_nil _ _)]
  trivial

/-! ## The out-of-domain answer along a history -/

section Split

variable {C : PolyCommitment} {dec : ListDecoder} {μ R : ℕ}

theorem oodSplit_eq (h : List Ev) : oodSplit C μ R h = (rootOod C μ R).retSplit h := by
  unfold oodSplit
  split_ifs with hs
  · exact (retSplit_eq_some_iff.2 hs.choose_spec).symm
  · rcases hr : (rootOod C μ R).retSplit h with _ | ⟨a, l₁, l₂⟩
    · rfl
    · exact absurd ⟨(a, l₁, l₂), retSplit_eq_some_iff.1 hr⟩ hs

theorem paperExtractor_of_split {h l₁ l₂ : List Ev} {ood : StackClaim}
    (hs : (rootOod C μ R).retSplit h = some (ood, l₁, l₂)) :
    paperExtractor C dec μ R h =
      (firstWordC (commits l₁)).bind fun W ↦ oodDecode dec μ R W ood := by
  simp [paperExtractor, oodSplit_eq, hs]

theorem paperExtractor_append {h l₁ l₂ : List Ev} {ood : StackClaim}
    (hs : (rootOod C μ R).retSplit h = some (ood, l₁, l₂)) (m : List Ev) :
    paperExtractor C dec μ R (h ++ m) = paperExtractor C dec μ R h := by
  rw [paperExtractor_of_split hs, paperExtractor_of_split (retSplit_append m hs)]

theorem paperErrors_none {h : List Ev} {L ε : ℝ≥0∞} (hs : (rootOod C μ R).retSplit h = none) :
    paperErrors C μ R L ε h = (2 : ℝ≥0∞)⁻¹ ^ C.oodGrind * oodError (C.listMax μ R) μ := by
  simp [paperErrors, oodSplit_eq, hs]

theorem paperErrors_nil {h l₁ : List Ev} {ood : StackClaim} {L ε : ℝ≥0∞}
    (hs : (rootOod C μ R).retSplit h = some (ood, l₁, [])) : paperErrors C μ R L ε h = L := by
  simp [paperErrors, oodSplit_eq, hs]

theorem paperErrors_cons {h l₁ l₂ : List Ev} {ood : StackClaim} {L ε : ℝ≥0∞}
    (hs : (rootOod C μ R).retSplit h = some (ood, l₁, l₂)) (hne : l₂ ≠ []) :
    paperErrors C μ R L ε h = ε := by
  obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp [paperErrors, oodSplit_eq, hs]

/-- **The decoded candidate consistent with a claim**, where it is the one candidate satisfying
it. -/
theorem oodDecode_eq (hd : C.ListDecodes dec) (hadm : C.Admissible μ R) {W : Word}
    {c : StackClaim} {q : Column μ} (hq : q ∈ C.cands μ R W) (hc : StackClaim.Holds μ c q)
    (hu : ∀ q' ∈ C.cands μ R W, StackClaim.Holds μ c q' → q' = q) :
    oodDecode dec μ R W c = some q := by
  have hex : ∃! q', q' ∈ dec μ R W ∧ StackClaim.Holds μ c q' :=
    ⟨q, ⟨(hd hadm W q).2 hq, hc⟩, fun q' h ↦ hu q' ((hd hadm W q').1 h.1) h.2⟩
  rw [oodDecode, dite_eq_left hex]
  exact congrArg some
    (hu _ ((hd hadm W _).1 hex.exists.choose_spec.1) hex.exists.choose_spec.2)

/-- No split past a history without one, along events that are no prover moves. -/
theorem retSplit_none_ext {ht w : ℕ} (hc : C.commit μ R = readCommitment ht w) {l m : List Ev}
    (hs : (rootOod C μ R).retSplit l = none) (hm : NoMoves m) :
    (rootOod C μ R).retSplit (l ++ m) = none := by
  rcases hs' : (rootOod C μ R).retSplit (l ++ m) with _ | ⟨ood, l₁, l₂⟩
  · rfl
  · exfalso
    obtain ⟨he, ha⟩ := retSplit_eq_some_iff.1 hs'
    rcases List.append_eq_append_iff.1 he with ⟨a', h1, h2⟩ | ⟨c', h1, -⟩
    · rcases eq_or_ne a' [] with rfl | hne
      · rw [List.append_nil] at h1
        subst h1
        rw [retSplit_self ha] at hs
        cases hs
      · obtain ⟨W, m', y, hl₁⟩ := rootOod_ret hc ha
        have hem : EndsMove l₁ := hl₁ ▸ endsMove_rootOod
        rw [h1, endsMove_append hne] at hem
        exact NoMoves.not_endsMove (m := a') (fun e he ↦ hm e (h2 ▸ List.mem_append_left _ he))
          hne hem
    · rw [retSplit_eq_some_iff.2 ⟨h1, ha⟩] at hs
      cases hs

end Split

/-! ## The specifications -/

section Specs

variable {C : PolyCommitment} {dec : ListDecoder} (hC : C.PaperSound dec) {μ R : ℕ}
  (hadm : C.Admissible μ R)

/-- The out-of-domain point's error after its grind. -/
noncomputable abbrev εood (C : PolyCommitment) (μ R : ℕ) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ ^ C.oodGrind * oodError (C.listMax μ R) μ

include hC hadm in
/-- The decoder's list holds the candidates, at most `listMax` of them. -/
theorem cands_bound (W : Word) :
    (C.cands μ R W).Finite ∧ (C.cands μ R W).ncard ≤ C.listMax μ R :=
  ⟨(List.finite_toSet (dec μ R W)).subset fun q hq ↦ (hC.decodes hadm W q).2 hq,
    hC.card_cands_le W hadm⟩

include hC hadm in
/-- **The root and its out-of-domain sample**: from no doom, the root creating `RootDoom`, the
point's round within `εood` after its grind, ending in `OodPost` at the answer. -/
noncomputable def preSpec (he : oodError (C.listMax μ R) μ < 1) :
    Spec (rootOod C μ R) (fun _ ↦ False) (OodPost (firstCands (C.cands μ R)) (RootDoom C μ R))
      (εood C μ R) 0 0 :=
  (Spec.congr (hC.commit_eq hadm).symm (Spec.commitP (Pre := fun _ ↦ False)
    (Post := fun _ h ↦ RootDoom C μ R (commits h)) _ _ (fun _ _ h _ ↦ h.elim)
    (oodLead_le (le_of_eq (by rw [add_zero]))))).bind fun _ ↦
    commitOodSpec C.oodGrind (C.cands μ R) (cands_bound hC hadm) (RootDoom C μ R) he
      (le_of_eq (by rw [add_zero])) zero_le

include hC hadm in
/-- The doom right after a root that leaves the root alone. -/
theorem preSpec_D_root (he : oodError (C.listMax μ R) μ < 1) {e : Ev}
    (hce : (C.commit μ R).after [e] = some (.ret ())) (hpost : RootDoom C μ R (commits [e])) :
    (preSpec hC hadm he).D [] [e] := by
  unfold preSpec
  rw [Spec.bind_D]
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ ?_, Spec.start_D _ _ hpost⟩
  rw [Spec.congr_D]
  exact hpost

/-- **No candidate of the root's word consistent with `ood` is valid.** -/
def RegionI (C : PolyCommitment) (μ R : ℕ) (Valid : Column μ → Prop) (ood : StackClaim)
    (h : List Ev) : Prop :=
  ∀ W, firstWordC (commits h) = some W → ∀ q ∈ C.cands μ R W, StackClaim.Holds μ ood q → ¬ Valid q

/-- **The start of `restOf ood` without a valid consistent candidate**: after the root's
out-of-domain sample, no consistent candidate valid. -/
def PreI (C : PolyCommitment) (μ R : ℕ) (Valid : Column μ → Prop) (ood : StackClaim)
    (h : List Ev) : Prop :=
  OodPost (firstCands (C.cands μ R)) (RootDoom C μ R) ood h ∧ RegionI C μ R Valid ood h

/-- **The opening's start, every candidate refuted**: the claims fit, and every candidate of the
root's word violates one of them. -/
def PoolAll (C : PolyCommitment) (μ R : ℕ) (cs : List StackClaim) (h : List Ev) : Prop :=
  Fit C μ cs ∧ C.Pooled μ R cs (fun _ ↦ True) (commits h)

variable (P : Reduction) {Valid : Column μ → Prop} {ε L : ℝ≥0∞}
  (hP : P.Sound C.maxClaims μ Valid ε L (C.lead μ R C.maxClaims))

include hC hadm hP in
open Classical in
/-- **The reduction after the out-of-domain answer, no consistent candidate valid**: on the
consistent candidates (at most one, none valid), to every candidate refuted by the reduction's
claims with `ood` last. -/
noncomputable def afterOodI (ood : StackClaim) :
    Spec (P.prog.bind fun cs ↦ .ret (cs ++ [ood])) (PreI C μ R Valid ood) (PoolAll C μ R) ε L
      (C.lead μ R C.maxClaims) :=
  (Spec.exPre (ι := Word × List E × E) (Pre := fun i h ↦ (ood = oodClaim i.2.1 i.2.2 ∧
      OodSep (C.cands μ R i.1) i.2.1 ∧
      ∀ q ∈ C.cands μ R i.1, StackClaim.Holds μ ood q → ¬ Valid q) ∧ RootIs C μ R i.1 h) fun i ↦
    if hc : ood = oodClaim i.2.1 i.2.2 ∧ OodSep (C.cands μ R i.1) i.2.1 ∧
        ∀ q ∈ C.cands μ R i.1, StackClaim.Holds μ ood q → ¬ Valid q then
      ((Spec.frame (Classical.choice (hP (oodCands (C.cands μ R i.1) i.2.1 i.2.2)
          ((cands_bound hC hadm i.1).1.subset (oodCands_subset _ _ _))
          (oodCands_ncard_le _ _ _)
          (fun q hq ↦ hc.2.2 q hq.1 (by rw [hc.1]; exact hq.2.1)) _ le_rfl))
        (RootIs C μ R i.1) fun h₀ l hl hJ ↦
          ⟨P.scalarOnly.keep (fun cs ↦ firstWordC cs = some i.1) h₀ l hl hJ.1,
            P.scalarOnly.keep (OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2) h₀ l hl
              hJ.2⟩).mono
        (Pre' := fun h ↦ (ood = oodClaim i.2.1 i.2.2 ∧ OodSep (C.cands μ R i.1) i.2.1 ∧
          ∀ q ∈ C.cands μ R i.1, StackClaim.Holds μ ood q → ¬ Valid q) ∧ RootIs C μ R i.1 h)
        (fun h hp ↦ ⟨fun hn ↦ by
          have hw := hp.2.1
          rw [hn] at hw
          simp [firstWordC] at hw, hp.2⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun cs ↦
      (Spec.ret (Post := PoolAll C μ R) (εmax := ε) (T := C.lead μ R C.maxClaims)
        (cs ++ [ood])).mono
        (fun h hp ↦ by
          obtain ⟨⟨hlen, hma, href⟩, hW, hshape⟩ := hp
          refine ⟨⟨by rw [List.length_append, List.length_singleton]; omega, fun c hc' ↦ ?_⟩,
            hshape, fun W' hW' q hq _ ↦ ?_⟩
          · rcases List.mem_append.1 hc' with hc' | hc'
            · exact hma c hc'
            · rw [List.mem_singleton.1 hc', hc.1]
              exact isMultiaffine_eqEval_any _ μ
          · obtain rfl : W' = i.1 := Option.some.inj (hW'.symm.trans hW)
            rw [hc.1]
            exact exists_violated_of_ood hc.2.1 cs (fun q' hq' hall ↦ by
              obtain ⟨c, hcm, hn⟩ := href q' hq'
              exact hn (hall c hcm)) q hq)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ by
      obtain ⟨⟨z, y, hood, -, ⟨hshape, W, hW⟩, hsep⟩, hreg⟩ := hp
      rw [firstCands_eq hW] at hsep
      exact ⟨(W, z, y), ⟨hood, hsep, hreg W hW⟩, hW, hshape⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- Every candidate refuted: the root alone, and no candidate satisfies the claims. -/
theorem not_prox_of_pooled {cs : List StackClaim} {h : List Ev}
    (hp : C.Pooled μ R cs (fun _ ↦ True) (commits h)) :
    OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 (commits h) ∧
      ¬ C.ProximityClaim μ R cs h := by
  refine ⟨hp.1, fun ⟨W, hW, q, hq, hall⟩ ↦ ?_⟩
  obtain ⟨c, hc, hn⟩ := hp.2 W hW q hq trivial
  exact hn (hall c hc)

include hC hadm in
/-- **The opening as a specification** from every candidate refuted, by its round-by-round
soundness. -/
noncomputable def openSpec (cs : List StackClaim) (hf : Fit C μ cs) :
    Spec (C.opening μ R cs)
      (fun h ↦ OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 (commits h) ∧
        ¬ C.ProximityClaim μ R cs h) (fun _ _ ↦ False) C.err (C.lead μ R cs.length) 0 :=
  Spec.ofRbrSound (fun h₀ hg ↦ hC.opening hadm cs hf.1 hf.2 h₀ hg)
    (by simp [PolyCommitment.openingErrors]) fun l hl ↦ by simp [PolyCommitment.openingErrors, hl]

include hC hadm hP in
open Classical in
/-- **`restOf ood` without a valid consistent candidate**: the reduction, then the opening; the
compiled verifier never accepts there. -/
noncomputable def restSpec (hε : C.err ≤ ε) (ood : StackClaim) :
    Spec (restOf C P μ R ood) (PreI C μ R Valid ood) (fun _ _ ↦ False) ε L 0 :=
  (afterOodI hC hadm P hP ood).bind fun cs ↦
    if hf : Fit C μ cs then
      (openSpec hC hadm cs hf).mono (fun _ hp ↦ not_prox_of_pooled hp.2) (fun _ _ h ↦ h) hε
        (hC.lead_mono hf.1) le_rfl
    else Spec.dead.mono (fun _ hp ↦ hf hp.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end Specs

/-! ## The state function -/

section State

variable {C : PolyCommitment} (dec : ListDecoder) {P : Reduction} {μ R : ℕ}
  {Valid : Column μ → Prop} {ε L ε₁ : ℝ≥0∞}
  (Spre : Spec (rootOod C μ R) (fun _ ↦ False)
    (OodPost (firstCands (C.cands μ R)) (RootDoom C μ R)) ε₁ 0 0)
  (Srest : ∀ ood, Spec (restOf C P μ R ood) (PreI C μ R Valid ood) (fun _ _ ↦ False) ε L 0)

open Classical in
/-- **The state function of the compiled verifier** (module docstring). -/
noncomputable def paperState (l : List Ev) : Prop :=
  l ≠ [] ∧ match (rootOod C μ R).retSplit l with
    | none => ¬ Spre.D [] l ∧ (rootOod C μ R).after l ≠ some .fail
    | some (ood, l₁, l₂) =>
      if ∃ q, paperExtractor C dec μ R l = some q ∧ Valid q then ∃ c, Ev.sample c ∈ l₂
      else ¬ (PreI C μ R Valid ood l₁ ∧ (Srest ood).D l₁ l₂) ∧
        (restOf C P μ R ood).after l₂ ≠ some .fail

theorem paperState_none {l : List Ev} (hs : (rootOod C μ R).retSplit l = none) (hne : l ≠ []) :
    paperState dec Spre Srest l ↔ ¬ Spre.D [] l ∧ (rootOod C μ R).after l ≠ some .fail := by
  unfold paperState
  rw [hs]
  exact and_iff_right hne

theorem paperState_valid {l l₁ l₂ : List Ev} {ood : StackClaim}
    (hs : (rootOod C μ R).retSplit l = some (ood, l₁, l₂)) (hne : l ≠ [])
    (hv : ∃ q, paperExtractor C dec μ R l = some q ∧ Valid q) :
    paperState dec Spre Srest l ↔ ∃ c, Ev.sample c ∈ l₂ := by
  unfold paperState
  rw [hs]
  dsimp only
  rw [ite_eq_left hv]
  exact and_iff_right hne

theorem paperState_invalid {l l₁ l₂ : List Ev} {ood : StackClaim}
    (hs : (rootOod C μ R).retSplit l = some (ood, l₁, l₂)) (hne : l ≠ [])
    (hv : ¬ ∃ q, paperExtractor C dec μ R l = some q ∧ Valid q) :
    paperState dec Spre Srest l ↔ ¬ (PreI C μ R Valid ood l₁ ∧ (Srest ood).D l₁ l₂) ∧
      (restOf C P μ R ood).after l₂ ≠ some .fail := by
  unfold paperState
  rw [hs]
  dsimp only
  rw [ite_eq_right hv]
  exact and_iff_right hne

end State

/-! ## The compiler theorem -/

theorem ne_nil_of_retSplit {C : PolyCommitment} {μ R ht w : ℕ}
    (hc : C.commit μ R = readCommitment ht w) {l l₁ l₂ : List Ev} {ood : StackClaim}
    (hs : (rootOod C μ R).retSplit l = some (ood, l₁, l₂)) : l ≠ [] := by
  obtain ⟨rfl, ha⟩ := retSplit_eq_some_iff.1 hs
  obtain ⟨W, m, y, rfl⟩ := rootOod_ret hc ha
  simp

open Classical in
/-- **The compiled IOP is round-by-round knowledge sound in WHIR's sense**:
`Compiler.PaperCompiledKnowledgeSound`. -/
theorem paperCompiledKnowledgeSound_holds : PaperCompiledKnowledgeSound := by
  intro C dec hC μ R hadm P Valid ε L hP hε he hg Wit Rel decode hdec
  have hc := hC.commit_eq hadm
  set ht := (C.rootShape μ R).1
  set w := (C.rootShape μ R).2
  have hroot : ∀ e, (C.commit μ R).after [e] = some (.ret ()) → RootDoom C μ R (commits [e]) →
      (preSpec hC hadm he).D [] [e] := fun e hce hpost ↦ preSpec_D_root hC hadm he hce hpost
  generalize preSpec hC hadm he = Spre at hroot
  have Srest := restSpec hC hadm P hP hε
  rw [compile_eq_rootOod] at hg ⊢
  have hp0 : ((rootOod C μ R).bind (restOf C P μ R)) =
      .commit ht w (((VerifierProgram.ret ()).bind fun _ ↦ oodSample C.oodGrind μ).bind
        (restOf C P μ R)) := by
    rw [rootOod, hc]; rfl
  have hr0 : (rootOod C μ R).after [] = some (.commit ht w
      ((VerifierProgram.ret ()).bind fun _ ↦ oodSample C.oodGrind μ)) := by
    rw [rootOod, hc]; rfl
  -- After the answer, out of the valid region, the state is the rest's.
  have hI : ∀ {l l₁ l₂ : List Ev} {ood : StackClaim},
      (rootOod C μ R).retSplit l = some (ood, l₁, l₂) →
      ¬ (∃ q, paperExtractor C dec μ R l = some q ∧ Valid q) →
      (paperState dec Spre Srest l ↔ ¬ (PreI C μ R Valid ood l₁ ∧ (Srest ood).D l₁ l₂) ∧
        (restOf C P μ R ood).after l₂ ≠ some .fail) := fun hs hv ↦
    paperState_invalid dec Spre Srest hs (ne_nil_of_retSplit hc hs) hv
  refine ⟨{ St := paperState dec Spre Srest
            empty := Iff.intro (fun h ↦ h.1 rfl) False.elim
            move := ?_
            full := ?_ }, ?_⟩
  · -- The prover moves keep the state `0`.
    intro l e hl he hn
    rcases hs : (rootOod C μ R).retSplit l with _ | ⟨ood, l₁, l₂⟩
    · rcases hs' : (rootOod C μ R).retSplit (l ++ [e]) with _ | ⟨ood, l₁, l₂⟩
      · -- Before the answer: the prefix's doom.
        have hr := reach_of_reach_bind hl hs'
        rw [paperState_none dec Spre Srest hs' (by simp)]
        refine fun h ↦ h.1 ?_
        by_cases h0 : l = []
        · subst h0
          obtain ⟨W, rfl, hw⟩ := reach_snoc_commit hr hr0
          have hce : (C.commit μ R).after [Ev.commit ht w W] = some (.ret ()) := by
            rw [hc]; simp [readCommitment, VerifierProgram.after]
          have hshape := onlyRoot_readCommitment (e := Ev.commit ht w W)
            (fun _ _ _ h ↦ by cases h; exact hw) (by rwa [hc] at hce)
          simpa using hroot _ hce ⟨hshape, hshape.firstWord⟩
        · have hD : Spre.D [] l := by
            by_contra hd
            exact hn ((paperState_none dec Spre Srest hs h0).2 ⟨hd, (reach_snoc_prefix hr).2⟩)
          exact Spre.D_move hr he hD
      · -- The answer: the rest starts in doom, or the valid region's state is `0`.
        obtain ⟨rfl, rfl⟩ := retSplit_concat hs hs'
        obtain ⟨hr, -⟩ := reach_of_reach_bind_of_retSplit hl hs'
        obtain ⟨-, ha⟩ := retSplit_eq_some_iff.1 hs'
        have h0 : l ≠ [] := by
          rintro rfl
          obtain ⟨W, m, y, h⟩ := rootOod_ret hc ha
          simpa using congrArg List.length h
        by_cases hv : ∃ q, paperExtractor C dec μ R (l ++ [e]) = some q ∧ Valid q
        · rw [paperState_valid dec Spre Srest hs' (by simp) hv]
          simp
        · rw [hI hs' hv]
          have hD : Spre.D [] l := by
            by_contra hd
            exact hn ((paperState_none dec Spre Srest hs h0).2
              ⟨hd, (reach_snoc_prefix hr).2⟩)
          have hpost := Spre.post hr ha (Spre.D_move hr he hD)
          rw [List.nil_append] at hpost
          have hreg : RegionI C μ R Valid ood (l ++ [e]) := by
            intro W hW q hq hh hval
            refine hv ⟨q, ?_, hval⟩
            obtain ⟨z, y, rfl, -, -, hsep⟩ := hpost
            rw [firstCands_eq hW] at hsep
            rw [paperExtractor_of_split hs', hW, Option.bind_some]
            refine oodDecode_eq hC.decodes hadm hq hh fun q' hq' hh' ↦ ?_
            by_contra hne
            exact hsep q' hq' q hq hne (hh'.trans hh.symm)
          exact fun h ↦ h.1 ⟨⟨hpost, hreg⟩, (Srest ood).start_D _ ⟨hpost, hreg⟩⟩
    · -- Past the answer: the region is fixed.
      have hs' := retSplit_append [e] hs
      obtain ⟨-, hr⟩ := reach_of_reach_bind_of_retSplit hl hs'
      rw [List.nil_append] at hr
      have hext := paperExtractor_append (dec := dec) hs [e]
      by_cases hv : ∃ q, paperExtractor C dec μ R l = some q ∧ Valid q
      · rw [paperState_valid dec Spre Srest hs' (by simp) (by rwa [hext])]
        have hn' := mt (paperState_valid dec Spre Srest hs (ne_nil_of_retSplit hc hs) hv).2 hn
        rintro ⟨c, hc'⟩
        rcases List.mem_append.1 hc' with hc' | hc'
        · exact hn' ⟨c, hc'⟩
        · rw [← List.mem_singleton.1 hc'] at he
          simp [EndsMove] at he
      · rw [hI hs' (by rwa [hext])]
        have hD : PreI C μ R Valid ood l₁ ∧ (Srest ood).D l₁ l₂ := by
          by_contra hd
          exact hn ((hI hs hv).2 ⟨hd, (reach_snoc_prefix hr).2⟩)
        exact fun h ↦ h.1 ⟨hD.1, (Srest ood).D_move hr he hD.2⟩
  · -- An accepted run has state `1`.
    intro l a hl ha
    rcases hs : (rootOod C μ R).retSplit l with _ | ⟨ood, l₁, l₂⟩
    · exfalso
      rw [after_bind_of_retSplit_eq_none _ _ _ hs] at ha
      obtain ⟨q, hq, hqa⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨b, rfl, -⟩ := bind_eq_ret_iff hqa
      exact after_ne_ret_of_retSplit_eq_none hs b hq
    · rw [after_bind_of_retSplit_eq_some _ hs] at ha
      obtain ⟨-, hr⟩ := reach_of_reach_bind_of_retSplit hl hs
      rw [List.nil_append] at hr
      by_cases hv : ∃ q, paperExtractor C dec μ R l = some q ∧ Valid q
      · rw [paperState_valid dec Spre Srest hs (ne_nil_of_retSplit hc hs) hv]
        unfold restOf at ha
        obtain ⟨cs, m₁, m₂, rfl, -, h2⟩ := after_bind_ret ha
        obtain ⟨c, hc'⟩ := hC.opening_samples hadm cs m₂ (by cases a; exact h2)
        exact ⟨c, List.mem_append_right _ hc'⟩
      · rw [hI hs hv]
        exact ⟨fun hD ↦ (Srest ood).post hr ha hD.2, by rw [ha]; simp⟩
  · -- A round flipping above its error at state `0` extracts.
    intro l q hl hb ha hn hlt
    by_cases hv : ∃ q', paperExtractor C dec μ R l = some q' ∧ Valid q'
    · obtain ⟨q', hq', hval⟩ := hv
      obtain ⟨wt, hw, hrel⟩ := hdec q' hval
      refine ⟨wt, ?_, hrel⟩
      show (paperExtractor C dec μ R l).bind decode = some wt
      rw [hq']
      exact hw
    exfalso
    have hg64 : grindBits l ≤ 64 := grindBits_le_of_reach hg hl
    -- A round whose state is `0` at a node that ends it flips with probability `0`.
    have hzero : ∀ {q' : VerifierProgram Unit}, q = q' →
        (∀ k, q' ≠ .sample k) ∧ (∀ i ps k, q' ≠ .query i ps k) → False := by
      rintro q' rfl hq'
      rw [flipProb_zero_of_not hq' hn, mul_zero] at hlt
      exact absurd hlt (not_lt.2 zero_le)
    rcases eq_or_ne l [] with rfl | h0
    · -- The empty history: the root's commitment is next.
      simp only [VerifierProgram.after, Option.some.injEq] at ha
      rw [hp0] at ha
      exact hzero ha.symm (by simp)
    have hm : EndsMove l := hb.resolve_left h0
    rcases hs : (rootOod C μ R).retSplit l with _ | ⟨ood, l₁, l₂⟩
    · -- Before the answer: the prefix's round.
      rw [after_bind_of_retSplit_eq_none _ _ _ hs] at ha
      obtain ⟨q₀, hq₀, rfl⟩ := Option.map_eq_some_iff.1 ha
      have hr := reach_of_reach_bind hl hs
      have hnone : ∀ m, NoMoves m → (rootOod C μ R).retSplit (l ++ m) = none :=
        fun m hm' ↦ retSplit_none_ext hc hs hm'
      have hbind := flipProb_bind_eq (paperState dec Spre Srest) [] l (restOf C P μ R)
        (fun m hm' a ↦ after_ne_ret_of_retSplit_eq_none (hnone m hm') a) q₀ [] noMoves_nil
        (by simpa using hq₀)
      simp only [List.append_nil] at hbind
      rw [hbind, paperErrors_none hs, grindDiscount_eq hg64] at hlt
      have hstate : ¬ (¬ Spre.D [] l ∧ (rootOod C μ R).after l ≠ some .fail) :=
        fun h ↦ hn ((paperState_none dec Spre Srest hs h0).2 h)
      by_cases hf : (rootOod C μ R).after l = some .fail
      · rw [hq₀, Option.some.injEq] at hf
        subst hf
        rw [flipProb_zero_of_not (q := .fail) (by simp) hn, mul_zero] at hlt
        exact absurd hlt (not_lt.2 zero_le)
      have hD : Spre.D [] l := by
        by_contra hd
        exact hstate ⟨hd, hf⟩
      have hle := flipProb_le_V₀ Spre (paperState dec Spre Srest) (fun m hm' _ hst ↦
        (paperState_none dec Spre Srest (hnone m hm') (by simp [h0])).1 hst) hr hq₀
      exact absurd ((mul_le_mul_of_nonneg_left hle zero_le).trans (Spre.bound hr h0 hm hD))
        (not_le.2 hlt)
    · -- Past the answer, no valid consistent candidate: the rest's round.
      obtain ⟨rfl, -⟩ := retSplit_eq_some_iff.1 hs
      rw [after_bind_of_retSplit_eq_some _ hs] at ha
      obtain ⟨-, hr⟩ := reach_of_reach_bind_of_retSplit hl hs
      rw [List.nil_append] at hr
      have hstate := mt (hI hs hv).2 hn
      by_cases hf : (restOf C P μ R ood).after l₂ = some .fail
      · rw [ha, Option.some.injEq] at hf
        exact hzero hf (by simp)
      have hD : PreI C μ R Valid ood l₁ ∧ (Srest ood).D l₁ l₂ := by
        by_contra hd
        exact hstate ⟨hd, hf⟩
      -- The state along the round is the rest's.
      have hSt : ∀ m, NoMoves m → (restOf C P μ R ood).Reach l₁ (l₂ ++ m) →
          paperState dec Spre Srest (l₁ ++ (l₂ ++ m)) → ¬ (Srest ood).D l₁ (l₂ ++ m) ∧
            (restOf C P μ R ood).after (l₂ ++ m) ≠ some .fail := fun m _ _ hst ↦ by
        have hsm := retSplit_append m hs
        rw [List.append_assoc] at hsm
        have hvm : ¬ ∃ q, paperExtractor C dec μ R (l₁ ++ (l₂ ++ m)) = some q ∧ Valid q := by
          rwa [← List.append_assoc, paperExtractor_append hs]
        obtain ⟨h1, h2⟩ := (hI hsm hvm).1 hst
        exact ⟨fun h ↦ h1 ⟨hD.1, h⟩, h2⟩
      have hle := flipProb_le_V₀ (Srest ood) (fun m ↦ paperState dec Spre Srest (l₁ ++ m)) hSt hr ha
      have hsh := flipProb_shift (paperState dec Spre Srest) [] l₁ q l₂
      rw [List.nil_append] at hsh
      rw [hsh] at hlt
      rcases eq_or_ne l₂ [] with rfl | hne
      · rw [paperErrors_nil hs] at hlt
        have hV := (Srest ood).start_V l₁ hD.1
        exact absurd ((mul_le_of_le_one_left zero_le (grindDiscount_le_one _)).trans
          (hle.trans hV)) (not_le.2 hlt)
      · rw [paperErrors_cons hs hne, grindDiscount_eq hg64, grindBits_append hne] at hlt
        have hbd := (Srest ood).bound hr hne ((endsMove_append hne).1 hm) hD.2
        exact absurd ((mul_le_mul_of_nonneg_left hle zero_le).trans hbd) (not_le.2 hlt)

/-! ## The extractors agree -/

/-- **The extractors agree on good runs**: `Compiler.ExtractorsAgree`. -/
theorem extractorsAgree_holds : ExtractorsAgree := by
  intro C hC dec hd μ R hadm P cs ood h₀ l hh hgood huniq
  obtain ⟨l', hl', W, hW, q, hq, hqc, hqh⟩ := hgood
  obtain rfl := List.append_cancel_left hl'
  -- The composed extractor reads the split where the opening started.
  have hcomp : compiledExtractor C P μ R (h₀ ++ l) = some q := by
    have hex : ∃ s : List StackClaim × List Ev × List Ev,
        h₀ ++ l = s.2.1 ++ s.2.2 ∧ (openingClaims C P μ R).after s.2.1 = some (.ret s.1) :=
      ⟨(cs ++ [ood], h₀, l), rfl, hh⟩
    rw [compiledExtractor, dite_eq_left hex]
    obtain ⟨he, hs'⟩ := hex.choose_spec
    generalize hex.choose = s at he hs' ⊢
    obtain ⟨cs', h₀', l''⟩ := s
    dsimp only at he hs' ⊢
    obtain rfl : h₀' = h₀ := ret_prefix_unique ⟨_, he.symm⟩ ⟨l, rfl⟩ hs' hh
    obtain rfl : l'' = l := (List.append_cancel_left he).symm
    rw [hh, Option.some.injEq, VerifierProgram.ret.injEq] at hs'
    subst hs'
    exact hq
  rw [hcomp]
  -- WHIR's extractor reads the out-of-domain answer, the last claim.
  rw [openingClaims_eq_rootOod] at hh
  obtain ⟨o, l₁, l₂, rfl, h1, h2⟩ := after_bind_ret hh
  obtain ⟨cs', m₁, m₂, rfl, -, h3⟩ := after_bind_ret h2
  obtain ⟨-, hcs⟩ := after_ret_eq h3
  obtain ⟨-, ho⟩ := List.append_inj' hcs rfl
  rw [List.singleton_inj.1 ho] at h1
  have hs : (rootOod C μ R).retSplit (l₁ ++ (m₁ ++ m₂) ++ l) =
      some (ood, l₁, m₁ ++ m₂ ++ l) :=
    retSplit_eq_some_iff.2 ⟨by simp, h1⟩
  rw [paperExtractor_of_split hs]
  obtain ⟨W₀, m, y, rfl⟩ := rootOod_ret (hC.commit_eq hadm) h1
  have hfw : ∀ (ht w : ℕ) (W' : Word) (rest : List Ev),
      firstWordC (commits (Ev.commit ht w W' :: rest)) = some W' := fun _ _ _ _ ↦ by
    simp [commits, firstWordC]
  simp only [List.cons_append] at hW huniq
  rw [hfw] at hW
  obtain rfl := Option.some.inj hW
  rw [hfw, Option.bind_some]
  exact (oodDecode_eq hd hadm hqc (not_not.1 hqh)
    fun q' hq' hh' ↦ huniq _ (hfw _ _ _ _) q' hq' q hqc hh' (not_not.1 hqh)).symm

/-! ## A sound scheme in WHIR's sense -/

/-- **A sound scheme is a scheme in WHIR's sense**, with any list decoder of its words, where the
opening draws a challenge before it accepts and grinds at most `64` bits: the opening's knowledge
contract, for every candidate bad, is round-by-round soundness for the proximity claim. -/
theorem PolyCommitment.paperSound_of_sound {C : PolyCommitment} (hC : C.Sound) {dec : ListDecoder}
    (hd : C.ListDecodes dec)
    (hs : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) (l : List Ev),
      (C.opening μ R claims).after l = some (.ret ()) → ∃ c, Ev.sample c ∈ l)
    (hg : ∀ {μ R : ℕ}, C.Admissible μ R → ∀ (claims : List StackClaim) l b k,
      (C.opening μ R claims).after l = some (.grind b k) → b ≤ 64) :
    C.PaperSound dec where
  commit_eq := hC.commit_eq
  decodes := hd
  card_cands_le := hC.card_cands_le
  lead_mono := hC.lead_mono
  opening_samples := hs
  opening {μ R} hadm claims hcl hma h₀ hroot :=
    rbrSound_of_spec (Classical.choice (hC.opening hadm claims hcl hma (fun _ ↦ True) h₀))
      (fun hn ↦ ⟨hroot, fun W hW q hq _ ↦ by
        by_contra hne
        exact hn ⟨W, hW, q, hq, fun c hc ↦ by_contra fun h ↦ hne ⟨c, hc, h⟩⟩⟩)
      (fun _ _ ⟨_, _, _, _, _, _, _, hb⟩ ↦ hb trivial) (hg hadm claims)

end
end LeanVM.Protocol.Compiler
