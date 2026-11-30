/-
  Snark.Compiler.FiatShamir.Transform

  The contract of the cut of the SNARK of a polynomial IOP (`SnarkPiop.cutContract`): the program
  is the cut then the opening's final query, its specification is the announcement's (dead) then
  the compiled IOP's, doomed right after the root, and on a good run the extractor of the cut
  returns a witness.
-/

module

public import Snark.Compiler.FiatShamir.Defs
public import Snark.Compiler.Sound

/-!
# The cut contract of the SNARK of a polynomial IOP

For a sound scheme `C` whose opening's cut `K` leaves a final query of error `δ`
(`OpeningCut.Sound`) and an IOP `S` SNARK-ready for `C` with error `ε ≥ C.err` (`SnarkPiop.Sound`),
`S.cutContract K` is the contract of the cut `S.cut K` of `S.program C` (`CutContract`):

* `program_eq`: the program is the announcement, the compiled IOP up to the opening, the opening's
  cut and the final query it leaves (`OpeningCut.Sound.opening_eq` and the monad laws);
* `finalQuery`: what the cut leaves after an announcement is a final query of error `δ`, the scheme
  being admissible there (`SnarkPiop.Sound.admissible`);
* `spec` (`programSpec`): the announcement's specification is dead; at an announcement the
  program returned along, the compiled IOP's is the compiler's (`prefixSpec` then
  `appendOpening`, the opening's from `PolyCommitment.Sound.opening`), its start restricted to the
  histories along which the announcement returned (`Spec.restrictStart`), so that where the
  opening accepts in doom the history splits at the announcement and at `openingClaims`;
* `doomed`: doom holds right after the root (`prefixSpec_D`), which every accepting run with
  well-shaped words commits, the announcement committing nothing (`SnarkPiop.Sound.commits_nil`);
* `Good` (`GoodRun`): the scheme's extractor reads from the split a valid stack; on the cut's run
  it is `K.extract` on the cut's data and the words committed up to the cut
  (`OpeningCut.Sound.extract_eq`, the split unique by `ret_prefix_unique`), and the stack decodes
  to a witness (`SnarkPiop.Sound.decode`), which is `extract_good`.

The SNARK's extractor is the cut's extractor of the contract (`extractor_eq_cutExtractor`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

variable {α β : Type}

/-! ## Programs -/

/-- A sequence has not returned along a history along which its first part has not. -/
theorem retSplit_bind_none {p : VerifierProgram α} {f : α → VerifierProgram β} {l : List Ev}
    (hs : p.retSplit l = none) : (p.bind f).retSplit l = none := by
  rcases h : (p.bind f).retSplit l with _ | ⟨b, l₁, l₂⟩
  · rfl
  · obtain ⟨rfl, h1⟩ := VerifierProgram.retSplit_eq_some_iff.1 h
    obtain ⟨a, m₁, m₂, rfl, ha, -⟩ := after_bind_ret h1
    rw [List.append_assoc, VerifierProgram.retSplit_of_after p m₁ _ ha] at hs
    cases hs

/-- A commitment returns after exactly one commitment event of its shape. -/
theorem readCommitment_after_ret {ht w : ℕ} {l : List Ev}
    (h : (VerifierProgram.readCommitment ht w).after l = some (.ret ())) :
    ∃ W, l = [Ev.commit ht w W] := by
  rcases l with _ | ⟨e, l⟩
  · simp [VerifierProgram.readCommitment, VerifierProgram.after] at h
  · cases e with
    | commit ht' w' W =>
      simp only [VerifierProgram.readCommitment, VerifierProgram.after] at h
      split_ifs at h with hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨rfl, -⟩ := after_ret_eq h
      exact ⟨W, rfl⟩
    | _ => simp [VerifierProgram.readCommitment, VerifierProgram.after] at h

/-- The compiled IOP as a `bind`. -/
theorem compile_eq (C : PolyCommitment) (P : Reduction) (μ R : ℕ) :
    compile C P μ R = (openingClaims C P μ R).bind fun claims ↦ C.opening μ R claims := rfl

/-! ## Restricting the start -/

open Classical in
/-- **Restricting the start**: a specification from no doom, its doom kept to runs whose start
history satisfies `P`, so that where the program returns in doom the history is such a start
followed by a whole run of the program to that value. -/
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.restrictStart {p : VerifierProgram α}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p (fun _ ↦ False) Post εmax L T)
    (P : List Ev → Prop) :
    Spec p (fun _ ↦ False)
      (fun a h ↦ Post a h ∧ ∃ h₀ l, h = h₀ ++ l ∧ P h₀ ∧ p.after l = some (.ret a)) εmax L T where
  D h₀ l := S.D h₀ l ∧ P h₀
  V h₀ l := if P h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D _ h := h.elim
  start_V _ h := h.elim
  read x hl ha hD := ⟨S.read x hl ha hD.1, hD.2⟩
  grind hl ha hD := ⟨S.grind hl ha hD.1, hD.2⟩
  commit word hl ha hw hD := ⟨S.commit word hl ha hw hD.1, hD.2⟩
  sample {h₀ l k} hl ha := by
    by_cases hc : P h₀
    · simp only [ite_eq_left hc]
      exact S.sample hl ha
    · simp only [ite_eq_right hc]
      exact avg_le_one _ fun _ ↦ le_rfl
  query {h₀ l i ps k rows} hl ha hans := by
    by_cases hc : P h₀
    · simp only [ite_eq_left hc]
      exact S.query hl ha hans
    · simp only [ite_eq_right hc, le_refl]
  moveEnd {h₀ l q} hl ha hm hD := by
    by_cases hc : P h₀
    · rw [ite_eq_left hc]
      exact S.moveEnd hl ha hm fun hd ↦ hD ⟨hd, hc⟩
    · rw [ite_eq_right hc]
  retEnd {h₀ l a} hl ha hD := by
    by_cases hc : P h₀
    · rw [ite_eq_left hc]
      exact S.retEnd hl ha fun hd ↦ hD ⟨hd, hc⟩
    · rw [ite_eq_right hc]
  retDoom hl ha hD := by
    rw [ite_eq_left hD.2]
    exact S.retDoom hl ha hD.1
  post {h₀ l a} hl ha hD := ⟨S.post hl ha hD.1, h₀, l, rfl, hD.2, ha⟩
  bound hl hne hm hD := by
    rw [ite_eq_left hD.2]
    exact S.bound hl hne hm hD.1

/-- The restricted doom is the doom from a start satisfying `P`. -/
theorem _root_.LeanVM.Protocol.Compile.Spec.restrictStart_D {p : VerifierProgram α}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p (fun _ ↦ False) Post εmax L T)
    (P : List Ev → Prop) (h₀ l : List Ev) :
    (S.restrictStart P).D h₀ l ↔ S.D h₀ l ∧ P h₀ := Iff.rfl

/-! ## The SNARK of a polynomial IOP -/

namespace SnarkPiop

variable (S : SnarkPiop) {C : PolyCommitment}

/-- The program as a chain of `bind`s. -/
theorem program_eq_bind (C : PolyCommitment) (x : S.Statement) :
    S.program C x = (S.announce x).bind fun a ↦
      (compile C (S.reduction x a) (S.stackLog x a) (S.rate x a)).bind fun _ ↦ .ret true := rfl

/-- The cut as a chain of `bind`s. -/
theorem cut_eq (K : OpeningCut C) (x : S.Statement) :
    S.cut K x = (S.announce x).bind fun a ↦
      (openingClaims C (S.reduction x a) (S.stackLog x a) (S.rate x a)).bind fun claims ↦
        (K.cut (S.stackLog x a) (S.rate x a) claims).bind fun d ↦ .ret ((a, d.1), d.2) := rfl

/-- **The program is the cut, then the final query, then acceptance.** -/
theorem program_eq_cut {K : OpeningCut C} {δ : ℝ≥0∞} (hK : K.Sound δ) (x : S.Statement) :
    S.program C x = (S.cut K x).bind fun r ↦ r.2.bind fun _ ↦ .ret true := by
  rw [program_eq_bind, cut_eq]
  simp only [compile_eq, hK.opening_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The cut leaves a final query** of error `δ`: the scheme is admissible at the
announcement. -/
theorem finalQuery_cut {K : OpeningCut C} {δ ε : ℝ≥0∞} (hK : K.Sound δ) (hS : S.Sound C ε)
    {x : S.Statement} {l : List Ev} {r : (S.Announcement × K.Data) × VerifierProgram Unit}
    (hl : (S.cut K x).after l = some (.ret r)) : FinalQuery δ r.2 := by
  rw [cut_eq] at hl
  obtain ⟨a, l₀, m, rfl, ha, hm⟩ := after_bind_ret hl
  obtain ⟨cs, l₁, m', rfl, -, hm'⟩ := after_bind_ret hm
  obtain ⟨d, l₂, l₃, rfl, hd, hr⟩ := after_bind_ret hm'
  obtain ⟨-, rfl⟩ := after_ret_eq hr
  exact hK.finalQuery (hS.admissible ha) hd

/-- **The claims at `a`**: the history is a run of the announcement returning `a`, then a run of
the compiled IOP up to the opening returning `cs`. -/
def ClaimsAt (C : PolyCommitment) (x : S.Statement) (a : S.Announcement) (cs : List StackClaim)
    (h : List Ev) : Prop :=
  ∃ h₀ l, h = h₀ ++ l ∧ (S.announce x).after h₀ = some (.ret a) ∧
    (openingClaims C (S.reduction x a) (S.stackLog x a) (S.rate x a)).after l = some (.ret cs)

/-- **A good run** of the SNARK on `x`: the announcement returned `a` along `l₀`, the compiled IOP
up to the opening returned the claims `cs` along `l'`, and the scheme's extractor reads from the
history `l₀ ++ l'` before the opening and the opening's transcript `l` a stack valid at `a`. -/
def GoodRun (C : PolyCommitment) (x : S.Statement) (h : List Ev) : Prop :=
  ∃ (a : S.Announcement) (cs : List StackClaim) (l₀ l' l : List Ev), h = l₀ ++ l' ++ l ∧
    (S.announce x).after l₀ = some (.ret a) ∧
    (openingClaims C (S.reduction x a) (S.stackLog x a) (S.rate x a)).after l' = some (.ret cs) ∧
    ∃ q, C.ext (S.stackLog x a) (S.rate x a) cs (l₀ ++ l') l = some q ∧ S.Valid x a q

/-- An opening that finds a good stack from the invalid ones, started at claims at `a`, is a good
run. -/
theorem goodRun_of_extractsGood {x : S.Statement} {a : S.Announcement} {h : List Ev}
    (hg : ∃ cs h₀, S.ClaimsAt C x a cs h₀ ∧
      C.ExtractsGood (S.stackLog x a) (S.rate x a) cs (fun q ↦ ¬ S.Valid x a q) h₀ h) :
    S.GoodRun C x h := by
  obtain ⟨cs, _, ⟨l₀, l', rfl, ha, hcs⟩, l, rfl, -, -, q, hq, -, hv⟩ := hg
  exact ⟨a, cs, l₀, l', l, rfl, ha, hcs, q, hq, not_not.1 hv⟩

/-! ## The specification -/

open Classical in
/-- **The opening of claims `cs` at `a`**, from the pooled relation of the invalid stacks at a
start where the claims at `a` were returned: the scheme's contract (`PolyCommitment.Sound.opening`)
at that start, its extractor finding a valid stack. -/
noncomputable def openingSpec (hC : C.Sound) {x : S.Statement} {a : S.Announcement}
    (hadm : C.Admissible (S.stackLog x a) (S.rate x a)) (cs : List StackClaim)
    (hf : Fit C (S.stackLog x a) cs) :
    Spec (C.opening (S.stackLog x a) (S.rate x a) cs)
      (fun h ↦ C.Pooled (S.stackLog x a) (S.rate x a) cs (fun q ↦ ¬ S.Valid x a q) (commits h) ∧
        S.ClaimsAt C x a cs h)
      (fun _ h ↦ ∃ cs h₀, S.ClaimsAt C x a cs h₀ ∧
        C.ExtractsGood (S.stackLog x a) (S.rate x a) cs (fun q ↦ ¬ S.Valid x a q) h₀ h)
      C.err (C.lead (S.stackLog x a) (S.rate x a) cs.length) 0 :=
  (Spec.exPre (ι := List Ev) (Pre := fun h₀ h ↦ h = h₀ ∧
      C.Pooled (S.stackLog x a) (S.rate x a) cs (fun q ↦ ¬ S.Valid x a q) (commits h) ∧
      S.ClaimsAt C x a cs h₀) fun h₀ ↦
    if hh : S.ClaimsAt C x a cs h₀ then
      (Classical.choice (hC.opening hadm cs hf.1 hf.2 (fun q ↦ ¬ S.Valid x a q) h₀)).mono
        (fun _ hp ↦ ⟨hp.1, hp.2.1⟩) (fun _ _ hg ↦ ⟨cs, h₀, hh, hg⟩) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hh hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ ⟨h, rfl, hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **The compiled IOP at `a`**: the compiler's run up to the opening (`prefixSpec`), its start
restricted to the runs of the announcement returning `a`, then the opening (`appendOpening`). -/
noncomputable def compileSpec (hC : C.Sound) {ε : ℝ≥0∞} (hε : C.err ≤ ε) {x : S.Statement}
    {a : S.Announcement} (hadm : C.Admissible (S.stackLog x a) (S.rate x a)) {L : ℝ≥0∞}
    (hL : L ≤ ε)
    (hP : (S.reduction x a).Sound C.maxClaims (S.stackLog x a) (S.Valid x a) ε L
      (C.lead (S.stackLog x a) (S.rate x a) C.maxClaims)) :
    Spec (compile C (S.reduction x a) (S.stackLog x a) (S.rate x a)) (fun _ ↦ False)
      (fun _ h ↦ ∃ cs h₀, S.ClaimsAt C x a cs h₀ ∧
        C.ExtractsGood (S.stackLog x a) (S.rate x a) cs (fun q ↦ ¬ S.Valid x a q) h₀ h) ε 0 0 :=
  appendOpening hC (X := S.ClaimsAt C x a) (C.opening (S.stackLog x a) (S.rate x a))
    ((prefixSpec hC hadm (S.reduction x a) hP hL hε).restrictStart
      fun h₀ ↦ (S.announce x).after h₀ = some (.ret a))
    (S.openingSpec hC hadm) hε

/-- **After the announcement `a`**: the compiled IOP, then acceptance on a good run. -/
noncomputable def tailSpec (hC : C.Sound) {ε : ℝ≥0∞} (hε : C.err ≤ ε) {x : S.Statement}
    {a : S.Announcement} (hadm : C.Admissible (S.stackLog x a) (S.rate x a)) {L : ℝ≥0∞}
    (hL : L ≤ ε)
    (hP : (S.reduction x a).Sound C.maxClaims (S.stackLog x a) (S.Valid x a) ε L
      (C.lead (S.stackLog x a) (S.rate x a) C.maxClaims)) :
    Spec ((compile C (S.reduction x a) (S.stackLog x a) (S.rate x a)).bind fun _ ↦ .ret true)
      (fun _ ↦ False) (fun b h ↦ b = false ∨ S.GoodRun C x h) ε 0 0 :=
  (S.compileSpec hC hε hadm hL hP).bind fun _ ↦
    (Spec.ret (Post := fun b h ↦ b = false ∨ S.GoodRun C x h) (εmax := ε) (T := 0) true).mono
      (fun _ hp ↦ Or.inr (S.goodRun_of_extractsGood hp)) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

open Classical in
/-- **After the announcement `a`**: `tailSpec` where the announcement returns `a` along some
history (the scheme admissible and the reduction sound there), dead otherwise. -/
noncomputable def bodySpec (hC : C.Sound) {ε : ℝ≥0∞} (hε : C.err ≤ ε) (hS : S.Sound C ε)
    (x : S.Statement) (a : S.Announcement) :
    Spec ((compile C (S.reduction x a) (S.stackLog x a) (S.rate x a)).bind fun _ ↦ .ret true)
      (fun _ ↦ False) (fun b h ↦ b = false ∨ S.GoodRun C x h) ε 0 0 :=
  if h : ∃ l, (S.announce x).after l = some (.ret a) then
    S.tailSpec hC hε (hS.admissible h.choose_spec) (hS.reduction h.choose_spec).choose_spec.1
      (hS.reduction h.choose_spec).choose_spec.2
  else Spec.dead

/-- **The specification of the program**: the announcement's, dead, then `bodySpec`; from no
doom, every group within `ε` after its grind, an accepting return in doom a good run. -/
noncomputable def programSpec (hC : C.Sound) {ε : ℝ≥0∞} (hε : C.err ≤ ε) (hS : S.Sound C ε)
    (x : S.Statement) :
    Spec (S.program C x) (fun _ ↦ False) (fun b h ↦ b = false ∨ S.GoodRun C x h) ε 0 0 :=
  (Spec.dead (p := S.announce x) (Post := fun _ _ ↦ False) (L := 0) (T := 0)).bind
    (S.bodySpec hC hε hS x)

variable (hC : C.Sound) {ε : ℝ≥0∞} (hε : C.err ≤ ε) (hS : S.Sound C ε)

/-- **No doom at the empty history**: the announcement's specification is dead. -/
theorem programSpec_D_nil (x : S.Statement) : ¬ (S.programSpec hC hε hS x).D [] [] := by
  intro hD
  unfold programSpec at hD
  rw [Spec.bind_D] at hD
  rcases hs : (S.announce x).retSplit [] with _ | ⟨a, l₁, l₂⟩
  · exact (Spec.bindD_none hs).1 hD
  · exact ((Spec.bindD_some hs).1 hD).1
      (List.append_eq_nil_iff.1 (VerifierProgram.retSplit_eq_some_iff.1 hs).1.symm).2

/-- **The doom right after the root**, after the announcement `a` returned along `la`: the root's
postcondition. -/
theorem tailSpec_D_root {x : S.Statement} {a : S.Announcement}
    (hadm : C.Admissible (S.stackLog x a) (S.rate x a)) {L : ℝ≥0∞} (hL : L ≤ ε)
    (hP : (S.reduction x a).Sound C.maxClaims (S.stackLog x a) (S.Valid x a) ε L
      (C.lead (S.stackLog x a) (S.rate x a) C.maxClaims))
    {la : List Ev} {e : Ev} (hla : (S.announce x).after la = some (.ret a))
    (hce : (C.commit (S.stackLog x a) (S.rate x a)).after [e] = some (.ret ()))
    (hpost : RootDoom C (S.stackLog x a) (S.rate x a) (commits (la ++ [e]))) :
    (S.tailSpec hC hε hadm hL hP).D la [e] := by
  have hs : (openingClaims C (S.reduction x a) (S.stackLog x a) (S.rate x a)).retSplit [e] =
      none := openingClaims_retSplit_root _ hce
  have hs' : (compile C (S.reduction x a) (S.stackLog x a) (S.rate x a)).retSplit [e] = none :=
    retSplit_bind_none hs
  unfold tailSpec
  rw [Spec.bind_D]
  refine (Spec.bindD_none hs').2 ?_
  unfold compileSpec
  refine (Spec.bindD_none hs).2 ?_
  exact (Spec.restrictStart_D _ _ _ _).2 ⟨prefixSpec_D hC hadm _ hP hL hε hce hpost, hla⟩

/-- `bodySpec`'s doom right after the root, after the announcement `a` returned along `la`. -/
theorem bodySpec_D_root {x : S.Statement} {a : S.Announcement} {la : List Ev} {e : Ev}
    (hla : (S.announce x).after la = some (.ret a))
    (hce : (C.commit (S.stackLog x a) (S.rate x a)).after [e] = some (.ret ()))
    (hpost : RootDoom C (S.stackLog x a) (S.rate x a) (commits (la ++ [e]))) :
    (S.bodySpec hC hε hS x a).D la [e] := by
  unfold bodySpec
  rw [dite_eq_left ⟨la, hla⟩]
  exact S.tailSpec_D_root hC hε _ _ _ hla hce hpost

/-- **An accepting run with well-shaped words is doomed right after the root**: the announcement
commits nothing, and the root alone is a commitment of its shape. -/
theorem programSpec_doomed {x : S.Statement} {h : List Ev}
    (hafter : (S.program C x).after h = some (.ret true))
    (hw : ∀ ht w W, Ev.commit ht w W ∈ h → WellShaped w W) :
    ∃ h₀, h₀ <+: h ∧ Boundary h₀ ∧ (S.programSpec hC hε hS x).D [] h₀ := by
  rw [program_eq_bind] at hafter
  obtain ⟨a, la, m, rfl, hla, hm⟩ := after_bind_ret hafter
  obtain ⟨⟨⟩, mc, m₂, rfl, hc, -⟩ := after_bind_ret hm
  rw [compile_eq] at hc
  obtain ⟨cs, mo, mk, rfl, ho, -⟩ := after_bind_ret hc
  rw [openingClaims_eq] at ho
  obtain ⟨⟨⟩, lc, mr, rfl, hlc, -⟩ := after_bind_ret ho
  have hadm := hS.admissible hla
  obtain ⟨W, rfl⟩ := readCommitment_after_ret (by rwa [hC.commit_eq hadm] at hlc)
  set e := Ev.commit (C.rootShape (S.stackLog x a) (S.rate x a)).1
    (C.rootShape (S.stackLog x a) (S.rate x a)).2 W
  have hwe : ∀ ht' w' W', e = Ev.commit ht' w' W' → WellShaped w' W' :=
    fun ht' w' W' he' ↦ hw ht' w' W' (by rw [← he']; simp)
  have hshape := onlyRoot_readCommitment hwe (by rwa [hC.commit_eq hadm] at hlc)
  refine ⟨la ++ [e], ⟨mr ++ mk ++ m₂, by simp⟩, Rom.boundary_append_commit _ _ _ _, ?_⟩
  unfold programSpec
  rw [Spec.bind_D]
  refine (Spec.bindD_after (VerifierProgram.retSplit_of_after _ la _ hla)
    (List.cons_ne_nil _ _)).2 ?_
  rw [List.nil_append]
  refine S.bodySpec_D_root hC hε hS hla hlc ?_
  rw [commits_append, hS.commits_nil hla, List.nil_append]
  exact ⟨hshape, hshape.firstWord⟩

include hS in
/-- **On a good run the extractor returns a witness**: the good run's split is the cut's, the
scheme's extractor there is `K.extract` on the cut's data and the words committed up to the cut,
and the valid stack it returns decodes to a witness. -/
theorem extract_good_cut {K : OpeningCut C} {δ : ℝ≥0∞} (hK : K.Sound δ) {x : S.Statement}
    {l₁ l₂ : List Ev} {r : (S.Announcement × K.Data) × VerifierProgram Unit}
    (hl₁ : (S.cut K x).after l₁ = some (.ret r))
    (hl₂ : (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true))
    (hG : S.GoodRun C x (l₁ ++ l₂)) :
    ∃ w, (K.extract (S.stackLog x r.1.1) (S.rate x r.1.1) r.1.2 (commits l₁)).bind
      (S.decode x r.1.1) = some w ∧ S.Relation x w := by
  rw [cut_eq] at hl₁
  obtain ⟨a, la, m, rfl, ha, hm⟩ := after_bind_ret hl₁
  obtain ⟨cs, lo, m', rfl, hcs, hm'⟩ := after_bind_ret hm
  obtain ⟨d, lk, l₃, rfl, hd, hr⟩ := after_bind_ret hm'
  obtain ⟨rfl, rfl⟩ := after_ret_eq hr
  obtain ⟨⟨⟩, lq, l₄, rfl, hq, hr'⟩ := after_bind_ret hl₂
  obtain ⟨rfl, -⟩ := after_ret_eq hr'
  obtain ⟨a', cs', l₀, l', l, hh, ha', hcs', q, hext, hv⟩ := hG
  simp only [List.append_nil, List.append_assoc] at hh
  obtain rfl := ret_prefix_unique ⟨_, hh⟩ (List.prefix_append _ _) ha ha'
  obtain rfl := VerifierProgram.ret.inj (Option.some.inj (ha.symm.trans ha'))
  have hh' := List.append_cancel_left hh
  obtain rfl := ret_prefix_unique ⟨_, hh'⟩ (List.prefix_append _ _) hcs hcs'
  obtain rfl := VerifierProgram.ret.inj (Option.some.inj (hcs.symm.trans hcs'))
  obtain rfl := List.append_cancel_left hh'
  have hK' := hK.extract_eq (h₀ := la ++ lo) (hS.admissible ha) hd hq
  rw [hext] at hK'
  obtain ⟨w, hw, hR⟩ := hS.decode q ha hv
  refine ⟨w, ?_, hR⟩
  simp only [List.append_nil, ← List.append_assoc, ← hK', Option.bind_some, hw]

end SnarkPiop

/-! ## The cut contract -/

/-- **The cut contract of the SNARK of a polynomial IOP**: the data are the announcement and the
opening cut's data, the cut is `SnarkPiop.cut`, the extractor `K.extract` on the cut's data then
the decoder; the good runs are `SnarkPiop.GoodRun`, the specification `SnarkPiop.programSpec`. -/
noncomputable def SnarkPiop.cutContract (S : SnarkPiop) {C : PolyCommitment} (K : OpeningCut C)
    {ε δ : ℝ≥0∞} (hC : C.Sound) (hK : K.Sound δ) (hε : C.err ≤ ε) (hS : S.Sound C ε) :
    CutContract (S.argument C) S.Relation ε δ where
  Data := S.Announcement × K.Data
  cut := S.cut K
  extract x d words := (K.extract (S.stackLog x d.1) (S.rate x d.1) d.2 words).bind (S.decode x d.1)
  program_eq := S.program_eq_cut hK
  finalQuery hl := S.finalQuery_cut hK hS hl
  Good := S.GoodRun C
  spec := S.programSpec hC hε hS
  spec_nil := S.programSpec_D_nil hC hε hS
  doomed hafter hw := S.programSpec_doomed hC hε hS hafter hw
  extract_good hl₁ hl₂ hG := S.extract_good_cut hS hK hl₁ hl₂ hG

/-- **The SNARK's extractor is the cut's extractor** of its cut contract. -/
theorem SnarkPiop.extractor_eq_cutExtractor (S : SnarkPiop) {C : PolyCommitment}
    (K : OpeningCut C) {ε δ : ℝ≥0∞} (hC : C.Sound) (hK : K.Sound δ) (hε : C.err ≤ ε)
    (hS : S.Sound C ε) :
    S.extractor K = cutExtractor S.seeding (S.cutContract K hC hK hε hS).cut
      (S.cutContract K hC hK hε hS).extract := rfl

end LeanVM.Protocol.Compiler

end
