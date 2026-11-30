/-
  Snark.Compiler.Sound

  Knowledge soundness of the compiled polynomial IOP (`Compiler.CompiledKnowledgeSound`), for any
  sound polynomial commitment scheme: the root, its OOD sample and the reduction to the opening's
  pooled relation, then the scheme's opening contract, every group of challenges charged once.
-/

module

public import Snark.Compiler.Ood
public import Pcs.Whir.Sound.Sumcheck
public import Pcs.Whir.Sound.Weights

/-!
# Knowledge soundness of the compiled IOP

The compiled verifier's run up to the opening (`openingClaims`) is specified from no doom to the
opening's pooled relation (`prefixSpec`), and the opening is sequenced after it (`appendOpening`):

1. the root (`rootSpec`, the scheme's commitment, one commitment of the root's shape) creates the
   doom `RootDoom`: the commitments are the root alone;
2. the OOD sample (`commitOodSpec`), its point's group charged `C(L, 2)·μ/|E|` after its grind,
   within the scheme's error by its OOD row; then at most one candidate answers the OOD claim
   (`oodCands`);
3. the reduction (`Reduction.Sound`) on the invalid candidate left (`invalidLeft`, at most one),
   with the root's word and shape carried along (`RootIs`; a scalar-only program commits nothing,
   `ScalarOnly.reach_commits`), refutes it; the OOD claim refutes every other candidate
   (`exists_violated_of_ood`), which is the pooled relation (`OpenPre`). The reduction's lead is
   charged at the OOD answer's boundary, and its last group carries the opening's lead for at most
   `maxClaims` claims;
4. `appendOpening`: any opening specified from the pooled relation, with the scheme's error and
   lead `C.lead μ R J` for `J` claims, follows.

`Spec.anchor` restricts a specification from no doom to runs from the empty history, past it, so
that where the compiled verifier returns in doom the history is the whole run: the split where the
opening starts is the one where `openingClaims` returned (`ret_prefix_unique`), and the composed
extractor (`compiledExtractor`) reads it. `compiledKnowledgeSound_holds` assembles the statement.

The multiaffine weights (`isMultiaffine_eqEval_any`, `isMultiaffine_of_multilinear`) are shared
with leanVM's soundness assembly (`Snark/EndToEnd/Sound/Assemble.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

@[expose] public section

/-! ## The weights -/

/-- A weight that is the multilinear extension of its values is multiaffine. -/
theorem isMultiaffine_of_multilinear {μ : ℕ} {w : List E → E} (hw : IsMultilinearFn μ w) :
    IsMultiaffine μ w := by
  have hS : IsMultiaffine μ fun p ↦ ∑ x : Fin (2 ^ μ), w (boolPoint μ x) * eqEval (boolPoint μ x) p :=
    IsMultiaffine.sum _ _ fun x _ ↦ by
      have h := Whir.Sound.isMultiaffine_eqEval (boolPoint μ x)
      rw [show (boolPoint μ x).length = μ by simp [boolPoint]] at h
      exact h.const_mul _
  intro l hl k hk X
  rw [hw (l.set k X) (by simp [hl]), hw (l.set k 0) (by simp [hl]), hw (l.set k 1) (by simp [hl])]
  exact hS l hl k hk X

/-- `zipWith` reads only as much of its right list as its left list is long. -/
theorem zipWith_take_right (f : E → E → E) :
    ∀ (z m : List E), List.zipWith f z m = List.zipWith f z (m.take z.length)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: z, b :: m => by simp [List.zipWith_cons_cons, zipWith_take_right f z m]

/-- `zipWith` reads only as much of its left list as its right list is long. -/
theorem zipWith_take_left (f : E → E → E) :
    ∀ (z m : List E), List.zipWith f z m = List.zipWith f (z.take m.length) m
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: z, b :: m => by simp [List.zipWith_cons_cons, zipWith_take_left f z m]

/-- `eq_eval(z, ·)` is multiaffine in any number of variables. -/
theorem isMultiaffine_eqEval_any (z : List E) (n : ℕ) :
    IsMultiaffine n (eqEval z) := by
  intro l hl k hk X
  rcases le_or_gt z.length n with hz | hz
  · have hcut : ∀ m : List E, eqEval z m = eqEval z (m.take z.length) := fun m ↦ by
      unfold eqEval; rw [zipWith_take_right]
    rw [hcut, hcut (l.set k 0), hcut (l.set k 1)]
    rcases lt_or_ge k z.length with hkz | hkz
    · simp only [List.take_set]
      exact Whir.Sound.isMultiaffine_eqEval z _ (by simp [hl, hz]) k hkz X
    · have hset : ∀ Y, (l.set k Y).take z.length = l.take z.length := fun Y ↦
        List.take_set_of_le hkz
      rw [hset, hset, hset]
      ring
  · have hcut : ∀ m : List E, m.length = n → eqEval z m = eqEval (z.take n) m := fun m hm ↦ by
      unfold eqEval; rw [zipWith_take_left, hm]
    rw [hcut _ (by simp [hl]), hcut _ (by simp [hl]), hcut _ (by simp [hl])]
    have := Whir.Sound.isMultiaffine_eqEval (z.take n)
    rw [List.length_take_of_le hz.le] at this
    exact this l hl k hk X

/-! ## Returns -/

/-- A program returns along at most one prefix of a history. -/
theorem ret_prefix_unique {α : Type} {p : VerifierProgram α} {l l' hist : List Ev} {a a' : α}
    (h1 : l <+: hist) (h2 : l' <+: hist) (ha : p.after l = some (.ret a))
    (ha' : p.after l' = some (.ret a')) : l = l' := by
  rcases le_total l.length l'.length with hlen | hlen
  · obtain ⟨t, rfl⟩ := List.prefix_of_prefix_length_le h1 h2 hlen
    have ht : t = [] := eq_of_after_ret ha (by rw [ha']; rfl)
    rw [ht, List.append_nil]
  · obtain ⟨t, rfl⟩ := List.prefix_of_prefix_length_le h2 h1 hlen
    have ht : t = [] := eq_of_after_ret ha' (by rw [ha]; rfl)
    rw [ht, List.append_nil]

end
end LeanVM.Protocol.EndToEnd.Sound

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

@[expose] public section

variable {α β : Type}

/-! ## Scalar-only programs -/

/-- The program after a history of a scalar-only program is scalar-only. -/
theorem ScalarOnly.after {p q : VerifierProgram α} (hp : ScalarOnly p) :
    ∀ {l : List Ev}, p.after l = some q → ScalarOnly q := by
  intro l
  induction l generalizing p with
  | nil => intro h; simp only [VerifierProgram.after, Option.some.injEq] at h; exact h ▸ hp
  | cons e l ih =>
    intro h
    cases hp with
    | ret a => cases e <;> simp [VerifierProgram.after] at h
    | fail => cases e <;> simp [VerifierProgram.after] at h
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hk _) h
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      exact ih (hk _) h
    | grind b hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
      split at h
      · exact ih hk h
      · cases h

/-- **A scalar-only program commits nothing** along a run. -/
theorem ScalarOnly.reach_commits {p : VerifierProgram α} (hp : ScalarOnly p) {h₀ l : List Ev}
    (hl : p.Reach h₀ l) : commits l = [] := by
  induction hl with
  | nil => rfl
  | read x _ _ ih => simp [commits_append, ih, commits]
  | sample c _ _ ih => simp [commits_append, ih, commits]
  | grind _ _ ih => simp [commits_append, ih, commits]
  | commit word _ ha _ _ => cases hp.after ha
  | query _ ha _ _ => cases hp.after ha

/-- A scalar-only program keeps any property of the commitments. -/
theorem ScalarOnly.keep {p : VerifierProgram α} (hp : ScalarOnly p)
    (J : List (ℕ × ℕ × Word) → Prop) :
    ∀ h₀ l, p.Reach h₀ l → J (commits h₀) → J (commits (h₀ ++ l)) := by
  intro h₀ l hl hJ
  rwa [commits_append, hp.reach_commits hl, List.append_nil]

/-! ## Anchoring at the root -/

open Classical in
/-- **Anchoring at the root**: a specification from no doom, its doom kept to runs from the empty
history past their start, so that where the program returns in doom the history is a whole run
of it to that value. -/
noncomputable def _root_.LeanVM.Protocol.Compile.Spec.anchor {p : VerifierProgram α}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p (fun _ ↦ False) Post εmax L T) :
    Spec p (fun _ ↦ False) (fun a h ↦ Post a h ∧ p.after h = some (.ret a)) εmax L T where
  D h₀ l := S.D h₀ l ∧ h₀ = [] ∧ l ≠ []
  V h₀ l := if h₀ = [] ∧ l ≠ [] then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_D _ h := h.elim
  start_V _ h := h.elim
  read x hl ha hD := ⟨S.read x hl ha hD.1, hD.2.1, by simp⟩
  grind hl ha hD := ⟨S.grind hl ha hD.1, hD.2.1, by simp⟩
  commit word hl ha hw hD := ⟨S.commit word hl ha hw hD.1, hD.2.1, by simp⟩
  sample {h₀ l k} hl ha := by
    by_cases hc : h₀ = [] ∧ l ≠ []
    · rw [ite_eq_left hc]
      calc (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E,
            (if h₀ = [] ∧ l ++ [Ev.sample c] ≠ [] then S.V h₀ (l ++ [Ev.sample c]) else 1)
          = (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, S.V h₀ (l ++ [Ev.sample c]) := by
            congr 1
            exact Finset.sum_congr rfl fun c _ ↦ ite_eq_left ⟨hc.1, by simp⟩
        _ ≤ S.V h₀ l := S.sample hl ha
    · rw [ite_eq_right hc]
      refine avg_le_one _ fun c ↦ ?_
      split_ifs
      exacts [S.le_one _ _, le_rfl]
  query {h₀ l i ps k rows} hl ha hans := by
    by_cases hc : h₀ = [] ∧ l ≠ []
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, by simp⟩]
      exact S.query hl ha hans
    · rw [ite_eq_right hc]
      split_ifs
      exacts [S.le_one _ _, le_rfl]
  moveEnd {h₀ l q} hl ha hm hD := by
    by_cases hc : h₀ = [] ∧ l ≠ []
    · rw [ite_eq_left hc]
      exact S.moveEnd hl ha hm fun hd ↦ hD ⟨hd, hc⟩
    · rw [ite_eq_right hc]
  retEnd {h₀ l a} hl ha hD := by
    by_cases hc : h₀ = [] ∧ l ≠ []
    · rw [ite_eq_left hc]
      exact S.retEnd hl ha fun hd ↦ hD ⟨hd, hc⟩
    · rw [ite_eq_right hc]
  retDoom {h₀ l a} hl ha hD := by
    rw [ite_eq_left hD.2]
    exact S.retDoom hl ha hD.1
  post {h₀ l a} hl ha hD := by
    obtain ⟨hd, rfl, -⟩ := hD
    exact ⟨S.post hl ha hd, by simpa using ha⟩
  bound {h₀ l} hl hne hm hD := by
    rw [ite_eq_left hD.2]
    exact S.bound hl hne hm hD.1

/-- The anchored doom is the doom past the start of a run from the empty history. -/
theorem _root_.LeanVM.Protocol.Compile.Spec.anchor_D {p : VerifierProgram α}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞}
    (S : Spec p (fun _ ↦ False) Post εmax L T) (h₀ l : List Ev) :
    S.anchor.D h₀ l ↔ S.D h₀ l ∧ h₀ = [] ∧ l ≠ [] := Iff.rfl

/-! ## The root -/

/-- The root alone has a word. -/
theorem OnlyRoot.firstWord {ht w : ℕ} {cs : List (ℕ × ℕ × Word)} (h : OnlyRoot ht w cs) :
    ∃ W, firstWordC cs = some W := by
  obtain ⟨-, W, hW, -⟩ := h
  exact ⟨W, by rw [firstWordC, List.head?_eq_getElem?, hW]; rfl⟩

/-- **A well-shaped commitment is the root alone.** -/
theorem onlyRoot_readCommitment {ht w : ℕ} {e : Ev}
    (hw : ∀ ht' w' W, e = Ev.commit ht' w' W → WellShaped w' W)
    (ha : (VerifierProgram.readCommitment ht w).after [e] = some (.ret ())) :
    OnlyRoot ht w (commits [e]) := by
  cases e with
  | commit ht' w' W =>
    simp only [VerifierProgram.readCommitment, VerifierProgram.after] at ha
    split_ifs at ha with hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨rfl, W, rfl, hw _ _ _ rfl⟩
  | _ => simp [VerifierProgram.readCommitment, VerifierProgram.after] at ha

namespace PolyCommitment

variable {C : PolyCommitment}

/-- **The root with any postcondition**: from no doom, the doom after the root is `Post ()`,
created by the commitment. The boundary after the root carries the follower's lead `T`. -/
noncomputable def rootSpec (hC : C.Sound) {μ R : ℕ} (hadm : C.Admissible μ R)
    (Post : Unit → List Ev → Prop) {εmax T : ℝ≥0∞} (hT : T ≤ εmax) :
    Spec (C.commit μ R) (fun _ ↦ False) Post εmax 0 T :=
  Spec.congr (hC.commit_eq hadm).symm (Spec.commitP _ _ (fun _ _ h _ ↦ h.elim) hT)

/-- The doom of the root, right after it: the postcondition. -/
theorem rootSpec_D (hC : C.Sound) {μ R : ℕ} (hadm : C.Admissible μ R)
    (Post : Unit → List Ev → Prop) {εmax T : ℝ≥0∞} (hT : T ≤ εmax) (h₀ : List Ev) (e : Ev) :
    (rootSpec hC hadm Post hT).D h₀ [e] ↔ Post () (h₀ ++ [e]) := by
  rw [rootSpec, Spec.congr_D]
  exact Iff.rfl

end PolyCommitment

open PolyCommitment

/-! ## The opening's start -/

/-- **The claims fit the opening**: at most `C.maxClaims`, with multiaffine weights. -/
def Fit (C : PolyCommitment) (μ : ℕ) (cs : List StackClaim) : Prop :=
  cs.length ≤ C.maxClaims ∧ ∀ c ∈ cs, IsMultiaffine μ c.1

/-- **The opening's precondition**: the claims fit, and the pooled relation from the stacks not
satisfying `Valid`. -/
def OpenPre (C : PolyCommitment) (μ R : ℕ) (Valid : Column μ → Prop) (cs : List StackClaim)
    (h : List Ev) : Prop :=
  Fit C μ cs ∧ C.Pooled μ R cs (fun q ↦ ¬ Valid q) (commits h)

open Classical in
/-- **The opening after the claims**: a program `p` returning claims, specified to the opening's
precondition with an invariant `X` and the follower's lead the opening's for `C.maxClaims`
claims, then an opening `op` specified from the pooled relation with the scheme's error and lead
`C.lead μ R J` for `J` claims. -/
noncomputable def appendOpening {C : PolyCommitment} (hC : C.Sound) {μ R : ℕ}
    {Valid : Column μ → Prop} {p : VerifierProgram (List StackClaim)} {Pre : List Ev → Prop}
    {X : List StackClaim → List Ev → Prop} {Q : β → List Ev → Prop} {ε Lp : ℝ≥0∞}
    (op : List StackClaim → VerifierProgram β)
    (S : Spec p Pre (fun cs h ↦ OpenPre C μ R Valid cs h ∧ X cs h) ε Lp
      (C.lead μ R C.maxClaims))
    (F : ∀ cs, Fit C μ cs → Spec (op cs)
      (fun h ↦ C.Pooled μ R cs (fun q ↦ ¬ Valid q) (commits h) ∧ X cs h) Q C.err
      (C.lead μ R cs.length) 0)
    (hε : C.err ≤ ε) : Spec (p >>= op) Pre Q ε Lp 0 :=
  S.bind' fun cs ↦
    if hf : Fit C μ cs then
      (F cs hf).mono (fun _ hp ↦ ⟨hp.1.2, hp.2⟩) (fun _ _ h ↦ h) hε
        (hC.lead_mono hf.1) le_rfl
    else Spec.dead.mono (fun _ hp ↦ hf hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The compiled run up to the opening -/

/-- `openingClaims` as a chain of `bind`s. -/
theorem openingClaims_eq (C : PolyCommitment) (P : Reduction) (μ R : ℕ) :
    openingClaims C P μ R = (C.commit μ R).bind fun _ ↦ (oodSample C.oodGrind μ).bind fun ood ↦
      P.prog.bind fun cs ↦ .ret (cs ++ [ood]) := rfl

/-- **The doom the root creates**: the commitments are the root alone, with a word. -/
def RootDoom (C : PolyCommitment) (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 cs ∧ ∃ W, firstWordC cs = some W

/-- The root is the commitment of the word `W`, alone. -/
def RootIs (C : PolyCommitment) (μ R : ℕ) (W : Word) (h : List Ev) : Prop :=
  firstWordC (commits h) = some W ∧ OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2 (commits h)

/-- The invalid candidate of the root's word `W` left by the OOD sample at `z` answered by `y`. -/
abbrev invalidLeft (C : PolyCommitment) (μ R : ℕ) (Valid : Column μ → Prop) (W : Word)
    (z : List E) (y : E) : Set (Column μ) :=
  oodCands (C.cands μ R W) z y ∩ {q | ¬ Valid q}

section Prefix

variable {C : PolyCommitment} (hC : C.Sound) {μ R : ℕ} (hadm : C.Admissible μ R)

include hC hadm in
theorem invalidLeft_finite (Valid : Column μ → Prop) (W : Word) (z : List E) (y : E) :
    (invalidLeft C μ R Valid W z y).Finite :=
  ((hC.cands_finite W hadm).subset (oodCands_subset _ z y)).subset Set.inter_subset_left

include hC hadm in
theorem invalidLeft_ncard_le (Valid : Column μ → Prop) (W : Word) (z : List E) (y : E) :
    (invalidLeft C μ R Valid W z y).ncard ≤ 1 :=
  (Set.ncard_le_ncard Set.inter_subset_left
    ((hC.cands_finite W hadm).subset (oodCands_subset _ z y))).trans (oodCands_ncard_le _ z y)

variable (P : Reduction) {Valid : Column μ → Prop} {ε L : ℝ≥0∞}
  (hP : P.Sound C.maxClaims μ Valid ε L (C.lead μ R C.maxClaims))

include hC hadm hP in
open Classical in
/-- **The reduction after the OOD sample**, on the invalid candidate it leaves: from `OodPost`
to the opening's precondition on the reduction's claims with the OOD claim `ood` last. -/
noncomputable def afterOodSpec (ood : StackClaim) :
    Spec (P.prog.bind fun cs ↦ .ret (cs ++ [ood]))
      (OodPost (firstCands (C.cands μ R)) (RootDoom C μ R) ood) (OpenPre C μ R Valid) ε L
      (C.lead μ R C.maxClaims) :=
  (Spec.exPre (ι := Word × List E × E) (Pre := fun i h ↦ ood = oodClaim i.2.1 i.2.2 ∧
      OodSep (C.cands μ R i.1) i.2.1 ∧ RootIs C μ R i.1 h) fun i ↦
    if hc : ood = oodClaim i.2.1 i.2.2 ∧ OodSep (C.cands μ R i.1) i.2.1 then
      ((Spec.frame (Classical.choice (hP (invalidLeft C μ R Valid i.1 i.2.1 i.2.2)
          (invalidLeft_finite hC hadm Valid i.1 i.2.1 i.2.2)
          (invalidLeft_ncard_le hC hadm Valid i.1 i.2.1 i.2.2) (fun _ hq ↦ hq.2) _ le_rfl))
        (RootIs C μ R i.1) fun h₀ l hl hJ ↦
          ⟨P.scalarOnly.keep (fun cs ↦ firstWordC cs = some i.1) h₀ l hl hJ.1,
            P.scalarOnly.keep (OnlyRoot (C.rootShape μ R).1 (C.rootShape μ R).2) h₀ l hl
              hJ.2⟩).mono
        (Pre' := fun h ↦ ood = oodClaim i.2.1 i.2.2 ∧
          OodSep (C.cands μ R i.1) i.2.1 ∧ RootIs C μ R i.1 h)
        (fun h hp ↦ ⟨fun hn ↦ by
          have hw := hp.2.2.1
          rw [hn] at hw
          simp [firstWordC] at hw, hp.2.2⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun cs ↦
      (Spec.ret (Post := OpenPre C μ R Valid) (εmax := ε)
        (T := C.lead μ R C.maxClaims) (cs ++ [ood])).mono
        (fun h hp ↦ by
          obtain ⟨⟨hlen, hma, href⟩, hW, hshape⟩ := hp
          refine ⟨⟨by rw [List.length_append, List.length_singleton]; omega, fun c hc' ↦ ?_⟩,
            hshape, fun W' hW' q hq hbad ↦ ?_⟩
          · rcases List.mem_append.1 hc' with hc' | hc'
            · exact hma c hc'
            · rw [List.mem_singleton.1 hc', hc.1]
              exact isMultiaffine_eqEval_any _ μ
          · obtain rfl : W' = i.1 := Option.some.inj (hW'.symm.trans hW)
            rw [hc.1]
            refine exists_violated_of_ood (hc.2.mono Set.inter_subset_left) cs
              (fun q' hq' hall ↦ ?_) q
              (show q ∈ C.cands μ R i.1 ∩ {q | ¬ Valid q} from ⟨hq, hbad⟩)
            obtain ⟨c, hcm, hn⟩ := href q'
              ⟨mem_oodCands_of_sep hc.2 hq'.1.1 hq'.2.1, hq'.1.2⟩
            exact hn (hall c hcm))
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    else Spec.dead.mono (fun _ hp ↦ hc ⟨hp.1, hp.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
    (fun h hp ↦ by
      obtain ⟨z, y, hood, -, ⟨hshape, W, hW⟩, hsep⟩ := hp
      rw [firstCands_eq hW] at hsep
      exact ⟨(W, z, y), hood, hsep, hW, hshape⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

include hC hadm in
/-- The OOD point's group, after its grind, is within any bound the scheme's error is. -/
theorem ood_le (hε : C.err ≤ ε) :
    (2 : ℝ≥0∞)⁻¹ ^ C.oodGrind * (oodError (C.listMax μ R) μ + 0) ≤ ε := by
  rw [add_zero]
  exact (hC.ood_row hadm).trans hε

include hC hadm hP in
/-- **The compiled run up to the opening**: from no doom, the root creating `RootDoom`, the OOD
sample, then the reduction on the invalid candidate left, to the opening's precondition; lead `0`,
the follower's lead the opening's for `C.maxClaims` claims. -/
noncomputable def prefixSpec (hL : L ≤ ε) (hε : C.err ≤ ε) :
    Spec (openingClaims C P μ R) (fun _ ↦ False) (OpenPre C μ R Valid) ε 0
      (C.lead μ R C.maxClaims) :=
  Spec.congr (openingClaims_eq C P μ R).symm <|
    (rootSpec hC hadm (fun _ h ↦ RootDoom C μ R (commits h))
      (oodLead_le (ood_le hC hadm hε))).bind fun _ ↦
      (commitOodSpec C.oodGrind (C.cands μ R)
        (fun W ↦ ⟨hC.cands_finite W hadm, hC.card_cands_le W hadm⟩) (RootDoom C μ R)
        (hC.ood_lt_one hadm) (ood_le hC hadm hε) hL).bind fun ood ↦
      afterOodSpec hC hadm P hP ood

/-- After the root, `openingClaims` is at the OOD sample: it has not returned. -/
theorem openingClaims_retSplit_root {e : Ev} (hce : (C.commit μ R).after [e] = some (.ret ())) :
    (openingClaims C P μ R).retSplit [e] = none := by
  refine retSplit_eq_none_of_after (q := (oodSample C.oodGrind μ).bind fun ood ↦
    P.prog.bind fun cs ↦ .ret (cs ++ [ood])) ?_ fun a ha ↦ ?_
  · rw [openingClaims_eq, show [e] = [e] ++ [] from rfl, VerifierProgram.after_bind_append _ hce]
    generalize (oodSample C.oodGrind μ).bind (fun ood ↦ P.prog.bind fun cs ↦ .ret (cs ++ [ood])) = q
    cases q <;> rfl
  · obtain ⟨c, hc, -⟩ := bind_eq_ret_iff ha
    exact oodSample_ne_ret _ _ _ hc

include hC hadm hP in
/-- **The doom right after the root** is the root's: wherever the root's commitment `e` leaves
the root alone. -/
theorem prefixSpec_D (hL : L ≤ ε) (hε : C.err ≤ ε) {h₀ : List Ev} {e : Ev}
    (hce : (C.commit μ R).after [e] = some (.ret ()))
    (hpost : RootDoom C μ R (commits (h₀ ++ [e]))) :
    (prefixSpec hC hadm P hP hL hε).D h₀ [e] := by
  rw [prefixSpec, Spec.congr_D]
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ ?_, Spec.start_D _ _ hpost⟩
  exact (rootSpec_D hC hadm _ _ h₀ e).2 hpost

end Prefix

/-! ## The compiled IOP -/

open Classical in
/-- **The compiled IOP is knowledge sound**: `Compiler.CompiledKnowledgeSound`. -/
theorem compiledKnowledgeSound_holds : CompiledKnowledgeSound := by
  intro C hC μ R hadm P Valid ε L hP hL hε
  -- The opening from each start history where `openingClaims` returned its claims.
  let F : ∀ cs, Fit C μ cs → Spec (C.opening μ R cs)
      (fun h ↦ C.Pooled μ R cs (fun q ↦ ¬ Valid q) (commits h) ∧
        (openingClaims C P μ R).after h = some (.ret cs))
      (fun _ h ↦ ∃ cs h₀, (openingClaims C P μ R).after h₀ = some (.ret cs) ∧
        C.ExtractsGood μ R cs (fun q ↦ ¬ Valid q) h₀ h)
      C.err (C.lead μ R cs.length) 0 := fun cs hf ↦
    (Spec.exPre (ι := List Ev) (Pre := fun h₀ h ↦ h = h₀ ∧
        C.Pooled μ R cs (fun q ↦ ¬ Valid q) (commits h) ∧
        (openingClaims C P μ R).after h₀ = some (.ret cs)) fun h₀ ↦
      if hh : (openingClaims C P μ R).after h₀ = some (.ret cs) then
        (Classical.choice (hC.opening hadm cs hf.1 hf.2 (fun q ↦ ¬ Valid q) h₀)).mono
          (fun h hp ↦ ⟨hp.1, hp.2.1⟩) (fun _ h hg ↦ ⟨cs, h₀, hh, hg⟩) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun h hp ↦ hh hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun h hp ↦ ⟨h, rfl, hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let S := (appendOpening hC (X := fun cs h ↦ (openingClaims C P μ R).after h = some (.ret cs))
    (C.opening μ R) (prefixSpec hC hadm P hP hL hε).anchor F hε).anchor
  refine ⟨S.mono (fun _ h ↦ h) (fun _ h hp ↦ ⟨hp.2, ?_⟩) le_rfl le_rfl le_rfl,
    fun hD ↦ hD.2.2 rfl, fun e hce hw ↦ ⟨?_, rfl, List.cons_ne_nil _ _⟩⟩
  · -- The composed extractor reads the split where the opening started.
    obtain ⟨cs, h₀, hh, l, rfl, W, hW, q, hq, hc, hv⟩ := hp.1
    refine ⟨W, hW, q, ?_, hc, not_not.1 hv⟩
    have hex : ∃ s : List StackClaim × List Ev × List Ev,
        h₀ ++ l = s.2.1 ++ s.2.2 ∧ (openingClaims C P μ R).after s.2.1 = some (.ret s.1) :=
      ⟨(cs, h₀, l), rfl, hh⟩
    rw [compiledExtractor, dite_eq_left hex]
    obtain ⟨he, hs'⟩ := hex.choose_spec
    generalize hex.choose = s at he hs' ⊢
    obtain ⟨cs', h₀', l'⟩ := s
    dsimp only at he hs' ⊢
    obtain rfl : h₀' = h₀ := ret_prefix_unique ⟨_, he.symm⟩ ⟨l, rfl⟩ hs' hh
    obtain rfl : l' = l := (List.append_cancel_left he).symm
    rw [hh, Option.some.injEq, VerifierProgram.ret.injEq] at hs'
    subst hs'
    exact hq
  · -- Right after a well-shaped root, the doom is the root's.
    have hshape := onlyRoot_readCommitment hw (by rwa [hC.commit_eq hadm] at hce)
    refine (Spec.bindD_none (openingClaims_retSplit_root P hce)).2 ?_
    exact ⟨prefixSpec_D hC hadm P hP hL hε hce ⟨hshape, hshape.firstWord⟩, rfl,
      List.cons_ne_nil _ _⟩

end
end LeanVM.Protocol.Compiler
