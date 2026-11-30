/-
  Pcs.Piop.Sound

  Knowledge soundness of the compiled polynomial IOP (`Pcs.Piop.CompiledKnowledgeSound`): the
  stack's root, its OOD sample and the reduction to the opening's pooled relation, then the
  stacked opening's contract, every group of challenges charged once.
-/

module

public import Pcs.Piop.Ood
public import Pcs.FiatShamir.Compile.SpecRules.Frame
public import Pcs.Whir.Sound.Sumcheck
public import Pcs.Whir.Sound.Weights
import Pcs.Whir.Params.Opening

/-!
# Knowledge soundness of the compiled IOP

The compiled verifier's run up to the opening (`openingClaims`) is specified from no doom to the
opening's pooled relation (`prefixSpec`), and the opening is sequenced after it (`appendOpening`):

1. the stack's root (`commitSpec`) creates the doom `RootDoom`: the commitments have level 0's
   shape;
2. the OOD sample (`commitOodSpec`), its point's group charged `C(L, 2)·μ/|E|` after its grind,
   within `εmsg` by the scheme's OOD row; then at most one candidate answers the OOD claim
   (`oodCands`);
3. the reduction (`Reduction.Sound`) on the invalid candidate left (`invalidLeft`, at most one),
   with the root's word and shape carried along (`RootIs`; a scalar-only program commits nothing,
   `ScalarOnly.reach_commits`), refutes it; the OOD claim refutes every other candidate
   (`exists_violated_of_ood`), which is the pooled relation (`OpenPre`). The reduction's lead is
   charged at the OOD answer's boundary, and its last group carries the opening's batching lead
   `(J − 1)·L/|E|`, at most `eBatchOf maxStackedClaims L`;
4. `appendOpening`: any opening specified from the pooled relation, with error `εmsg` and lead
   `eBatchOf J L` for `J` claims, follows.

`Spec.anchor` restricts a specification from no doom to runs from the empty history, past it, so
that where the compiled verifier returns in doom the history is the whole run: the split where the
opening starts is the one where `openingClaims` returned (`ret_prefix_unique`), and the composed
extractor (`compiledExtractor`) reads it. `compiledKnowledgeSound_holds` assembles the statement.

The error arithmetic (`discount_le`), the multiaffine weights (`isMultiaffine_eqEval_any`,
`isMultiaffine_of_multilinear`) and the root's word (`firstWordC_of_shape`) are the soundness
assembly's, shared with leanVM's (`Snark/EndToEnd/Sound/Assemble.lean`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)
open scoped ENNReal

@[expose] public section

/-! ## The error arithmetic -/

/-- **A message of error `N/|E|`, `N ≤ 2^(b+3)`, ground by `b` bits, is at most `2^-125`.** -/
theorem discount_le (b N : ℕ) (hN : N ≤ 2 ^ (b + 3)) :
    (2 : ℝ≥0∞)⁻¹ ^ b * ((N : ℝ≥0∞) / Fintype.card E) ≤ εmsg := by
  have hN' : (N : ℝ≥0∞) ≤ 2 ^ (b + 3) := by exact_mod_cast hN
  rw [Protocol.card_E, εmsg, securityBits, Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  calc (2 : ℝ≥0∞)⁻¹ ^ b * ((N : ℝ≥0∞) / 2 ^ 128)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ b * (2 ^ (b + 3) / 2 ^ 128) := by gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ b * (2 ^ 3 / 2 ^ 128) := by
        rw [pow_add, mul_div_assoc, mul_assoc]
    _ = 2 ^ 3 / 2 ^ 128 := by rw [h2, one_mul]
    _ = (2 : ℝ≥0∞)⁻¹ ^ 125 := by
        rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 3 * 2 ^ 125 by rw [← pow_add],
          ENNReal.div_eq_inv_mul, ENNReal.mul_inv (by simp) (by simp),
          mul_comm ((2 : ℝ≥0∞) ^ 3)⁻¹, mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp),
          mul_one, ENNReal.inv_pow]

/-- An error `N/|E|` with `N ≤ 2^127` is below `1`. -/
theorem div_card_lt_one {N : ℕ} (hN : N ≤ 2 ^ 127) : (N : ℝ≥0∞) / Fintype.card E < 1 := by
  rw [Protocol.card_E, ENNReal.div_lt_iff (by simp) (by simp), one_mul]
  exact_mod_cast lt_of_le_of_lt hN (by norm_num)

/-- The batching lead grows with the number of claims. -/
theorem eBatchOf_mono {J J' : ℕ} (L : ℕ) (h : J ≤ J') : eBatchOf J L ≤ eBatchOf J' L := by
  unfold eBatchOf
  gcongr

/-! ## The root and the weights -/

/-- The root of level 0's shape has a word. -/
theorem firstWordC_of_shape {μ R : ℕ} {cs : List (ℕ × ℕ × Word)}
    (h : Whir.Sound.ShapeOK₀ μ R cs) : ∃ W, firstWordC cs = some W := by
  obtain ⟨-, W, hW, -⟩ := h
  exact ⟨W, by rw [firstWordC, List.head?_eq_getElem?, hW]; rfl⟩

/-- A weight that is the multilinear extension of its values is multiaffine. -/
theorem isMultiaffine_of_multilinear {μ : ℕ} {w : List E → E} (hw : IsMultilinearFn μ w) :
    IsMultiaffine μ w := by
  have hS : IsMultiaffine μ fun p ↦ ∑ x : Fin (2 ^ μ), w (boolPoint μ x) * eqEval (boolPoint μ x) p :=
    Whir.Sound.IsMultiaffine.sum _ _ fun x _ ↦ by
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

namespace LeanVM.Protocol.Pcs.Piop

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound (IsMultiaffine ShapeOK₀)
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

/-! ## The opening's start -/

/-- **The claims fit the opening**: at most `maxStackedClaims`, with multiaffine weights. -/
def Fit (μ : ℕ) (cs : List StackClaim) : Prop :=
  cs.length ≤ maxStackedClaims ∧ ∀ c ∈ cs, IsMultiaffine μ c.1

/-- **The opening's precondition**: the claims fit, and the pooled relation at the threshold
`thr μ R` from the stacks not satisfying `Valid`. -/
def OpenPre (thr : ℕ → ℕ → ℕ) (μ R : ℕ) (Valid : Column μ → Prop) (cs : List StackClaim)
    (h : List Ev) : Prop :=
  Fit μ cs ∧ Pooled μ R (thr μ R) cs (fun q ↦ ¬ Valid q) (commits h)

open Classical in
/-- **The opening after the claims**: a program `p` returning claims, specified to the opening's
precondition with an invariant `X` and the follower's lead `eBatchOf maxStackedClaims Lmax`, then
an opening `op` specified from the pooled relation with error `εmsg` and lead `eBatchOf J Lmax`
for `J` claims. -/
noncomputable def appendOpening {thr : ℕ → ℕ → ℕ} {μ R : ℕ} {Valid : Column μ → Prop}
    {p : VerifierProgram (List StackClaim)} {Pre : List Ev → Prop}
    {X : List StackClaim → List Ev → Prop} {Q : β → List Ev → Prop} {ε Lp : ℝ≥0∞} {Lmax : ℕ}
    (op : List StackClaim → VerifierProgram β)
    (S : Spec p Pre (fun cs h ↦ OpenPre thr μ R Valid cs h ∧ X cs h) ε Lp
      (eBatchOf maxStackedClaims Lmax))
    (F : ∀ cs, Fit μ cs → Spec (op cs)
      (fun h ↦ Pooled μ R (thr μ R) cs (fun q ↦ ¬ Valid q) (commits h) ∧ X cs h) Q εmsg
      (eBatchOf cs.length Lmax) 0)
    (hε : εmsg ≤ ε) : Spec (p >>= op) Pre Q ε Lp 0 :=
  S.bind' fun cs ↦
    if hf : Fit μ cs then
      (F cs hf).mono (fun _ hp ↦ ⟨hp.1.2, hp.2⟩) (fun _ _ h ↦ h) hε
        (eBatchOf_mono Lmax hf.1) le_rfl
    else Spec.dead.mono (fun _ hp ↦ hf hp.1.1) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The compiled run up to the opening -/

/-- `openingClaims` as a chain of `bind`s. -/
theorem openingClaims_eq (μ R : ℕ) (P : Reduction) :
    openingClaims μ R P = (commitStack μ R).bind fun _ ↦ (readOod μ).bind fun ood ↦
      P.prog.bind fun cs ↦ .ret (cs ++ [ood]) := rfl

/-- **The doom the root creates**: the commitments have level 0's shape and a word. -/
def RootDoom (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  ShapeOK₀ μ R cs ∧ ∃ W, firstWordC cs = some W

/-- The root is the commitment of the word `W`, of level 0's shape. -/
def RootIs (μ R : ℕ) (W : Word) (h : List Ev) : Prop :=
  firstWordC (commits h) = some W ∧ ShapeOK₀ μ R (commits h)

/-- The invalid candidate of the root's word `W` left by the OOD sample at `z` answered by `y`. -/
abbrev invalidLeft (thr : ℕ → ℕ → ℕ) (μ R : ℕ) (Valid : Column μ → Prop) (W : Word) (z : List E)
    (y : E) : Set (Column μ) :=
  oodCands (Candidates μ R (thr μ R) W) z y ∩ {q | ¬ Valid q}

section Prefix

variable {thr listMax : ℕ → ℕ → ℕ} {ext : OpeningExtractor}
  (hs : StackedOpeningSoundWith thr listMax ext) {μ R : ℕ} (hadm : Whir.Admissible μ R)

include hs hadm in
theorem invalidLeft_finite (Valid : Column μ → Prop) (W : Word) (z : List E) (y : E) :
    (invalidLeft thr μ R Valid W z y).Finite :=
  ((hs.candidates_finite W hadm).subset (oodCands_subset _ z y)).subset Set.inter_subset_left

include hs hadm in
theorem invalidLeft_ncard_le (Valid : Column μ → Prop) (W : Word) (z : List E) (y : E) :
    (invalidLeft thr μ R Valid W z y).ncard ≤ 1 :=
  (Set.ncard_le_ncard Set.inter_subset_left
    ((hs.candidates_finite W hadm).subset (oodCands_subset _ z y))).trans (oodCands_ncard_le _ z y)

include hadm in
/-- The stack has at least one variable. -/
theorem ne_zero_of_admissible : μ ≠ 0 := by
  have := hadm.1
  simp only [Whir.minLogStack] at this
  omega

include hs hadm in
/-- The OOD error is below `1`. -/
theorem oodError_lt_one : oodError (listMax μ R) μ < 1 := by
  unfold oodError
  exact div_card_lt_one ((hs.ood_row hadm).trans (Nat.pow_le_pow_right (by norm_num) (by decide)))

include hs hadm in
/-- The OOD point's group, after its grind, is within `εmsg`. -/
theorem ood_le_εmsg :
    (2 : ℝ≥0∞)⁻¹ ^ Whir.oodGrindingBits * (oodError (listMax μ R) μ + 0) ≤ εmsg := by
  rw [add_zero]
  unfold oodError
  exact discount_le Whir.oodGrindingBits _ (hs.ood_row hadm)

variable (P : Reduction) {Valid : Column μ → Prop} {ε L : ℝ≥0∞}
  (hP : P.Sound μ Valid ε L (eBatchOf maxStackedClaims (listMax μ R)))

include hs hadm hP in
open Classical in
/-- **The reduction after the OOD sample**, on the invalid candidate it leaves: from `OodPost`
to the opening's precondition on the reduction's claims with the OOD claim `ood` last. -/
noncomputable def afterOodSpec (ood : StackClaim) :
    Spec (P.prog.bind fun cs ↦ .ret (cs ++ [ood]))
      (OodPost (firstCands μ R (thr μ R)) (RootDoom μ R) ood) (OpenPre thr μ R Valid) ε L
      (eBatchOf maxStackedClaims (listMax μ R)) :=
  (Spec.exPre (ι := Word × List E × E) (Pre := fun i h ↦ ood = oodClaim i.2.1 i.2.2 ∧
      OodSep (Candidates μ R (thr μ R) i.1) i.2.1 ∧ RootIs μ R i.1 h) fun i ↦
    if hc : ood = oodClaim i.2.1 i.2.2 ∧ OodSep (Candidates μ R (thr μ R) i.1) i.2.1 then
      ((Spec.frame (Classical.choice (hP (invalidLeft thr μ R Valid i.1 i.2.1 i.2.2)
          (invalidLeft_finite hs hadm Valid i.1 i.2.1 i.2.2)
          (invalidLeft_ncard_le hs hadm Valid i.1 i.2.1 i.2.2) (fun _ hq ↦ hq.2) _ le_rfl))
        (RootIs μ R i.1) fun h₀ l hl hJ ↦
          ⟨P.scalarOnly.keep (fun cs ↦ firstWordC cs = some i.1) h₀ l hl hJ.1,
            P.scalarOnly.keep (ShapeOK₀ μ R) h₀ l hl hJ.2⟩).mono
        (Pre' := fun h ↦ ood = oodClaim i.2.1 i.2.2 ∧
          OodSep (Candidates μ R (thr μ R) i.1) i.2.1 ∧ RootIs μ R i.1 h)
        (fun h hp ↦ ⟨fun hn ↦ by
          have hw := hp.2.2.1
          rw [hn] at hw
          simp [firstWordC] at hw, hp.2.2⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind fun cs ↦
      (Spec.ret (Post := OpenPre thr μ R Valid) (εmax := ε)
        (T := eBatchOf maxStackedClaims (listMax μ R)) (cs ++ [ood])).mono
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
              (show q ∈ Candidates μ R (thr μ R) i.1 ∩ {q | ¬ Valid q} from ⟨hq, hbad⟩)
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

include hs hadm hP in
/-- **The compiled run up to the opening**: from no doom, the root creating `RootDoom`, the OOD
sample, then the reduction on the invalid candidate left, to the opening's precondition; lead `0`,
the follower's lead the opening's batching lead. -/
noncomputable def prefixSpec (hL : L ≤ ε) (hε : εmsg ≤ ε) :
    Spec (openingClaims μ R P) (fun _ ↦ False) (OpenPre thr μ R Valid) ε 0
      (eBatchOf maxStackedClaims (listMax μ R)) :=
  Spec.congr (openingClaims_eq μ R P).symm <|
    (commitSpec (fun _ h ↦ RootDoom μ R (commits h)) μ R (zero_le (a := ε))).bind fun _ ↦
      (commitOodSpec (A := thr) (ne_zero_of_admissible hadm)
        (fun W ↦ ⟨hs.candidates_finite W hadm, hs.card_candidates_le W hadm⟩) (RootDoom μ R)
        (oodError_lt_one hs hadm) ((ood_le_εmsg hs hadm).trans hε) hL).bind fun ood ↦
      afterOodSpec hs hadm P hP ood

/-- After the root, `openingClaims` is at the OOD sample: it has not returned. -/
theorem openingClaims_retSplit_root {e : Ev} (hce : (commitStack μ R).after [e] = some (.ret ())) :
    (openingClaims μ R P).retSplit [e] = none := by
  refine retSplit_eq_none_of_after (q := (readOod μ).bind fun ood ↦
    P.prog.bind fun cs ↦ .ret (cs ++ [ood])) ?_ fun a ha ↦ ?_
  · rw [openingClaims_eq, show [e] = [e] ++ [] from rfl, VerifierProgram.after_bind_append _ hce]
    rfl
  · obtain ⟨c, hc, -⟩ := bind_eq_ret_iff ha
    simp [readOod, VerifierProgram.grindProofOfWork, Whir.oodGrindingBits,
      VerifierProgram.bind] at hc

include hs hadm hP in
/-- **The doom right after the root** is the root's: wherever the root's commitment `e` leaves
the commitments of level 0's shape. -/
theorem prefixSpec_D (hL : L ≤ ε) (hε : εmsg ≤ ε) {h₀ : List Ev} {e : Ev}
    (hce : (commitStack μ R).after [e] = some (.ret ()))
    (hpost : RootDoom μ R (commits (h₀ ++ [e]))) :
    (prefixSpec hs hadm P hP hL hε).D h₀ [e] := by
  rw [prefixSpec, Spec.congr_D]
  refine (Spec.bindD_some (VerifierProgram.retSplit_self hce)).2
    ⟨fun _ ↦ ?_, Spec.start_D _ _ hpost⟩
  obtain ⟨level, rest, W, hc, -⟩ := commitStack_after_ret hce
  exact (commitSpec_D _ _ hc h₀ e).2 hpost

end Prefix

/-! ## The compiled IOP -/

open Classical in
/-- **The compiled IOP is knowledge sound**: `Pcs.Piop.CompiledKnowledgeSound`. -/
theorem compiledKnowledgeSound_holds : CompiledKnowledgeSound := by
  intro thr listMax ext hs μ R hadm P Valid ε L hP hL hε
  -- The opening from each start history where `openingClaims` returned its claims.
  let F : ∀ cs, Fit μ cs → Spec (verifyStackedOpening μ R cs)
      (fun h ↦ Pooled μ R (thr μ R) cs (fun q ↦ ¬ Valid q) (commits h) ∧
        (openingClaims μ R P).after h = some (.ret cs))
      (fun _ h ↦ ∃ cs h₀, (openingClaims μ R P).after h₀ = some (.ret cs) ∧
        ExtractsGood ext μ R (thr μ R) cs (fun q ↦ ¬ Valid q) h₀ h)
      εmsg (eBatchOf cs.length (listMax μ R)) 0 := fun cs hf ↦
    (Spec.exPre (ι := List Ev) (Pre := fun h₀ h ↦ h = h₀ ∧
        Pooled μ R (thr μ R) cs (fun q ↦ ¬ Valid q) (commits h) ∧
        (openingClaims μ R P).after h₀ = some (.ret cs)) fun h₀ ↦
      if hh : (openingClaims μ R P).after h₀ = some (.ret cs) then
        (Classical.choice (hs.opening hadm cs hf.1 hf.2 (fun q ↦ ¬ Valid q) h₀)).mono
          (fun h hp ↦ ⟨hp.1, hp.2.1⟩) (fun _ h hg ↦ ⟨cs, h₀, hh, hg⟩) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun h hp ↦ hh hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun h hp ↦ ⟨h, rfl, hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  let S := (appendOpening (X := fun cs h ↦ (openingClaims μ R P).after h = some (.ret cs))
    (verifyStackedOpening μ R) (prefixSpec hs hadm P hP hL hε).anchor F hε).anchor
  refine ⟨S.mono (fun _ h ↦ h) (fun _ h hp ↦ ⟨hp.2, ?_⟩) le_rfl le_rfl le_rfl,
    fun hD ↦ hD.2.2 rfl, fun e hce hw ↦ ⟨?_, rfl, List.cons_ne_nil _ _⟩⟩
  · -- The composed extractor reads the split where the opening started.
    obtain ⟨cs, h₀, hh, l, rfl, W, hW, q, hq, hc, hv⟩ := hp.1
    refine ⟨W, hW, q, ?_, hc, not_not.1 hv⟩
    have hex : ∃ s : List StackClaim × List Ev × List Ev,
        h₀ ++ l = s.2.1 ++ s.2.2 ∧ (openingClaims μ R P).after s.2.1 = some (.ret s.1) :=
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
    have hshape := Whir.Params.shape_commitStack hadm hw hce
    refine (Spec.bindD_none (openingClaims_retSplit_root P hce)).2 ?_
    exact ⟨prefixSpec_D hs hadm P hP hL hε hce ⟨hshape, firstWordC_of_shape hshape⟩, rfl,
      List.cons_ne_nil _ _⟩

end
end LeanVM.Protocol.Pcs.Piop
