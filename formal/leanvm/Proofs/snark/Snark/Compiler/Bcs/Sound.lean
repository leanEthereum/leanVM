/-
  Snark.Compiler.Bcs.Sound

  The BCS transformation's theorems (`Theory/Snark/Compiler/Bcs.lean`): the transfer of
  knowledge soundness to an extractor that agrees with the paper's on good runs, the paper's
  extractor as its instance, and completeness.
-/

module

public import Snark.Compiler.Bcs.Cert
public import Snark.Compiler.Bcs.Rom
public import Snark.Compiler.Bcs.Rpm
public import Snark.Compiler.Bcs.Complete

/-!
# The BCS transformation's theorems

* `extractorTransfer_holds`: per statement, the state function of the accepting program and the
  agreement's specification give the verifier's invalid-state certificate (`Bcs.cert`), invalid at
  the empty history and within `εmax` per group (`Bcs.cert_bound`, the proofs of work at most
  `64` bits by `Resources`); with the cut, the contract `CutContract`, whose two-oracle bound
  where the cut replays is `fsRomError εmax 0 n Q` (`Argument.romKnowledgeSound`), and the transfer
  to the random-permutation model adds the cut's availability `δ` (`Argument.CutAvailable`) and
  `(Q + V·2^30)²/2^508` (`Argument.knowledgeSound_of_rom`).
* `bcsKnowledgeSound_holds`: the paper's extractor is the transfer's at the recorded cut
  (`traceFrom`, which runs the cut unchanged, `traceFrom_bind`, and returns its run with the
  words left empty, `traceFrom_after_ret`, which `fillWords` restores from the committed words,
  `fillWords_blank`), with the good runs those with a witness at some prefix, which the
  specification `witnessSpec` keeps as its invalid state from the first witness on; `E` reading
  nothing past the cut, the witness is at a prefix of the cut's run.
* `bcsReturnsValidWitnesses_holds`: the paper's extractor returns `firstWitness`'s value, which is
  `E` only at a prefix where it is a witness (`firstWitness_rel`).
* `bcsComplete_holds` is in `Compiler/Bcs/Complete.lean`.
-/

namespace Snark

open Common.Parameters Iop Iop.VerifierProgram Snark.Rom
open scoped ENNReal

@[expose] public section

variable {X : Type} {W : X → Type}

/-! ## The transfer -/

/-- **Knowledge soundness transfers to an extractor that agrees with the paper's on good
runs**: `ExtractorTransfer`. -/
theorem extractorTransfer_holds : ExtractorTransfer := by
  intro X W I σ D cut extract ε εmax δ E Good height n hσ hKS hε hprog havail hAg hext hres
  unfold Iop.KnowledgeSound RbrKnowledgeSound at hKS
  unfold Iop.AgreesAfter at hAg
  choose St hSt using hKS
  choose S hS1 hS2 using hAg
  let K : CutContract (I.argument σ) I.rel εmax :=
    { Data := D
      cut := cut
      extract := extract
      program_eq := hprog
      Good := Good
      cert := fun x ↦ Bcs.cert (St x) (S x) (hS2 x)
      cert_nil := fun x ↦ Bcs.cert_invalid_nil (St x) (S x) (hS2 x)
      cert_bound := fun x h ↦ Bcs.cert_bound (St x) (S x) (hS2 x) (hε x) (hSt x) (hS1 x)
        (fun _ hr ↦ grindBits_le_of_reachable (hres x).grindBits hr) h
      extract_good := hext }
  intro adversary Q hQ
  refine ((I.argument σ).knowledgeSound_of_rom hσ cut extract hres havail (fsRomError εmax 0 n)
    (fun B Q hB ↦ (I.argument σ).romKnowledgeSound hσ K hres B Q hB) adversary Q hQ).trans_eq ?_
  beta_reduce
  rw [fsRomError_zero_add, fsKnowledgeError_eq]

/-! ## The paper's extractor -/

/-- An event with its committed word left empty. -/
def blankEv : Ev → Ev
  | .commit ht w _ => .commit ht w fun _ ↦ []
  | e => e

/-- **The recorded program runs as the program.** -/
theorem traceFrom_bind {α β : Type} (f : α → VerifierProgram β) :
    ∀ (p : VerifierProgram α) (h : List Ev), (traceFrom h p).bind (fun r ↦ f r.2) = p.bind f
  | .ret _, _ => rfl
  | .fail, _ => rfl
  | .read k, h => by
    simp only [traceFrom, VerifierProgram.bind]
    congr 1
    funext c
    exact traceFrom_bind f (k c) _
  | .sample k, h => by
    simp only [traceFrom, VerifierProgram.bind]
    congr 1
    funext c
    exact traceFrom_bind f (k c) _
  | .grind b k, h => by
    simp only [traceFrom, VerifierProgram.bind]
    rw [traceFrom_bind f k]
  | .commit ht w r k, h => by
    simp only [traceFrom, VerifierProgram.bind]
    rw [traceFrom_bind f k]
  | .query i ps k, h => by
    simp only [traceFrom, VerifierProgram.bind]
    congr 1
    funext rows
    exact traceFrom_bind f (k rows) _

/-- **The recorded program returns its run**: where it returns `r` along `l`, the program returns
`r.2` along `l`, and `r.1` is `l` after `h`, its committed words left empty. -/
theorem traceFrom_after_ret {α : Type} :
    ∀ (l h : List Ev) (p : VerifierProgram α) {r : List Ev × α},
      (traceFrom h p).after l = some (.ret r) → p.after l = some (.ret r.2) ∧
        r.1 = h ++ l.map blankEv
  | [], h, p, r, hx => by
    cases p <;> simp only [traceFrom, VerifierProgram.after, Option.some.injEq, reduceCtorEq,
      VerifierProgram.ret.injEq] at hx
    case ret a =>
      subst hx
      simp [VerifierProgram.after]
  | e :: es, h, p, r, hx => by
    cases p <;> cases e <;>
      simp only [traceFrom, VerifierProgram.after, reduceCtorEq] at hx
    case read.read k x =>
      obtain ⟨h1, h2⟩ := traceFrom_after_ret es _ (k x) hx
      exact ⟨by simpa [VerifierProgram.after] using h1, by simp [h2, blankEv]⟩
    case sample.sample k c =>
      obtain ⟨h1, h2⟩ := traceFrom_after_ret es _ (k c) hx
      exact ⟨by simpa [VerifierProgram.after] using h1, by simp [h2, blankEv]⟩
    case query.query i ps k rows =>
      obtain ⟨h1, h2⟩ := traceFrom_after_ret es _ (k rows) hx
      exact ⟨by simpa [VerifierProgram.after] using h1, by simp [h2, blankEv]⟩
    case grind.grind b k b' =>
      split at hx
      · rename_i hb
        subst hb
        obtain ⟨h1, h2⟩ := traceFrom_after_ret es _ k hx
        exact ⟨by simpa [VerifierProgram.after] using h1, by simp [h2, blankEv]⟩
      · simp at hx
    case commit.commit ht w r k ht' w' W' =>
      split at hx
      · rename_i hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨h1, h2⟩ := traceFrom_after_ret es _ k hx
        exact ⟨by simpa [VerifierProgram.after] using h1, by simp [h2, blankEv]⟩
      · simp at hx

/-- **The committed words restore the run.** -/
theorem fillWords_blank : ∀ l : List Ev, fillWords (l.map blankEv) (commits l) = l
  | [] => rfl
  | .commit ht w W :: es => by
    simp only [List.map_cons, blankEv, commits, fillWords, fillWords_blank es]
  | .read x :: es => by simp only [List.map_cons, blankEv, commits, fillWords, fillWords_blank es]
  | .sample c :: es => by simp only [List.map_cons, blankEv, commits, fillWords, fillWords_blank es]
  | .grind b :: es => by simp only [List.map_cons, blankEv, commits, fillWords, fillWords_blank es]
  | .query rows :: es => by
    simp only [List.map_cons, blankEv, commits, fillWords, fillWords_blank es]

variable (I : Iop X W)

open Classical in
/-- **The witness specification**: the invalid state from the first witness on, where the
potential is `0`; every run returning in an invalid state has a witness at a prefix. -/
noncomputable def witnessSpec (x : X) (ext : List Ev → Option (W x)) (εmax : ℝ≥0∞) :
    Spec (I.verifier x) (fun _ ↦ False)
      (fun b h ↦ b = false ∨ ∃ l, l <+: h ∧ ∃ w, ext l = some w ∧ I.rel x w) εmax 0 0 where
  Invalid h₀ l := h₀ = [] ∧ ∃ l', l' <+: l ∧ ∃ w, ext l' = some w ∧ I.rel x w
  V h₀ l := if h₀ = [] ∧ ∃ l', l' <+: l ∧ ∃ w, ext l' = some w ∧ I.rel x w then 0 else 1
  le_one h₀ l := by split_ifs <;> simp
  start_invalid _ h := h.elim
  start_V _ h := h.elim
  read _ _ _ hD := ⟨hD.1, hD.2.imp fun _ h ↦ ⟨h.1.trans (List.prefix_append _ _), h.2⟩⟩
  grind _ _ hD := ⟨hD.1, hD.2.imp fun _ h ↦ ⟨h.1.trans (List.prefix_append _ _), h.2⟩⟩
  commit _ _ _ _ hD := ⟨hD.1, hD.2.imp fun _ h ↦ ⟨h.1.trans (List.prefix_append _ _), h.2⟩⟩
  sample {h₀ l k} _ _ := by
    by_cases hD : h₀ = [] ∧ ∃ l', l' <+: l ∧ ∃ w, ext l' = some w ∧ I.rel x w
    · calc _ = (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ _c : E, (0 : ℝ≥0∞) := by
            congr 1
            refine Finset.sum_congr rfl fun c _ ↦ ite_eq_left ⟨hD.1, hD.2.imp fun _ h ↦
              ⟨h.1.trans (List.prefix_append _ _), h.2⟩⟩
        _ ≤ _ := by simp
    · rw [ite_eq_right hD]
      exact avg_le_one _ fun _ ↦ by split_ifs <;> simp
  query {h₀ l i ps k rows} _ _ _ := by
    by_cases hD : h₀ = [] ∧ ∃ l', l' <+: l ∧ ∃ w, ext l' = some w ∧ I.rel x w
    · rw [ite_eq_left ⟨hD.1, hD.2.imp fun _ h ↦ ⟨h.1.trans (List.prefix_append _ _), h.2⟩⟩]
      exact zero_le
    · rw [ite_eq_right hD]
      split_ifs <;> simp
  moveEnd _ _ _ hD := by rw [ite_eq_right hD]
  retEnd _ _ hD := by rw [ite_eq_right hD]
  retInvalid _ _ _ := by simp
  post {h₀ l a} _ _ hD := by
    obtain ⟨rfl, hw⟩ := hD
    exact .inr (by simpa using hw)
  bound _ _ _ hD := by
    rw [ite_eq_left hD, mul_zero]
    exact zero_le

/-- **The BCS transformation is knowledge sound for the paper's extractor**:
`BcsKnowledgeSound`. -/
theorem bcsKnowledgeSound_holds : BcsKnowledgeSound := by
  intro X W I σ K ε εmax δ E height n hσ hKS hε hK havail hres
  refine extractorTransfer_holds I σ (fun x ↦ traceFrom [] (K.cut x))
    (fun x tr words ↦ firstWitness (I.rel x) (E x) (fillWords tr words)) ε εmax δ E
    (fun x h ↦ ∃ l, l <+: h ∧ ∃ w, E x l = some w ∧ I.rel x w) height n hσ hKS hε
    (fun x ↦ by
      rw [hK.program_eq x]
      exact (traceFrom_bind
        (fun t : VerifierProgram Unit ↦ t.bind fun _ ↦ VerifierProgram.ret true) (K.cut x)
        []).symm) havail (fun x ↦ ?_) ?_ hres
  · refine ⟨witnessSpec I x (E x) εmax, fun hD ↦ le_of_eq_of_le
      (ite_eq_left (show [] = [] ∧ ∃ l', l' <+: ([] : List Ev) ∧ ∃ w, E x l' = some w ∧
        I.rel x w from hD)) zero_le,
      fun h _ _ hw ↦ (show [] = [] ∧ ∃ l', l' <+: h ∧ ∃ w, E x l' = some w ∧ I.rel x w from
        ⟨rfl, h, List.prefix_refl h, hw.1⟩)⟩
  · intro x l₁ l₂ r hc _ hG
    obtain ⟨hc', hr⟩ := traceFrom_after_ret _ _ _ hc
    rw [hr, List.nil_append, fillWords_blank]
    have hex : ∃ l, l <+: l₁ ∧ ∃ w, E x l = some w ∧ I.rel x w := by
      obtain ⟨l, hl, hw⟩ := hG
      rcases List.prefix_or_prefix_of_prefix hl (List.prefix_append l₁ l₂) with h | ⟨m, rfl⟩
      · exact ⟨l, h, hw⟩
      · exact ⟨l₁, List.prefix_refl _, by rwa [hK.extract_cut m hc'] at hw⟩
    unfold firstWitness
    rw [dite_eq_left hex]
    exact hex.choose_spec.2

/-- `firstWitness` returns only witnesses of its relation. -/
theorem firstWitness_rel {Wx : Type} {rel : Wx → Prop} {E : List Ev → Option Wx} {h : List Ev}
    {w : Wx} (hw : firstWitness rel E h = some w) : rel w := by
  unfold firstWitness at hw
  split at hw
  next hex =>
    obtain ⟨-, w', hE, hr⟩ := hex.choose_spec
    rw [hE, Option.some_inj] at hw
    exact hw ▸ hr
  next => cases hw

/-- **The paper's extractor returns only witnesses**: `BcsReturnsValidWitnesses`. -/
theorem bcsReturnsValidWitnesses_holds : BcsReturnsValidWitnesses := by
  intro X W I σ K E x transcript proof w h
  simp only [bcsExtractor, cutExtractor, cutExtractOn, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, h⟩ := h
  exact firstWitness_rel h

end

end Snark
