/-
  Snark.Compiler.FailsMore

  A program that fails where another returns, and is that program elsewhere: its runs are the
  other's, so round-by-round knowledge soundness and specifications carry over to it. The check
  after the opening (`compileChecked`) is such a program beside the compiled IOP (`compile`).
-/

module

public import Theory.Iop.Verifier.Knowledge
public import Theory.Snark.Compiler.Iop
public import Iop.RoundByRound.Prog

/-!
# Failing more

`FailsMore p' p`: `p'` is `p` with some of its returns replaced by failures, the same tree of reads, challenges, proofs of work, commitments and openings otherwise. Along a history `p'` is where `p` is, of the same kind but at a return (`FailsMore.after`, `FailsMore.after_rev`), so the runs of `p'` are runs of `p` (`FailsMore.reach`), a round's flip probability is the same (`FailsMore.flipProb_eq`: a failure and a return both end the round), and:

* `RbrKnowledgeSound.of_failsMore`: round-by-round knowledge soundness of `p` carries over to `p'`, with the same state function, errors and extractor;
* `Spec.ofFailsMore`: a specification of `p` is one of `p'`, with the same invalid state and potential.

`compileChecked_failsMore`: the compiled IOP with a check after the opening that fails or returns fails more than the compiled IOP of the reduction's claims.
-/

namespace Snark

open Common.Parameters Iop

@[expose] public section

variable {α β : Type}

/-- **`p'` fails more than `p`**: the same tree, some returns of `p` failures in `p'`. -/
inductive FailsMore : VerifierProgram α → VerifierProgram α → Prop where
  | ret (a : α) : FailsMore (.ret a) (.ret a)
  | failRet (a : α) : FailsMore .fail (.ret a)
  | fail : FailsMore .fail .fail
  | read {k' k : E → VerifierProgram α} : (∀ x, FailsMore (k' x) (k x)) →
      FailsMore (.read k') (.read k)
  | sample {k' k : E → VerifierProgram α} : (∀ c, FailsMore (k' c) (k c)) →
      FailsMore (.sample k') (.sample k)
  | grind (b : ℕ) {k' k : VerifierProgram α} : FailsMore k' k → FailsMore (.grind b k') (.grind b k)
  | commit (ht w r : ℕ) {k' k : VerifierProgram α} : FailsMore k' k →
      FailsMore (.commit ht w r k') (.commit ht w r k)
  | query (i : ℕ) (ps : List ℕ) {k' k : List (List K) → VerifierProgram α} :
      (∀ rows, FailsMore (k' rows) (k rows)) → FailsMore (.query i ps k') (.query i ps k)

namespace FailsMore

/-- A program fails more than itself. -/
theorem refl : ∀ p : VerifierProgram α, FailsMore p p
  | .ret a => .ret a
  | .fail => .fail
  | .read k => .read fun x ↦ refl (k x)
  | .sample k => .sample fun c ↦ refl (k c)
  | .grind b k => .grind b (refl k)
  | .commit ht w r k => .commit ht w r (refl k)
  | .query i ps k => .query i ps fun rows ↦ refl (k rows)

/-- A program followed by continuations that fail more fails more. -/
theorem bind_right {f' f : α → VerifierProgram β} (hf : ∀ a, FailsMore (f' a) (f a)) :
    ∀ p : VerifierProgram α, FailsMore (p.bind f') (p.bind f)
  | .ret a => hf a
  | .fail => .fail
  | .read k => .read fun x ↦ bind_right hf (k x)
  | .sample k => .sample fun c ↦ bind_right hf (k c)
  | .grind b k => .grind b (bind_right hf k)
  | .commit ht w r k => .commit ht w r (bind_right hf k)
  | .query i ps k => .query i ps fun rows ↦ bind_right hf (k rows)

/-- Mapping the returned values keeps failing more. -/
theorem map {p' p : VerifierProgram α} (h : FailsMore p' p) (g : α → β) :
    FailsMore (p'.bind fun a ↦ .ret (g a)) (p.bind fun a ↦ .ret (g a)) := by
  induction h with
  | ret a => exact .ret _
  | failRet a => exact .failRet _
  | fail => exact .fail
  | read _ ih => exact .read ih
  | sample _ ih => exact .sample ih
  | grind b _ ih => exact .grind b ih
  | commit ht w r _ ih => exact .commit ht w r ih
  | query i ps _ ih => exact .query i ps ih

/-- A program that fails or returns `()` fails more than the return. -/
theorem of_decides {c : VerifierProgram Unit} (h : c = .ret () ∨ c = .fail) :
    FailsMore c (.ret ()) := by
  rcases h with rfl | rfl
  exacts [.ret (), .failRet ()]

/-- **Along a history**, where `p'` is, `p` is, and the one fails more than the other. -/
theorem after {p' p : VerifierProgram α} (h : FailsMore p' p) :
    ∀ {l : List Ev} {q' : VerifierProgram α}, p'.after l = some q' →
      ∃ q, p.after l = some q ∧ FailsMore q' q := by
  intro l
  induction l generalizing p' p with
  | nil =>
    intro q' hq
    simp only [VerifierProgram.after, Option.some.injEq] at hq
    subst hq
    exact ⟨p, by simp only [VerifierProgram.after], h⟩
  | cons e l ih =>
    intro q' hq
    cases h with
    | ret a => simp [VerifierProgram.after] at hq
    | failRet a => simp [VerifierProgram.after] at hq
    | fail => simp [VerifierProgram.after] at hq
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      exact ih (hk _) hq
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      exact ih (hk _) hq
    | grind b hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      split at hq
      · rename_i hb
        subst hb
        simpa using ih hk hq
      · cases hq
    | commit ht w r hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      split at hq
      · rename_i hb
        obtain ⟨rfl, rfl⟩ := hb
        simpa using ih hk hq
      · cases hq
    | query i ps hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      exact ih (hk _) hq

/-- **Along a history**, where `p` is, `p'` is, and the one fails more than the other. -/
theorem after_rev {p' p : VerifierProgram α} (h : FailsMore p' p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q →
      ∃ q', p'.after l = some q' ∧ FailsMore q' q := by
  intro l
  induction l generalizing p' p with
  | nil =>
    intro q hq
    simp only [VerifierProgram.after, Option.some.injEq] at hq
    subst hq
    exact ⟨p', by simp only [VerifierProgram.after], h⟩
  | cons e l ih =>
    intro q hq
    cases h with
    | ret a => simp [VerifierProgram.after] at hq
    | failRet a => simp [VerifierProgram.after] at hq
    | fail => simp [VerifierProgram.after] at hq
    | read hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      exact ih (hk _) hq
    | sample hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      exact ih (hk _) hq
    | grind b hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      split at hq
      · rename_i hb
        subst hb
        simpa using ih hk hq
      · cases hq
    | commit ht w r hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      split at hq
      · rename_i hb
        obtain ⟨rfl, rfl⟩ := hb
        simpa using ih hk hq
      · cases hq
    | query i ps hk =>
      cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hq ⊢
      exact ih (hk _) hq

/-- **The runs of `p'` are runs of `p`.** -/
theorem reach {p' p : VerifierProgram α} (h : FailsMore p' p) {h₀ : List Ev} :
    ∀ {l : List Ev}, p'.Reach h₀ l → p.Reach h₀ l := by
  intro l hr
  induction hr with
  | nil => exact .nil
  | read x _ ha ih =>
    obtain ⟨q, hq, hf⟩ := h.after ha
    cases hf
    exact .read x ih hq
  | sample c _ ha ih =>
    obtain ⟨q, hq, hf⟩ := h.after ha
    cases hf
    exact .sample c ih hq
  | grind _ ha ih =>
    obtain ⟨q, hq, hf⟩ := h.after ha
    cases hf
    exact .grind ih hq
  | commit word _ ha hw ih =>
    obtain ⟨q, hq, hf⟩ := h.after ha
    cases hf
    exact .commit word ih hq hw
  | query _ ha hans ih =>
    obtain ⟨q, hq, hf⟩ := h.after ha
    cases hf
    exact .query ih hq hans

/-- **A round's flip probability is the same**: a failure and a return both end the round. -/
theorem flipProb_eq {q' q : VerifierProgram α} (h : FailsMore q' q) (St : List Ev → Prop)
    (h₀ : List Ev) : ∀ l, VerifierProgram.flipProb St h₀ q' l = VerifierProgram.flipProb St h₀ q l := by
  induction h with
  | ret a => intro l; rfl
  | failRet a => intro l; simp only [VerifierProgram.flipProb]
  | fail => intro l; rfl
  | read _ _ => intro l; simp only [VerifierProgram.flipProb]
  | sample _ ih =>
    intro l
    simp only [VerifierProgram.flipProb, ih]
  | grind b _ _ => intro l; simp only [VerifierProgram.flipProb]
  | commit ht w r _ _ => intro l; simp only [VerifierProgram.flipProb]
  | query i ps _ ih =>
    intro l
    simp only [VerifierProgram.flipProb]
    split
    · exact ih _ _
    · rfl

/-- A move fails more only than a move. -/
theorem isMove {q' q : VerifierProgram α} (h : FailsMore q' q) (hm : q'.IsMove) : q.IsMove := by
  cases h <;> simp only [VerifierProgram.IsMove] at hm ⊢

end FailsMore

/-- **Round-by-round knowledge soundness carries over to a program that fails more**, with the
same state function, errors and extractor. -/
theorem _root_.Iop.RbrKnowledgeSound.of_failsMore {Wit : Type} {p' p : VerifierProgram α}
    (hf : FailsMore p' p) {h₀ : List Ev} {Rel : Wit → Prop} {ε : List Ev → ENNReal}
    {E : List Ev → Option Wit} (h : RbrKnowledgeSound p h₀ Rel ε E) :
    RbrKnowledgeSound p' h₀ Rel ε E := by
  obtain ⟨S, hS⟩ := h
  refine ⟨⟨S.St, S.empty, fun hr he hn ↦ S.move (hf.reach hr) he hn, fun hr ha ↦ ?_⟩,
    fun hr hl ha hn hlt ↦ ?_⟩
  · obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.full (hf.reach hr) hq
  · obtain ⟨q, hq, hfq⟩ := hf.after ha
    exact hS (hf.reach hr) hl hq hn (by rwa [← hfq.flipProb_eq])

/-- **A specification carries over to a program that fails more**, with the same invalid state
and potential. -/
def _root_.Iop.Spec.ofFailsMore {p' p : VerifierProgram α} (hf : FailsMore p' p)
    {Pre : List Ev → Prop} {Post : α → List Ev → Prop} {εmax L T : ENNReal}
    (S : Spec p Pre Post εmax L T) : Spec p' Pre Post εmax L T where
  Invalid := S.Invalid
  V := S.V
  le_one := S.le_one
  start_invalid := S.start_invalid
  start_V := S.start_V
  read x hl ha hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.read x (hf.reach hl) hq hD
  grind hl ha hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.grind (hf.reach hl) hq hD
  commit word hl ha hw hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.commit word (hf.reach hl) hq hw hD
  sample hl ha := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.sample (hf.reach hl) hq
  query hl ha hans := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.query (hf.reach hl) hq hans
  moveEnd hl ha hm hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    exact S.moveEnd (hf.reach hl) hq (hfq.isMove hm) hD
  retEnd hl ha hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.retEnd (hf.reach hl) hq hD
  retInvalid hl ha hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.retInvalid (hf.reach hl) hq hD
  post hl ha hD := by
    obtain ⟨q, hq, hfq⟩ := hf.after ha
    cases hfq
    exact S.post (hf.reach hl) hq hD
  bound hl hne hm hD := S.bound (hf.reach hl) hne hm hD

/-- **The compiled IOP with a check after the opening fails more** than the compiled IOP of the
reduction's claims, where the check fails or returns. -/
theorem compileChecked_failsMore {D : Type} (C : PolyCommitment)
    (P : ClaimReduction Unit (List StackClaim × D)) {check : D → VerifierProgram Unit}
    (hc : ∀ d, check d = .ret () ∨ check d = .fail) (μ R lanes : ℕ) :
    FailsMore (compileChecked C P check μ R lanes)
      (compile C (P.comp (ClaimReduction.pure Prod.fst)) μ R lanes) := by
  have hcomp : compile C (P.comp (ClaimReduction.pure Prod.fst)) μ R lanes =
      (C.commit μ R lanes).bind fun _ ↦ (oodSample C.oodGrind μ).bind fun ood ↦
        (P.prog ()).bind fun r ↦ (C.opening μ R (r.1 ++ [ood])).bind VerifierProgram.ret := by
    simp only [compile, openingClaims, ClaimReduction.comp, ClaimReduction.pure,
      VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind, VerifierProgram.bind_ret]
  have hchk : compileChecked C P check μ R lanes =
      (C.commit μ R lanes).bind fun _ ↦ (oodSample C.oodGrind μ).bind fun ood ↦
        (P.prog ()).bind fun r ↦ (C.opening μ R (r.1 ++ [ood])).bind fun _ ↦ check r.2 := by
    simp only [compileChecked, VerifierProgram.bind_eq]
  rw [hcomp, hchk]
  exact FailsMore.bind_right (fun _ ↦ FailsMore.bind_right (fun _ ↦ FailsMore.bind_right
    (fun r ↦ FailsMore.bind_right (fun _ ↦ FailsMore.of_decides (hc r.2)) _) _) _) _

end

end Snark
