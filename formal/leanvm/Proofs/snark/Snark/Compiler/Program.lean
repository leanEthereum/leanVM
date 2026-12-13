/-
  Snark.Compiler.Program

  The compiler's programs as chains of `bind`s, and a specification's start restricted.
-/

module

public import Security.Snark
public import Theory.Snark.Compiler.Snark
public import Snark.Compiler.Sound
public import Snark.Compiler.FailsMore

/-!
# The compiler's programs

* `compile_eq`, `compileChecked_eq`, `SnarkPiop.program_eq_bind`: the compiled IOP is the run up to the opening, then the opening (then the check); the SNARK's program is the announcement, then the compiled IOP with the check after the opening, then acceptance.
* `SnarkPiop.program0`, `SnarkPiop.program_failsMore`: the SNARK's program without the check, the announcement then the compiled IOP of the linear Σ-IOP (`SnarkPiop.lsi`), and the program fails more than it where the check fails or returns.
* `retSplit_bind_none`: a sequence has not returned where its first part has not.
* `Spec.restrictStart`: a specification from no invalid state, its invalid state kept to runs whose start history satisfies a predicate, so that where the program returns in an invalid state the history is such a start followed by a whole run of the program.
-/

@[expose] public section

namespace Snark

open Common.Parameters Iop
open Iop.VerifierProgram (after_bind_ret)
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

/-- The compiled IOP as a `bind`. -/
theorem compile_eq (C : PolyCommitment) (P : LinearSigmaIop Unit) (μ R lanes : ℕ) :
    compile C P μ R lanes = (openingClaims C P μ R lanes).bind fun claims ↦ C.opening μ R claims :=
  rfl

/-- The compiled IOP with a check after the opening as a chain of `bind`s. -/
theorem compileChecked_eq {D : Type} (C : PolyCommitment)
    (P : ClaimReduction Unit (List StackClaim × D)) (check : D → VerifierProgram Unit)
    (μ R lanes : ℕ) :
    compileChecked C P check μ R lanes = (C.commit μ R lanes).bind fun _ ↦
      (oodSample C.oodGrind μ).bind fun ood ↦ (P.prog ()).bind fun r ↦
        (C.opening μ R (r.1 ++ [ood])).bind fun _ ↦ check r.2 :=
  rfl

/-! ## Restricting the start -/

open Classical in
/-- **Restricting the start**: a specification from no invalid state, its invalid state kept to
runs whose start history satisfies `P`, so that where the program returns in an invalid state the
history is such a start followed by a whole run of the program to that value. -/
noncomputable def _root_.Iop.Spec.restrictStart {p : VerifierProgram α}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p (fun _ ↦ False) Post εmax L T)
    (P : List Ev → Prop) :
    Spec p (fun _ ↦ False)
      (fun a h ↦ Post a h ∧ ∃ h₀ l, h = h₀ ++ l ∧ P h₀ ∧ p.after l = some (.ret a)) εmax L T where
  Invalid h₀ l := S.Invalid h₀ l ∧ P h₀
  V h₀ l := if P h₀ then S.V h₀ l else 1
  le_one h₀ l := by split_ifs; exacts [S.le_one _ _, le_rfl]
  start_invalid _ h := h.elim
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
  retInvalid hl ha hD := by
    rw [ite_eq_left hD.2]
    exact S.retInvalid hl ha hD.1
  post {h₀ l a} hl ha hD := ⟨S.post hl ha hD.1, h₀, l, rfl, hD.2, ha⟩
  bound hl hne hm hD := by
    rw [ite_eq_left hD.2]
    exact S.bound hl hne hm hD.1

/-- The restricted invalid state is the invalid state from a start satisfying `P`. -/
theorem _root_.Iop.Spec.restrictStart_invalid {p : VerifierProgram α}
    {Post : α → List Ev → Prop} {εmax L T : ℝ≥0∞} (S : Spec p (fun _ ↦ False) Post εmax L T)
    (P : List Ev → Prop) (h₀ l : List Ev) :
    (S.restrictStart P).Invalid h₀ l ↔ S.Invalid h₀ l ∧ P h₀ := Iff.rfl

/-! ## The SNARK of a polynomial IOP -/

namespace SnarkPiop

variable (S : SnarkPiop)

/-- The program as a chain of `bind`s. -/
theorem program_eq_bind (C : PolyCommitment) (x : S.Statement) :
    S.program C x = (S.announce x).bind fun a ↦
      (compileChecked C (S.reduction x a) (S.check x a) (S.stackLog x a) (S.rate x a)
        (S.lanes x a)).bind fun _ ↦ .ret true := rfl

/-- **The program without the check**: the announcement, then the compiled IOP of the linear
Σ-IOP, then acceptance. -/
def program0 (C : PolyCommitment) (x : S.Statement) : VerifierProgram Bool :=
  (S.announce x).bind fun a ↦
    (compile C (S.lsi x a) (S.stackLog x a) (S.rate x a) (S.lanes x a)).bind fun _ ↦ .ret true

/-- **The program fails more than the program without the check**, where the check fails or
returns. -/
theorem program_failsMore (C : PolyCommitment)
    (hc : ∀ x a d, S.check x a d = .ret () ∨ S.check x a d = .fail) (x : S.Statement) :
    FailsMore (S.program C x) (S.program0 C x) :=
  FailsMore.bind_right (fun a ↦ (compileChecked_failsMore C (S.reduction x a) (hc x a) _ _ _).map
    fun _ ↦ true) _

end SnarkPiop

end Snark

end
