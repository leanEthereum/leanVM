/-
  Guest.Functions.VerifySub.Honest.WhirLen

  `open_stacked` on an honest child: the opening's terminal point has the stack's log of
  coordinates, and the callee is complete within its candidate's bound.
-/

module

import Pcs.Verifier.WhirTarget
public import Guest.Functions.VerifySub.Honest.Kids
public import Zkvm.Verifier.Deferred
import Guest.Functions.VerifySub.RunId

/-!
# The opening

`always_whirOpen`: every end `whirOpen μ r target` returns has a point of `μ` coordinates: each
fold round draws one `α` (`always_foldRounds`), the levels glue without drawing any
(`glueLevel_alphas`), the final sumcheck draws the rest, and the ladder's folds leave the final
level a variable (`ladder_sum_lt`). `ChildSegs.w_point_length`: the honest opening's.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Functions LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.KeccakHash Common.Transcript
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

/-- Every value a run of `p` may return satisfies `P`. -/
def AlwaysR {α : Type} (p : VerifierProgram α) (P : α → Prop) : Prop :=
  ∀ a, VerifierProgram.Returns p a → P a

theorem AlwaysR.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {Q : α → Prop} {P : β → Prop} (hf : ∀ a, Q a → AlwaysR (f a) P) (hp : AlwaysR p Q) :
    AlwaysR (p.bind f) P := fun b h ↦ by
  obtain ⟨a, ha, hb⟩ := VerifierProgram.returns_bind (f := f) h
  exact hf a (hp a ha) b hb

theorem alwaysR_true {α : Type} (p : VerifierProgram α) : AlwaysR p fun _ ↦ True :=
  fun _ _ ↦ trivial

theorem alwaysR_ret {α : Type} {a : α} {P : α → Prop} (h : P a) :
    AlwaysR (VerifierProgram.ret a) P := fun b hb ↦ by
  rw [VerifierProgram.returns_ret hb]; exact h

theorem alwaysR_fail {α : Type} {P : α → Prop} : AlwaysR (VerifierProgram.fail : VerifierProgram α) P :=
  fun _ h ↦ by cases h

theorem always_bind_all {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {P : β → Prop} (h : ∀ a, AlwaysR (f a) P) : AlwaysR (p.bind f) P :=
  AlwaysR.bind (fun a _ ↦ h a) (alwaysR_true p)

theorem alwaysR_sumcheck (count : ℕ) : ∀ (eqs : List (Option E)) (claim : E),
    AlwaysR (sumcheck claim count eqs) fun r ↦ r.1.length = eqs.length
  | [], _ => alwaysR_ret rfl
  | e :: eqs, claim => by
    unfold sumcheck
    simp only [VerifierProgram.bind_eq]
    refine always_bind_all fun msg ↦ always_bind_all fun ch ↦ ?_
    refine AlwaysR.bind (fun r hr ↦ ?_) (alwaysR_sumcheck count eqs _)
    obtain ⟨pt, fin⟩ := r
    exact alwaysR_ret (by simp only [List.length_cons] at hr ⊢; omega)

theorem always_foldRound (s : WhirState) :
    AlwaysR (foldRound s) fun r ↦ r.1.alphas.length = s.alphas.length + 1 := by
  unfold foldRound
  simp only [VerifierProgram.bind_eq]
  repeat refine always_bind_all fun _ ↦ ?_
  exact alwaysR_ret (by simp)

theorem always_foldRounds : ∀ (n : ℕ) (s : WhirState),
    AlwaysR (foldRounds n s) fun r ↦ r.1.alphas.length = s.alphas.length + n
  | 0, s => alwaysR_ret rfl
  | n + 1, s => by
    unfold foldRounds
    simp only [VerifierProgram.bind_eq]
    refine AlwaysR.bind (fun r hr ↦ ?_) (always_foldRound s)
    obtain ⟨s1, round⟩ := r
    refine AlwaysR.bind (fun r' hr' ↦ ?_) (always_foldRounds n s1)
    obtain ⟨s2, rounds⟩ := r'
    exact alwaysR_ret (by simp only at hr hr' ⊢; omega)

theorem glueLevel_alphas (s : WhirState) (lam : E) (mu : ℕ) (p : List E) (v : E)
    (qs : List ℕ) (ws : List E) (b : E) : (glueLevel s lam mu p v qs ws b).alphas = s.alphas := rfl

theorem length_rot (l : List E) (k : ℕ) : (l.drop k ++ l.take k).length = l.length := by
  simp only [List.length_append, List.length_drop, List.length_take]
  omega

/-- **The levels' end has a point of `logN` coordinates**, when the folds leave a variable. -/
theorem alwaysR_whirLevelsOpen (logN lf : ℕ) : ∀ (levels : List Whir.Level) (index : ℕ)
    (s : WhirState), s.alphas.length + (levels.map (·.fold)).sum ≤ logN →
      AlwaysR (Functions.Whir.whirLevelsOpen logN lf index levels s) fun w ↦ w.point.length = logN
  | [], _, _, _ => alwaysR_fail
  | level :: rest, index, s, hle => by
    unfold Functions.Whir.whirLevelsOpen
    simp only [VerifierProgram.bind_eq]
    refine AlwaysR.bind (fun r hr ↦ ?_) (always_foldRounds level.fold s)
    obtain ⟨s1, rounds⟩ := r
    simp only at hr
    simp only [List.map_cons, List.sum_cons] at hle
    cases rest with
    | nil =>
      dsimp only
      refine always_bind_all fun _ ↦ always_bind_all fun _ ↦ always_bind_all fun _ ↦
        always_bind_all fun _ ↦ always_bind_all fun _ ↦ ?_
      refine AlwaysR.bind (fun t ht ↦ ?_) (alwaysR_sumcheck 3 _ s1.claim)
      obtain ⟨tail, claim⟩ := t
      simp only [List.length_replicate] at ht
      refine alwaysR_ret ?_
      show List.length (List.drop _ _ ++ List.take _ _) = logN
      rw [length_rot, List.length_append, ht]
      simp only [List.map_nil, List.sum_nil] at hle
      omega
    | cons next rest' =>
      dsimp only
      refine always_bind_all fun _ ↦ always_bind_all fun _ ↦ always_bind_all fun _ ↦
        always_bind_all fun _ ↦ always_bind_all fun _ ↦ always_bind_all fun _ ↦
        always_bind_all fun _ ↦ always_bind_all fun _ ↦ always_bind_all fun _ ↦ ?_
      refine alwaysR_whirLevelsOpen logN lf (next :: rest') _ _ ?_
      rw [glueLevel_alphas, hr]
      omega

/-- **Every end of `whirOpen μ r target` has a point of `μ` coordinates.** -/
theorem always_whirOpen (μ r : ℕ) (target : E) :
    AlwaysR (Functions.Whir.whirOpen μ r target) fun w ↦ w.point.length = μ := by
  unfold Functions.Whir.whirOpen
  simp only [VerifierProgram.bind_eq]
  cases hl : Whir.ladder μ r with
  | none => exact alwaysR_fail
  | some levels =>
    exact alwaysR_whirLevelsOpen μ _ levels 0 _ (by
      have := ladder_sum_lt hl
      show 0 + _ ≤ μ
      omega)

/-- **A run with openings returns one of the values.** -/
theorem RunsWith.always {α : Type} {p : VerifierProgram α} {s s' : Fs} {xs : List E}
    {os : List (List Opening)} {roots roots' : List (Digest256 × ℕ × ℕ × ℕ)} {a : α} {P : α → Prop}
    (h : Functions.Whir.RunsWith p s xs os roots a s' roots') {sp : Sponge} (hs : s.Carries sp)
    (hp : AlwaysR p P) : P a := by
  obtain ⟨_, -, e⟩ := h sp hs [] []
  exact hp a (returns_of_runId e)

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **The honest opening's terminal point has the stack's log of coordinates.** -/
theorem w_point_length : S.w.point.length = S.μs :=
  RunsWith.always (P := fun w ↦ w.point.length = S.μs) S.runW (sp := ⟨S.s7.perm, [], none⟩) ⟨rfl, rfl, rfl⟩
    (always_whirOpen _ _ _)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

end ChildSegs

end
end LeanVM.Guest.Functions.VerifySub
