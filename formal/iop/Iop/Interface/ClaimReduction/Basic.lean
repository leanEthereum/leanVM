/-
  Iop.Interface.ClaimReduction.Basic

  Soundness of claim reductions against specifications, and its first rules: weakening, pulling
  back along an oracle map, reductions by a function, framing.
-/

module

public import Iop.RoundByRound.Flip
public import Iop.Statement.Interface.ClaimReduction

/-!
# Claim reductions: specifications and the first rules

* `Sound.toSpec`, `sound_of_spec`: soundness of a claim reduction is, for every statement and oracle, a specification (`Spec`) from the context outside the input relation, returning in an invalid state only statements outside the output relation, with entry error `L`, every group within `ε` and the continuation error `τ` (`Spec.ofRbrSoundRel`, `rbrSoundRel_of_spec`).
* `Sound.mono`: a stronger context, a larger input relation, a smaller output relation, larger errors and a smaller continuation error; `Sound.ctx` the context alone.
* `Sound.comap`: the relations pulled back along a map of oracles.
* `sound_pure`: a reduction by a function `f` is sound from `Out ∘ f` to `Out`, with no error but the continuation error on its one round.
* `Sound.frame`: a second statement carried through, with a relation of its own on the oracle. Where that relation fails, the reduction is in an invalid state throughout and only its returns flip, each covered by `ContinuationCovers` (`specOfContinuation`).
-/

namespace Iop.ClaimReduction

open Common.Parameters Iop.VerifierProgram
open Iop.VerifierProgram (after_ret_eq after_bind_ret)
open scoped ENNReal

@[expose] public section

variable {X Y W O O' : Type} {R : ClaimReduction X Y} {Ctx : List Ev → Prop}
  {In : ClaimRel O X} {Out : ClaimRel O Y} {L ε τ : ℝ≥0∞}

/-! ## Programs -/

/-- A proof of work of a sequence is one of its parts'. -/
theorem _root_.Iop.VerifierProgram.grind_le_bind {α β : Type} {p : VerifierProgram α}
    {f : α → VerifierProgram β} {B : ℕ} (hp : ∀ l b k, p.after l = some (.grind b k) → b ≤ B)
    (hf : ∀ a l b k, (f a).after l = some (.grind b k) → b ≤ B) :
    ∀ l b k, (p.bind f).after l = some (.grind b k) → b ≤ B := by
  intro l b k h
  rcases after_bind_cases f h with ⟨q, hq, he⟩ | ⟨a, _, l₂, -, -, -, h2⟩
  · cases q with
    | ret a => exact hf a [] b k (by simp [after, he])
    | grind b' k' =>
      simp only [VerifierProgram.bind, VerifierProgram.grind.injEq] at he
      rw [he.1]
      exact hp l b' k' hq
    | _ => simp [VerifierProgram.bind] at he
  · exact hf a l₂ b k h2

/-- **A round of a sequence that may return** may return within the first part and then at the
start of the second, or is a round of the second part after a return of the first. -/
theorem _root_.Iop.VerifierProgram.MayReturnFrom.bind {α β : Type} {p : VerifierProgram α}
    {f : α → VerifierProgram β} {l : List Ev} (h : (p.bind f).MayReturnFrom l) :
    (∃ m a, NoMoves m ∧ p.after (l ++ m) = some (.ret a) ∧ (f a).MayReturnFrom []) ∨
      ∃ l₁ l₂ a, l = l₁ ++ l₂ ∧ l₂ ≠ [] ∧ p.after l₁ = some (.ret a) ∧ (f a).MayReturnFrom l₂ := by
  obtain ⟨m, b, hm, hb⟩ := h
  obtain ⟨a, l₁, l₂, he, ha, hf⟩ := after_bind_ret hb
  rcases List.append_eq_append_iff.1 he with ⟨a', rfl, rfl⟩ | ⟨c', rfl, rfl⟩
  · refine .inl ⟨a', a, fun e he ↦ hm e (List.mem_append_left _ he), ha,
      l₂, b, fun e he ↦ hm e (List.mem_append_right _ he), by simpa using hf⟩
  · by_cases hc : c' = []
    · subst hc
      refine .inl ⟨[], a, noMoves_nil, by simpa using ha, m, b, hm, by simpa using hf⟩
    · exact .inr ⟨l₁, c', a, rfl, hc, ha, m, b, hm, hf⟩

/-! ## Soundness as specifications -/

/-- **A sound reduction as specifications**: for every statement and oracle, from the context
outside the input relation, returning in an invalid state only statements outside the output
relation. -/
noncomputable def Sound.toSpec (hR : R.Sound Ctx In Out L ε τ) (x : X) (o : O) :
    Spec (R.prog x) (fun h ↦ Ctx h ∧ ¬ In x o)
      (fun y h ↦ ∃ h₀ l, h = h₀ ++ l ∧ Ctx h₀ ∧ ¬ Out y o) ε L τ :=
  Spec.ofRbrSoundRel (Good := Ctx) (Lang := fun _ ↦ In x o) (Out := fun _ y ↦ Out y o)
    (fun h₀ hc ↦ hR.rbr x o h₀ hc) (by simp) fun l hl ↦ by simp [hl]

/-- **Soundness from specifications**: for every statement and oracle, a specification from the
context outside the input relation returning in an invalid state only statements outside the
output relation, with every proof of work at most `64` bits and the returns covered. -/
theorem sound_of_spec
    (S : ∀ x o, Spec (R.prog x) (fun h ↦ Ctx h ∧ ¬ In x o) (fun y _ ↦ ¬ Out y o) ε L τ)
    (hg : ∀ x l b k, (R.prog x).after l = some (.grind b k) → b ≤ 64)
    (ht : R.ContinuationCovers L ε τ) : R.Sound Ctx In Out L ε τ where
  grind64 := hg
  continuation := ht
  rbr x o _ hc := rbrSoundRel_of_spec (Pre := fun h ↦ Ctx h ∧ ¬ In x o)
    ((S x o).mono (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl) (fun hn ↦ ⟨hc, hn⟩)
    (fun _ _ h ↦ h) (hg x)

/-- **Where the input relation fails, the reduction is in an invalid state throughout**: a
specification with every return in an invalid state, the rounds that may return covered by
`ContinuationCovers`. -/
noncomputable def specOfContinuation (ht : R.ContinuationCovers L ε τ) (x : X) :
    Spec (R.prog x) (fun _ ↦ True) (fun _ _ ↦ True) ε L τ :=
  (Spec.ofRbrSoundRel (Good := fun _ ↦ True) (Lang := fun _ ↦ False) (Out := fun _ _ ↦ False)
    (fun _ _ ↦ rbrSoundRel_false (ht x)) (by simp) fun l hl ↦ by simp [hl]).mono
    (fun _ _ ↦ ⟨trivial, id⟩) (fun _ _ _ ↦ trivial) le_rfl le_rfl le_rfl

/-! ## Weakening and pulling back -/

theorem ContinuationCovers.mono {L' ε' τ' : ℝ≥0∞} (ht : R.ContinuationCovers L ε τ) (hL : L ≤ L') (hε : ε ≤ ε')
    (hτ : τ' ≤ τ) : R.ContinuationCovers L' ε' τ' := fun x l hb hr ↦ by
  refine le_trans (by gcongr) ((ht x l hb hr).trans ?_)
  split_ifs
  exacts [hL, hε]

/-- **Weakening**: a stronger context, a larger input relation, a smaller output relation, larger
errors and a smaller continuation error. -/
theorem Sound.mono {Ctx' : List Ev → Prop} {In' : ClaimRel O X} {Out' : ClaimRel O Y}
    {L' ε' τ' : ℝ≥0∞} (hR : R.Sound Ctx In Out L ε τ) (hC : ∀ h, Ctx' h → Ctx h)
    (hIn : ∀ x o, In x o → In' x o) (hOut : ∀ y o, Out' y o → Out y o) (hL : L ≤ L')
    (hε : ε ≤ ε') (hτ : τ' ≤ τ) : R.Sound Ctx' In' Out' L' ε' τ' :=
  sound_of_spec (fun x o ↦ (hR.toSpec x o).mono
      (fun h hp ↦ ⟨hC h hp.1, fun hi ↦ hp.2 (hIn x o hi)⟩)
      (fun y _ ⟨_, _, _, _, hn⟩ ho ↦ hn (hOut y o ho)) hε hL hτ)
    hR.grind64 (hR.continuation.mono hL hε hτ)

/-- **A stronger context**: in particular, a reduction sound in the context `True` is sound in
every context. -/
theorem Sound.ctx {Ctx' : List Ev → Prop} (hR : R.Sound Ctx In Out L ε τ)
    (hC : ∀ h, Ctx' h → Ctx h) : R.Sound Ctx' In Out L ε τ :=
  hR.mono hC (fun _ _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- **Pulling back along a map of oracles**: the relations read at `π o'`. -/
theorem Sound.comap (hR : R.Sound Ctx In Out L ε τ) (π : O' → O) :
    R.Sound Ctx (fun x o' ↦ In x (π o')) (fun y o' ↦ Out y (π o')) L ε τ :=
  ⟨hR.grind64, hR.continuation, fun x o' h₀ hc ↦ hR.rbr x (π o') h₀ hc⟩

/-! ## Reductions by a function -/

/-- **A reduction by a function** `f` is sound from `Out ∘ f` to `Out`: its one round returns at
once, charged the continuation error. -/
theorem sound_pure (f : X → Y) (Ctx : List Ev → Prop) (Out : ClaimRel O Y) (τ : ℝ≥0∞) :
    (ClaimReduction.pure f).Sound Ctx (fun x o ↦ Out (f x) o) Out τ 0 τ :=
  sound_of_spec (fun x o ↦ (Spec.ret (Post := fun y _ ↦ ¬ Out y o) (f x)).mono
      (fun _ hp ↦ hp.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
    (fun x l b k h ↦ by cases l <;> simp [ClaimReduction.pure, after] at h)
    fun x l _ ⟨m, a, _, ha⟩ ↦ by
      obtain ⟨hl, -⟩ := after_ret_eq ha
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hl
      simp [grindDiscount_nil]

/-! ## Framing -/

/-- **Framing**: a second statement carried through, with the relation `Z` on the oracle. -/
theorem Sound.frame (hR : R.Sound Ctx In Out L ε τ) (Z : ClaimRel O W) :
    (R.frame W).Sound Ctx (fun xw o ↦ In xw.1 o ∧ Z xw.2 o) (fun yw o ↦ Out yw.1 o ∧ Z yw.2 o)
      L ε τ := by
  have hg : ∀ xw l b k, ((R.frame W).prog xw).after l = some (.grind b k) → b ≤ 64 :=
    fun xw ↦ grind_le_bind (hR.grind64 xw.1) fun _ l b k h ↦ by
      cases l <;> simp [after] at h
  have ht : (R.frame W).ContinuationCovers L ε τ := fun xw l hb hr ↦ by
    refine hR.continuation xw.1 l hb ?_
    rcases MayReturnFrom.bind hr with ⟨m, a, hm, ha, -⟩ | ⟨l₁, l₂, a, -, hne, -, m, b, -, hb'⟩
    · exact ⟨m, a, hm, ha⟩
    · obtain ⟨hl, -⟩ := after_ret_eq hb'
      exact absurd (List.append_eq_nil_iff.1 hl).1 hne
  classical
  refine sound_of_spec (fun xw o ↦ if hZ : Z xw.2 o then ?_ else ?_) hg ht
  · exact ((hR.toSpec xw.1 o).bind (f := fun y ↦ VerifierProgram.ret (y, xw.2))
      fun y ↦ Spec.ret (Post := fun yw h ↦ ∃ h₀ l, h = h₀ ++ l ∧ Ctx h₀ ∧ ¬ Out yw.1 o)
        (y, xw.2)).mono (fun _ hp ↦ ⟨hp.1, fun hi ↦ hp.2 ⟨hi, hZ⟩⟩)
      (fun _ _ ⟨_, _, _, _, hn⟩ ho ↦ hn ho.1) le_rfl le_rfl le_rfl
  · -- The returned second statement is the input's.
    refine (Iop.Spec.retInv (specOfContinuation ht xw) (fun yw ↦ yw.2 = xw.2)
      fun _ b h ↦ ?_).mono (fun _ _ ↦ trivial) (fun _ _ ⟨_, he⟩ ho ↦ hZ (he ▸ ho.2)) le_rfl
      le_rfl le_rfl
    obtain ⟨_, _, _, -, -, hb⟩ := after_bind_ret h
    obtain ⟨-, rfl⟩ := after_ret_eq hb
    rfl

end

end Iop.ClaimReduction
