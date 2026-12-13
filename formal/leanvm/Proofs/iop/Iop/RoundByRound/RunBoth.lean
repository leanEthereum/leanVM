/-
  Iop.RoundByRound.RunBoth

  The interactive run of a verifier program against a prover's script to the end of both, and
  sequencing along it.
-/

module

public import Iop.RoundByRound.Script
public import Iop.RoundByRound.SpecRules.Leaves
public import Theory.Iop.Interface.ClaimReduction

/-!
# Running a program and a script to their ends

`runBoth chal p H h` runs the program `p` against the script `H` from the history `h` as
`VerifierProgram.interact` does, to the end of both, and returns both results and the history
after them. Where it returns, a sequence of `p` and a sequence of `H` run on as their second parts
from that history (`interact_bind_of_runBoth`, `runBoth_bind`).

* `runBoth_readCommitment`: a well-shaped word is read as one commitment;
* `runBoth_sampleN`, `runBoth_grind`: the challenges' draw and the proof of work meet their
  scripts, committing nothing;
* `runBoth_alongside`: a scalar-only program whose interactive run against a script returns runs
  beside it to the same value (`Script.alongside`), and commits nothing.
-/

namespace Iop

open Common.Parameters
open Iop.Prover

@[expose] public section

variable {α β γ δ : Type} (chal : List Ev → E)

open Classical in
/-- **The run of a program against a script, both to their ends**, after the history `h`: the
program's and the script's results and the history then; `none` where the interactive run fails
or one of them returns before the other. -/
noncomputable def runBoth : VerifierProgram α → Script β → List Ev → Option (α × β × List Ev)
  | .ret a, .ret b, h => some (a, b, h)
  | .read k, .send x S, h => runBoth (k x) S (h ++ [Ev.read x])
  | .sample k, .sample S, h => runBoth (k (chal h)) (S (chal h)) (h ++ [Ev.sample (chal h)])
  | .grind b k, .grind _ S, h => runBoth k S (h ++ [Ev.grind b])
  | .commit ht w r k, .commit W S, h =>
    if RowShaped w r W then runBoth k S (h ++ [Ev.commit ht w W]) else none
  | .query i ps k, .query S, h =>
    match answer h i ps with
    | some rows =>
      if PositionsInRange h i ps then runBoth (k rows) (S rows) (h ++ [Ev.query rows]) else none
    | none => none
  | _, _, _ => none

/-- **Sequencing the interactive run**: where `p` and `H` run to their ends, `p.bind f` against
`H.bind g` runs on as `f a` against `g b`. -/
theorem interact_bind_of_runBoth {f : α → VerifierProgram γ} {g : β → Script δ} :
    ∀ (p : VerifierProgram α) (H : Script β) (h : List Ev) (a : α) (b : β) (h' : List Ev),
      runBoth chal p H h = some (a, b, h') →
      (p.bind f).interact chal (H.bind g) h = (f a).interact chal (g b) h' := by
  intro p
  induction p with
  | ret a₀ =>
    intro H h a b h' hr
    cases H with
    | ret b₀ =>
      simp only [runBoth, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      rfl
    | _ => simp [runBoth] at hr
  | fail => intro H h a b h' hr; cases H <;> simp [runBoth] at hr
  | read k ih =>
    intro H h a b h' hr
    cases H with
    | send x S =>
      simp only [runBoth] at hr
      simpa only [VerifierProgram.bind, Script.bind, VerifierProgram.interact] using
        ih x S _ a b h' hr
    | _ => simp [runBoth] at hr
  | sample k ih =>
    intro H h a b h' hr
    cases H with
    | sample S =>
      simp only [runBoth] at hr
      simpa only [VerifierProgram.bind, Script.bind, VerifierProgram.interact] using
        ih (chal h) (S (chal h)) _ a b h' hr
    | _ => simp [runBoth] at hr
  | grind bits k ih =>
    intro H h a b h' hr
    cases H with
    | grind o S =>
      simp only [runBoth] at hr
      simpa only [VerifierProgram.bind, Script.bind, VerifierProgram.interact] using
        ih S _ a b h' hr
    | _ => simp [runBoth] at hr
  | commit ht w r k ih =>
    intro H h a b h' hr
    cases H with
    | commit W S =>
      simp only [runBoth] at hr
      split_ifs at hr with hW
      simpa only [VerifierProgram.bind, Script.bind, VerifierProgram.interact, hW, ↓reduceIte]
        using ih S _ a b h' hr
    | _ => simp [runBoth] at hr
  | query i ps k ih =>
    intro H h a b h' hr
    cases H with
    | query S =>
      simp only [runBoth] at hr
      split at hr
      · rename_i rows hrows
        split_ifs at hr with hp
        simpa only [VerifierProgram.bind, Script.bind, VerifierProgram.interact, hrows, hp,
          ↓reduceIte] using ih rows (S rows) _ a b h' hr
      · cases hr
    | _ => simp [runBoth] at hr

/-- **Sequencing the run to both ends.** -/
theorem runBoth_bind {f : α → VerifierProgram γ} {g : β → Script δ} :
    ∀ (p : VerifierProgram α) (H : Script β) (h : List Ev) (a : α) (b : β) (h' : List Ev),
      runBoth chal p H h = some (a, b, h') →
      runBoth chal (p.bind f) (H.bind g) h = runBoth chal (f a) (g b) h' := by
  intro p
  induction p with
  | ret a₀ =>
    intro H h a b h' hr
    cases H with
    | ret b₀ =>
      simp only [runBoth, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      rfl
    | _ => simp [runBoth] at hr
  | fail => intro H h a b h' hr; cases H <;> simp [runBoth] at hr
  | read k ih =>
    intro H h a b h' hr
    cases H with
    | send x S =>
      simp only [runBoth] at hr
      simpa only [VerifierProgram.bind, Script.bind, runBoth] using ih x S _ a b h' hr
    | _ => simp [runBoth] at hr
  | sample k ih =>
    intro H h a b h' hr
    cases H with
    | sample S =>
      simp only [runBoth] at hr
      simpa only [VerifierProgram.bind, Script.bind, runBoth] using
        ih (chal h) (S (chal h)) _ a b h' hr
    | _ => simp [runBoth] at hr
  | grind bits k ih =>
    intro H h a b h' hr
    cases H with
    | grind o S =>
      simp only [runBoth] at hr
      simpa only [VerifierProgram.bind, Script.bind, runBoth] using ih S _ a b h' hr
    | _ => simp [runBoth] at hr
  | commit ht w r k ih =>
    intro H h a b h' hr
    cases H with
    | commit W S =>
      simp only [runBoth] at hr
      split_ifs at hr with hW
      simpa only [VerifierProgram.bind, Script.bind, runBoth, hW, ↓reduceIte] using
        ih S _ a b h' hr
    | _ => simp [runBoth] at hr
  | query i ps k ih =>
    intro H h a b h' hr
    cases H with
    | query S =>
      simp only [runBoth] at hr
      split at hr
      · rename_i rows hrows
        split_ifs at hr with hp
        simpa only [VerifierProgram.bind, Script.bind, runBoth, hrows, hp, ↓reduceIte] using
          ih rows (S rows) _ a b h' hr
      · cases hr
    | _ => simp [runBoth] at hr

/-- **The honest root**: a word that fits the commitment's row is read as the commitment. -/
theorem runBoth_readCommitment {ht w r : ℕ} {W : Word} (hW : RowShaped w r W) (h : List Ev) :
    runBoth chal (VerifierProgram.readCommitment ht w r) (Script.commitS W) h =
      some ((), (), h ++ [Ev.commit ht w W]) := by
  simp only [VerifierProgram.readCommitment, Script.commitS, runBoth, hW, ↓reduceIte]

/-- **The challenges' draw**: `n` challenges beside `n` received ones, the same, no commitment. -/
theorem runBoth_sampleN : ∀ (n : ℕ) (h : List Ev), ∃ zs h', zs.length = n ∧
    commits h' = commits h ∧
    runBoth chal (VerifierProgram.sampleChallenges n) (Script.sampleN n) h = some (zs, zs, h')
  | 0, h => ⟨[], h, rfl, rfl, rfl⟩
  | n + 1, h => by
    obtain ⟨zs, h', hl, hc, hr⟩ := runBoth_sampleN n (h ++ [Ev.sample (chal h)])
    refine ⟨chal h :: zs, h', by simp [hl], by rw [hc, commits_append]; simp [commits], ?_⟩
    have := runBoth_bind chal (f := fun xs ↦ VerifierProgram.ret (chal h :: xs))
      (g := fun xs ↦ Script.ret (chal h :: xs)) _ _ _ _ _ _ hr
    exact this

/-- **The honest proof of work** meets the verifier's. -/
theorem runBoth_grind (bits : ℕ) (h : List Ev) :
    runBoth chal (VerifierProgram.grindProofOfWork bits) (Script.grindBits bits) h =
      some ((), (), h ++ Spec.grindEvs bits) := by
  by_cases hb : bits = 0
  · simp [VerifierProgram.grindProofOfWork, Script.grindBits, Spec.grindEvs, hb, runBoth]
  · simp [VerifierProgram.grindProofOfWork, Script.grindBits, Spec.grindEvs, hb,
      runBoth]

/-- **A scalar-only program beside its script**: where the interactive run of `p` against `S`
returns `a`, `p` runs beside `S` (`Script.alongside`) to `a` on both sides, and commits nothing. -/
theorem runBoth_alongside [Inhabited α] {p : VerifierProgram α} (hp : ScalarOnly p) :
    ∀ (S : Script β) (h : List Ev) (a : α), p.interact chal S h = some a →
      ∃ h', commits h' = commits h ∧ runBoth chal p (Script.alongside p S) h = some (a, a, h') := by
  induction hp with
  | ret a₀ =>
    intro S h a ha
    simp only [VerifierProgram.interact, Option.some.injEq] at ha
    subst ha
    exact ⟨h, rfl, by simp [Script.alongside, runBoth]⟩
  | fail => intro S h a ha; cases S <;> simp [VerifierProgram.interact] at ha
  | read _ ih =>
    intro S h a ha
    cases S with
    | send x S =>
      simp only [VerifierProgram.interact] at ha
      obtain ⟨h', hc, hr⟩ := ih x S _ a ha
      exact ⟨h', by rw [hc, commits_append]; simp [commits], by
        simpa only [Script.alongside, runBoth] using hr⟩
    | _ => simp [VerifierProgram.interact] at ha
  | sample _ ih =>
    intro S h a ha
    cases S with
    | sample S =>
      simp only [VerifierProgram.interact] at ha
      obtain ⟨h', hc, hr⟩ := ih (chal h) (S (chal h)) _ a ha
      exact ⟨h', by rw [hc, commits_append]; simp [commits], by
        simpa only [Script.alongside, runBoth] using hr⟩
    | _ => simp [VerifierProgram.interact] at ha
  | grind bits _ ih =>
    intro S h a ha
    cases S with
    | grind o S =>
      simp only [VerifierProgram.interact] at ha
      obtain ⟨h', hc, hr⟩ := ih S _ a ha
      exact ⟨h', by rw [hc, commits_append]; simp [commits], by
        simpa only [Script.alongside, runBoth] using hr⟩
    | _ => simp [VerifierProgram.interact] at ha

end
end Iop
