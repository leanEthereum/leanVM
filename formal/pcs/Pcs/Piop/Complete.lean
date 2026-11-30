/-
  Pcs.Piop.Complete

  Completeness of the compiled polynomial IOP (`Pcs.Piop.CompiledComplete`): the honest root, the
  OOD answer, the reduction's script beside the reduction, then the scheme's completeness after a
  history whose only commitment is the honest root.
-/

module

public import Pcs.Statement.Piop
public import Pcs.FiatShamir.Compile.Prog
import Pcs.Whir.Complete.Opening
import Pcs.Prover.Ntt

/-!
# Completeness of the compiled IOP

`runBoth chal p H h` runs the program `p` against the script `H` from the history `h` as
`VerifierProgram.interact` does, to the end of both, and returns both results and the history
after them. Where it returns, a sequence of `p` and a sequence of `H` run on as their second parts
from that history (`interact_bind_of_runBoth`, `runBoth_bind`).

* `runBoth_commitStack`: the honest root, a well-shaped word of level 0's shape, is read as one
  commitment;
* `runBoth_readOod`: the honest OOD answer (`honestOod`) meets `readOod`, both returning the OOD
  claim at the point drawn, the stack's extension there, and commits nothing;
* `runBoth_alongside`: a scalar-only program whose interactive run against a script returns runs
  beside it to the same value (`Script.alongside`), and commits nothing.

`compiledComplete_holds`: after the three, the only commitment is the honest root, and the
scheme's completeness (`StackedOpeningComplete`) runs the opening of the reduction's claims, which
hold of the stack, with the OOD claim, which holds of it by definition.
-/

namespace LeanVM.Protocol.Pcs.Piop

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (stackAt oodClaim)
open LeanVM.Prover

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
  | .commit ht w k, .commit W S, h =>
    if WellShaped w W then runBoth k S (h ++ [Ev.commit ht w W]) else none
  | .query i ps k, .query S, h =>
    match answer h i ps with
    | some rows => runBoth (k rows) (S rows) (h ++ [Ev.query rows])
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
  | commit ht w k ih =>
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
        simpa only [VerifierProgram.bind, Script.bind, VerifierProgram.interact, hrows] using
          ih rows (S rows) _ a b h' hr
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
  | commit ht w k ih =>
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
        simpa only [VerifierProgram.bind, Script.bind, runBoth, hrows] using
          ih rows (S rows) _ a b h' hr
      · cases hr
    | _ => simp [runBoth] at hr

/-- **The honest root**: a well-shaped word of level 0's shape is read as the stack's root. -/
theorem runBoth_commitStack {μ R : ℕ} (hadm : Whir.Admissible μ R) {W : Word}
    (hW : WellShaped (2 ^ laneBits) W) (h : List Ev) :
    runBoth chal (commitStack μ R) (Script.commitS W) h =
      some ((), (), h ++ [Ev.commit (μ - laneBits + R) (2 ^ laneBits) W]) := by
  obtain ⟨q₀, rest, hc, -⟩ := Whir.Complete.exists_ladder hadm
  simp only [commitStack, hc, Verifier.liftOption, VerifierProgram.bind_eq,
    VerifierProgram.ret_bind, levelShape, VerifierProgram.readCommitment, Script.commitS, runBoth,
    hW, ↓reduceIte]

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

/-- **The honest OOD answer** meets `readOod`: both return the OOD claim at the point drawn, the
stack's extension there; no commitment. -/
theorem runBoth_readOod {μ : ℕ} (q : Column μ) (h : List Ev) : ∃ z h', z.length = μ ∧
    commits h' = commits h ∧
    runBoth chal (readOod μ) (honestOod μ q) h =
      some (oodClaim z (stackAt q z), oodClaim z (stackAt q z), h') := by
  obtain ⟨z, h', hl, hc, hr⟩ := runBoth_sampleN chal μ (h ++ [Ev.grind Whir.oodGrindingBits])
  refine ⟨z, h' ++ [Ev.read (stackAt q z)], hl, by
    rw [commits_append, hc, commits_append]; simp [commits], ?_⟩
  have h1 : runBoth chal (VerifierProgram.grindProofOfWork Whir.oodGrindingBits)
      (Script.grindBits Whir.oodGrindingBits) h =
      some ((), (), h ++ [Ev.grind Whir.oodGrindingBits]) := by
    simp [VerifierProgram.grindProofOfWork, Script.grindBits, Script.grindS, Whir.oodGrindingBits,
      runBoth]
  simp only [readOod, honestOod, VerifierProgram.bind_eq, Script.bind_eq]
  rw [runBoth_bind chal _ _ _ _ _ _ h1, runBoth_bind chal _ _ _ _ _ _ hr]
  rfl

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

/-- **The compiled IOP is complete**: `Pcs.Piop.CompiledComplete`. -/
theorem compiledComplete_holds : CompiledComplete := by
  intro hc μ R hadm P q S hP chal
  have hW : WellShaped (2 ^ laneBits) (stackWordFast μ R q.values.toArray) := by
    rw [Enc.stackWordFast_eq (hadm.2.1.trans (by decide)) R q]
    exact Whir.Complete.wellShaped_stackWord μ R q
  have hcomp : compile μ R P = (commitStack μ R).bind fun _ ↦ (readOod μ).bind fun ood ↦
      P.prog.bind fun cs ↦ verifyStackedOpening μ R (cs ++ [ood]) := by
    simp only [compile, openingClaims, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  have hprov : compiledProver μ R P q S =
      (Script.commitS (stackWordFast μ R q.values.toArray)).bind fun _ ↦
        (honestOod μ q).bind fun ood ↦ (Script.alongside P.prog S).bind fun cs ↦
          openingByWeights μ R q.values.toArray (cs ++ [ood]) := rfl
  rw [hcomp, hprov,
    interact_bind_of_runBoth chal _ _ _ _ _ _ (runBoth_commitStack chal hadm hW [])]
  obtain ⟨z, h₂, hz, hc₂, hr₂⟩ := runBoth_readOod chal q
    ([] ++ [Ev.commit (μ - laneBits + R) (2 ^ laneBits) (stackWordFast μ R q.values.toArray)])
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₂]
  obtain ⟨cs, hcs, hlen, hgood⟩ := hP chal h₂
  obtain ⟨h₃, hc₃, hr₃⟩ := runBoth_alongside chal P.scalarOnly S h₂ cs hcs
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₃]
  refine (hc hadm q (cs ++ [oodClaim z (stackAt q z)]) ?_ ?_ ?_ chal).2 h₃ ?_
  · rw [List.length_append, List.length_singleton]
    omega
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (hgood c hc').2
    · rw [List.mem_singleton.1 hc']
      rfl
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (hgood c hc').1
    · rw [List.mem_singleton.1 hc']
      have := Whir.Complete.isMultilinearFn_eqEval z
      rw [hz] at this
      exact this
  · rw [hc₃, hc₂]
    rfl

end
end LeanVM.Protocol.Pcs.Piop
