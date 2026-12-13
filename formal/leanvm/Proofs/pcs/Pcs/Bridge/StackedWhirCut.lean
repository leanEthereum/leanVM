/-
  Pcs.Bridge.StackedWhirCut

  The stacked WHIR opening cut before its final query: the cut returns the opening's trace and the
  final level's rest, and the descent extractor reads only the trace and the words committed up to
  the cut.
-/

module

public import Pcs.Bridge.StackedWhir
public import Pcs.Whir.Sound.CutShape
public import Pcs.Whir.Sound.CutK
public import Pcs.Whir.Params.Opening
import Common.Field
import Iop.RoundByRound.SpecRules.Basic

/-!
# Stacked WHIR, cut before its final query

The stacked opening is cut at its final polynomial (`Whir.Sound.verifyStackedOpeningK`): the cut returns the opening's trace (`WhirTrace`) and the program left, the final level's rest (`finalTailRest`); `Pcs.stackedCutExtract D` descends the trace through the words committed up to the cut (`descendTrace`) to level 0's stack (`tupleStack`).

These are the facts of the cut a verifier program ending in stacked WHIR's opening uses for its final cut (`Iop.FinalCut`, `Theory/Snark/Compiler/Bcs.lean`):

* The opening is the cut, then the program left (`verifyStackedOpening_eq_K`).
* The program left is the final level's rest (`returns_verifyStackedOpeningK`), at the ladder's
  final depth and count.
* The ghost opening is the cut then the program left, returning the trace
  (`verifyStackedOpeningG_eq_K`), and the program left commits nothing (`noCommitQ_finRest`), so
  the descent extractor (`Whir.Params.descentExt`) on the whole opening is the cut's extractor on
  the words committed up to the cut; at admissible sizes the extractor's guards hold
  (`level0Facts`).
-/

namespace Pcs.Whir.Sound

open Common.Parameters Pcs.Parameters Common Iop Pcs.Verifier Pcs.Whir.Sound
open scoped ENNReal

@[expose] public section

/-! ## What the cut returns -/

/-- **What the cut levels return**: the final level's rest, at the final depth and count of the
levels from the state `s`. -/
theorem returns_whirLevelsK {logN laneFolds : ℕ} {eb : List E → E} :
    ∀ {index : ℕ} {levels : List Whir.Level} {s : WhirState}
      {d : WhirTrace × VerifierProgram Unit},
      VerifierProgram.Returns (whirLevelsK logN laneFolds eb index levels s) d →
      ∃ index' level s' rounds folded,
        d.2 = finalTailRest logN laneFolds eb index' level s' rounds folded ∧
        logN - s'.alphas.length + level.logInvRate = finalDepth logN s.alphas.length levels ∧
        level.queries = finalCount levels
  | _, [], _, _, h => by
    rw [whirLevelsK] at h
    cases h
  | index, [level], s, d, h => by
    rw [whirLevelsK] at h
    obtain ⟨r, hr, h⟩ := VerifierProgram.returns_bind h
    unfold finK at h
    obtain ⟨folded, -, h⟩ := VerifierProgram.returns_bind h
    rw [VerifierProgram.returns_ret h]
    refine ⟨index, level, r.1, r.2, folded, rfl, ?_, rfl⟩
    rw [finalDepth_single, returns_foldRounds hr]
  | index, level :: next :: rest, s, d, h => by
    rw [whirLevelsK] at h
    obtain ⟨r, hr, h⟩ := VerifierProgram.returns_bind h
    rw [midTailC_eq_pre] at h
    obtain ⟨p, hp, h⟩ := VerifierProgram.returns_bind h
    obtain ⟨d', hd', h⟩ := VerifierProgram.returns_bind h
    rw [VerifierProgram.returns_ret h]
    obtain ⟨index', level', s', rounds, folded, h2, hdepth, hcount⟩ := returns_whirLevelsK hd'
    refine ⟨index', level', s', rounds, folded, h2, ?_, ?_⟩
    · rw [hdepth, returns_midTailPre hp, returns_foldRounds hr, finalDepth_cons]
    · rw [hcount, finalCount_cons]

/-- **What the cut opening returns**: the final level's rest, at the final depth and count of the
shape's ladder. -/
theorem returns_verifyStackedOpeningK {μ R : ℕ} {claims : List StackClaim}
    {d : WhirTrace × VerifierProgram Unit}
    (h : VerifierProgram.Returns (verifyStackedOpeningK μ R claims) d) :
    ∃ config, Whir.ladder μ R = some config ∧ ∃ laneFolds eb index level s rounds folded,
      d.2 = finalTailRest μ laneFolds eb index level s rounds folded ∧
      μ - s.alphas.length + level.logInvRate = finalDepth μ 0 config ∧
      level.queries = finalCount config := by
  unfold verifyStackedOpeningK verifyWhirK at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  obtain ⟨config, hc, h⟩ := VerifierProgram.returns_bind h
  exact ⟨config, returns_liftOption hc, _, _, returns_whirLevelsK h⟩

end
end Pcs.Whir.Sound

namespace Pcs

open Pcs.Parameters Iop
  Pcs.Whir.Sound Pcs.Whir.Params
open scoped ENNReal

@[expose] public section

/-- **Stacked WHIR's extractor at its cut**, over the near-tuple decoder `D`: from the cut's trace
and the words committed up to the cut, the descent to level 0's stack, where the stack has at
least `laneBits` variables and level 0's code at least as many points as a block. -/
noncomputable def stackedCutExtract (D : NearDecoder) (μ R : ℕ) (tr : WhirTrace)
    (words : List (ℕ × ℕ × Word)) : Option (Column μ) :=
  if hμ : laneBits ≤ μ then
    if 2 ^ (μ - laneBits) ≤ (codesOf μ R 0).n then
      (descendTrace D (codesOf μ R) words tr 0).bind fun T ↦
        if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
    else none
  else none

variable {D : NearDecoder}

/-- **The descent extractor reads the cut's trace and the words committed up to the cut**: on a
run of the cut returning `d` then of `d`'s program, at admissible sizes. -/
theorem stackedWhirCut_extract_eq {μ R : ℕ} {claims : List StackClaim} {h₀ l₁ l₂ : List Ev}
    {d : WhirTrace × VerifierProgram Unit} (hadm : Whir.Admissible μ R)
    (h1 : (verifyStackedOpeningK μ R claims).after l₁ = some (.ret d))
    (h2 : d.2.after l₂ = some (.ret ())) :
    descentExt D μ R claims h₀ (l₁ ++ l₂) =
      stackedCutExtract D μ R d.1 (commits (h₀ ++ l₁)) := by
  have hG : (verifyStackedOpeningG μ R claims).after (l₁ ++ l₂) = some (.ret d.1) := by
    rw [verifyStackedOpeningG_eq_K, VerifierProgram.after_bind_append _ h1]
    have := VerifierProgram.after_bind_append (fun _ ↦ VerifierProgram.ret d.1) h2 []
    rw [List.append_nil] at this
    rw [this]
    rfl
  obtain ⟨-, -, lf, eb, index, level, s, rounds, folded, hd2, -, -⟩ :=
    returns_verifyStackedOpeningK (returns_of_after h1)
  have hnil : commits l₂ = [] := by
    rw [hd2] at h2
    exact (noCommitQ_finRest μ lf eb index level s rounds (.final rounds folded)).commits_nil
      (VerifierProgram.after_bind_of_after _ _ _ h2)
  obtain ⟨level0, rest0, F⟩ := level0Facts (shapeOK_of_admissible hadm)
  have hn : 2 ^ (μ - laneBits) ≤ (codesOf μ R 0).n := by
    rw [LevelCode.n, F.hκ₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  show descentExt D μ R claims h₀ (l₁ ++ l₂) =
    if hμ : laneBits ≤ μ then
      if 2 ^ (μ - laneBits) ≤ (codesOf μ R 0).n then
        (descendTrace D (codesOf μ R) (commits (h₀ ++ l₁)) d.1 0).bind fun T ↦
          if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
      else none
    else none
  rw [descentExt_of_after D hG, ← List.append_assoc, commits_append (h₀ ++ l₁), hnil,
    List.append_nil, dite_eq_left F.hμ, ite_eq_left hn]
  refine congrArg (Option.bind _) (funext fun T ↦ ?_)
  by_cases hm : T.1 = laneBits
  · rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left F.hμ]
  · rw [dite_eq_right hm, dite_eq_right hm]

end
end Pcs
