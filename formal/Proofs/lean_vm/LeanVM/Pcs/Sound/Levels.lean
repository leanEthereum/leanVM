module

public import LeanVM.Pcs.Sound.FoldGrind

/-!
# The opening of leanPCS, specified

leanPCS's opening (`LeanPcs.verifyWhir`) is leanVM's WHIR opening of two claims batched by a
challenge `ε`, with a proof of work before each fold challenge. Its round-by-round specification
is leanVM's (`LeanVM.Protocol.Whir.Sound.Spec`, Annex B's `thm:rbr`), the fold rounds replaced by
`foldRoundsSpecG`:

* `pcsLevelsG`, `verifyWhirG`: the levels and the opening, returning their trace (leanVM's
  `WhirTrace`): the verifier's own programs return the fold challenges, which the trace holds
  (`whirLevels_eq`, `verifyWhir_eq`);
* `PRounds`: the fold rounds' bounds of each level, at its own grind;
* `levelsSpecP`: the levels from the doom of the first (`LevelPre`), each group of challenges
  within `εmax` after its grind, an accepting return with a good trace (`traceGood`);
* `openingSpec`: **the opening**, from "every bad candidate of the committed word violates the
  claim or the out-of-domain claim" (`StackedPre` of the two claims): `ε` escapes with
  probability at most `L₀/|E|`, `L₀` a bound on the candidates, and the levels follow.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd VerifierProgram
open Finset

/-! ## The programs, returning their trace -/

/-- **The levels, returning their trace**: `LeanPcs.whirLevels` with the same events. -/
def pcsLevelsG (logN laneFolds : ℕ) (eb : List E → E) :
    ℕ → List Level → WhirState → VerifierProgram WhirTrace
  | _, [], _ => VerifierProgram.fail
  | index, [level], s =>
    foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
      finalTailG logN laneFolds eb index level.whir (roundsSt s r) r.1 >>= fun folded ↦
        VerifierProgram.ret (.final r.1 folded)
  | index, level :: next :: rest, s =>
    foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
      midTailC logN index level.whir next.whir (fun s' ↦
        pcsLevelsG logN laneFolds eb (index + 1) (next :: rest) s' >>= fun tr ↦
          VerifierProgram.ret (.mid r.1 tr)) (roundsSt s r) r.1

/-- The fold challenges of a trace, those of the first level first. -/
def traceAlphas : WhirTrace → List E
  | .final alphas _ => alphas
  | .mid alphas rest => alphas ++ traceAlphas rest

/-- The last level of leanPCS's opening, by its fold rounds and leanVM's final level. -/
theorem whirLevels_final (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ) (level : Level)
    (s : WhirState) :
    whirLevels logN laneFolds eb index [level] s =
      foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
        finalTailG logN laneFolds eb index level.whir (roundsSt s r) r.1 >>= fun _ ↦
          VerifierProgram.ret (s.alphas ++ r.1) := by
  obtain ⟨level, bits⟩ := level
  simp only [whirLevels, finalTailG, bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]
  rfl

/-- A level of leanPCS's opening before the last, by its fold rounds and leanVM's level. -/
theorem whirLevels_mid (logN laneFolds : ℕ) (eb : List E → E) (index : ℕ)
    (level next : Level) (rest : List Level) (s : WhirState) :
    whirLevels logN laneFolds eb index (level :: next :: rest) s =
      foldRounds level.foldGrindingBits level.whir.fold s.claim >>= fun r ↦
        midTailC logN index level.whir next.whir
          (fun s' ↦ whirLevels logN laneFolds eb (index + 1) (next :: rest) s')
          (roundsSt s r) r.1 := by
  obtain ⟨level, bits⟩ := level
  obtain ⟨next, bits'⟩ := next
  simp only [whirLevels, midTailC, bind_eq]
  rfl

/-- **The levels return the fold challenges of their trace**, after those of the state. -/
theorem whirLevels_eq (logN laneFolds : ℕ) (eb : List E → E) :
    ∀ (index : ℕ) (levels : List Level) (s : WhirState),
      whirLevels logN laneFolds eb index levels s =
        (pcsLevelsG logN laneFolds eb index levels s).bind fun tr ↦
          VerifierProgram.ret (s.alphas ++ traceAlphas tr)
  | index, [], s => by simp [pcsLevelsG, whirLevels, VerifierProgram.bind]
  | index, [level], s => by
    rw [whirLevels_final]
    simp only [pcsLevelsG, bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
      traceAlphas]
  | index, level :: next :: rest, s => by
    rw [whirLevels_mid]
    simp only [pcsLevelsG, midTailC, bind_eq, VerifierProgram.bind_assoc]
    refine congrArg (VerifierProgram.bind _) (funext fun r ↦ ?_)
    iterate 7 refine congrArg (VerifierProgram.bind _) (funext fun _ ↦ ?_)
    rw [whirLevels_eq logN laneFolds eb (index + 1) (next :: rest)]
    simp only [VerifierProgram.ret_bind, traceAlphas, glueLevel, roundsSt, List.append_assoc]

/-! ## The levels -/

/-- **The fold rounds' bounds of the levels** from level `i`, each at its own grind. -/
def PRounds (codes : ℕ → LevelCode) (εmax : ENNReal) : ℕ → List Level → Type
  | _, [] => PUnit
  | i, level :: rest =>
    RoundBoundsI (codes i) level.foldGrindingBits εmax × PRounds codes εmax (i + 1) rest

variable {μ ℓ₀ : ℕ} {w : List E → E} {codes : ℕ → LevelCode} {εmax : ENNReal}

/-- **The levels' specification**: from level `i`'s doom with a stable predicate `B`, every
group escapes within `εmax` after its grind, and an accepting return has a good trace. -/
noncomputable def levelsSpecP (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) :
    (levels : List Level) → (i pre : ℕ) → PRounds codes εmax i levels →
      LadderOK codes εmax i (levels.map (·.whir)) →
      (B : List (ℕ × ℕ × Word) → TPred) → PredStable i B → (s : WhirState) →
      Spec (pcsLevelsG μ ℓ₀ w i levels s)
        (fun h ↦ LevelPre μ ℓ₀ w i (codes i) pre B s (commits h))
        (fun tr h ↦ traceGood codes i B tr (commits h)) εmax 0 0
  | [], i, pre, _, _, B, _, s =>
    (Spec.fail (Pre := fun h ↦ LevelPre μ ℓ₀ w i (codes i) pre B s (commits h))
      (Post := fun tr h ↦ traceGood codes i B tr (commits h))).mono (fun _ h ↦ h) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl
  | [level], i, pre, RB, hA, B, hB, s =>
    have hA : LadderOK codes εmax i [level.whir] := hA
    ((foldRoundsSpecG μ ℓ₀ w i (codes i) pre B
        (fun cs ↦ ShapeOK i (codes i) cs ∧ cs.length = i + 1) hw hℓ₀ RB.1 level.whir.fold s []
        (by simp [hA.1])).bind' fun r ↦
      ((finalTailSpec μ ℓ₀ w i (codes i) pre B level.whir hw hℓ₀ ⟨hA.1, hA.2.1⟩ hA.2.2 hB
          (roundsSt s r) r.1).mono
        (fun _ hp ↦ ⟨⟨by simpa using hp.1.1, hp.1.2⟩, by rw [hp.2, hA.1]⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun folded ↦
      Spec.ret (Post := fun tr h ↦ traceGood codes i B tr (commits h)) (.final r.1 folded)).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | level :: next :: rest, i, pre, RB, hA, B, hB, s =>
    have hA : LadderOK codes εmax i (level.whir :: next.whir :: rest.map (·.whir)) := hA
    ((foldRoundsSpecG μ ℓ₀ w i (codes i) pre B
        (fun cs ↦ ShapeOK i (codes i) cs ∧ cs.length = i + 1) hw hℓ₀ RB.1 level.whir.fold s []
        (by simp [hA.1])).bind' fun r ↦
      if hr : r.1.length = (codes i).ℓ then
      (midTailSpec μ ℓ₀ w i (codes i) (codes (i + 1)) pre B μ level.whir next.whir rfl
        ⟨hA.1, hA.2.1⟩ hA.2.2.2.head hA.2.2.1 hB (roundsSt s r) r.1 _
        (fun s' ↦
          ((levelsSpecP hw hℓ₀ (next :: rest) (i + 1) (pre + (codes i).ℓ) RB.2 hA.2.2.2
            (nextPred i (codes i) (codes (i + 1)) hA.2.2.1.hκ B r.1)
            (predStable_nextPred hB r.1) s').bind' fun tr ↦
          (Spec.ret (Post := fun tr h ↦ traceGood codes i B tr (commits h))
            (.mid r.1 tr)).mono (fun _ h ↦ ⟨hA.2.2.1.hκ, hr, h⟩) (fun _ _ h ↦ h) le_rfl
            le_rfl le_rfl))).mono
        (fun _ hp ↦ ⟨⟨by simpa using hp.1.1, hp.1.2⟩, hr⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      else Spec.dead.mono (fun _ hp ↦ hr (by rw [hp.2, hA.1])) (fun _ _ h ↦ h) le_rfl zero_le
        le_rfl).mono
      (fun _ hp ↦ ⟨hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## The opening -/

/-- The claim and the out-of-domain claim of an opening, as claims on the committed words. -/
def openingClaims (point : List E) (value : E) (oodPoint : List E) (oodValue : E) :
    List StackClaim :=
  [(eqEval point, value), (eqEval oodPoint, oodValue)]

/-- **The opening, returning its trace**: `LeanPcs.verifyWhir` with the same events. -/
def verifyWhirG (levels : List Level) (n : ℕ) (point : List E) (value : E) (oodPoint : List E)
    (oodValue : E) : VerifierProgram WhirTrace :=
  VerifierProgram.sampleChallenge.bind fun epsilon ↦
    pcsLevelsG n ((levels.head?.map (·.whir.fold)).getD 0)
      (fun x ↦ eqEval point x + epsilon * eqEval oodPoint x) 0 levels
      ⟨value + epsilon * oodValue, [], []⟩

/-- **The opening returns the fold challenges of its trace.** -/
theorem verifyWhir_eq (levels : List Level) (n : ℕ) (point : List E) (value : E)
    (oodPoint : List E) (oodValue : E) :
    verifyWhir levels n point value oodPoint oodValue =
      (verifyWhirG levels n point value oodPoint oodValue).bind fun tr ↦
        VerifierProgram.ret (traceAlphas tr) := by
  unfold verifyWhir verifyWhirG
  simp only [bind_eq, VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun epsilon ↦ ?_)
  rw [whirLevels_eq]
  rfl

/-- Two claims batched by the powers of a challenge. -/
theorem dot_powers_two (ρ a b : E) : dot (powers ρ 2) [a, b] = a + ρ * b := by
  simp [dot, powers, powersFrom]

open Classical in
/-- **The specification of leanPCS's opening.** From `StackedPre` of the claim and the
out-of-domain claim (every bad candidate of the committed word at level 0's threshold violates
one of them), the batching challenge `ε` escapes with probability at most `L₀/|E|`, `L₀` a bound
on the candidates, every later group of challenges within `εmax` after its grind, and an
accepting return has a good trace from level 0's predicate. -/
noncomputable def openingSpec {n R : ℕ} {level : Level} {rest : List Level}
    (point oodPoint : List E) (value oodValue : E) (hpoint : point.length = n)
    (hood : oodPoint.length = n) (hℓ : level.whir.fold = laneBits) (hμ : laneBits ≤ n)
    (hκ₀ : (codes 0).κ = n - laneBits) (hR₀ : (codes 0).R = R)
    (hthr : (codes 0).deg < (codes 0).A) (RB : PRounds codes εmax 0 (level :: rest))
    (hA : LadderOK codes εmax 0 ((level :: rest).map (·.whir))) (L₀ : ℕ)
    (hfin : ∀ W, (Candidates n R ((codes 0).A) W).Finite)
    (hL₀ : ∀ W, (Candidates n R ((codes 0).A) W).ncard ≤ L₀) (Bad : Column n → Prop) :
    Spec (verifyWhirG (level :: rest) n point value oodPoint oodValue)
      (fun h ↦ StackedPre n R ((codes 0).A) (openingClaims point value oodPoint oodValue) Bad
        (commits h))
      (fun tr h ↦ traceGood codes 0 (lvl0Pred n Bad) tr (commits h)) εmax (eBatch 2 L₀) 0 :=
  by
  have hA' : LadderOK codes εmax 0 (level.whir :: rest.map (·.whir)) := hA
  have hℓ₀ : (codes 0).ℓ = laneBits := by rw [← hA'.head.1, hℓ]
  let claims := openingClaims point value oodPoint oodValue
  have hcl : ∀ c ∈ claims, IsMultiaffine n c.1 := by
    intro c hc
    simp only [claims, openingClaims, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · simpa [hpoint] using isMultiaffine_eqEval point
    · simpa [hood] using isMultiaffine_eqEval oodPoint
  let Pre := fun h ↦ StackedPre n R ((codes 0).A) claims Bad (commits h)
  let wρ := fun ρ : E ↦ fun x ↦ eqEval point x + ρ * eqEval oodPoint x
  let tρ := fun ρ : E ↦ value + ρ * oodValue
  have hw : ∀ ρ, wρ ρ = fun x ↦ dot (powers ρ claims.length) (claims.map fun c ↦ c.1 x) :=
    fun ρ ↦ funext fun x ↦ (dot_powers_two ρ _ _).symm
  have ht : ∀ ρ, tρ ρ = dot (powers ρ claims.length) (claims.map (·.2)) :=
    fun ρ ↦ (dot_powers_two ρ _ _).symm
  have S0 : Spec VerifierProgram.sampleChallenge Pre
      (fun ρ h ↦ WhirPre n R (codes 0) (wρ ρ) (tρ ρ) Bad (commits h))
      εmax (eBatch 2 L₀ + 0) 0 :=
    Spec.sampleE (eBatch 2 L₀) fun h₀ hp ↦ by
      have hfinB : {q ∈ Candidates n R ((codes 0).A) (wordOf (commits h₀) 0) | Bad q}.Finite :=
        (hfin _).subset fun q hq ↦ hq.1
      rw [eBatch, ENNReal.div_eq_inv_mul]
      refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun ρ hρ ↦ ?_).trans
        ((card_batch_bad_le claims _ hfinB (by intro q hq; exact hp.2 q hq.1 hq.2)).trans ?_)))
      · simp only [mem_filter, mem_univ, true_and, commits_append_sample] at hρ ⊢
        by_contra hno
        refine hρ ⟨shapeOK_of_shapeOK₀ hκ₀ hR₀ hℓ₀ hp.1, hp.1.1,
          fun q hq hb hh ↦ hno ⟨q, ⟨hq, hb⟩, ?_⟩⟩
        rw [hw, ht] at hh
        exact hh
      · rw [mul_comm]
        exact Nat.mul_le_mul_left _
          ((Set.ncard_le_ncard (by intro q hq; exact hq.1) (hfin _)).trans (hL₀ _))
  have F0 : ∀ ρ, Spec (pcsLevelsG n ((((level :: rest).head?).map (·.whir.fold)).getD 0) (wρ ρ) 0
        (level :: rest) ⟨tρ ρ, [], []⟩)
      (fun h ↦ WhirPre n R (codes 0) (wρ ρ) (tρ ρ) Bad (commits h))
      (fun tr h ↦ traceGood codes 0 (lvl0Pred n Bad) tr (commits h)) εmax 0 0 :=
    fun ρ ↦ Spec.congr (by simp [hℓ])
      ((levelsSpecP (ℓ₀ := laneBits) (by rw [hw]; exact isMultiaffine_batched claims hcl ρ) hμ
        (level :: rest) 0 0 RB hA (lvl0Pred n Bad) (predStable_lvl0Pred n Bad)
        ⟨tρ ρ, [], []⟩).mono
      (fun h hp ↦ levelPre_zero (codes 0) hκ₀ hR₀ hℓ₀ hμ hthr (wρ ρ) (tρ ρ) Bad
        (commits h) hp.1 hp.2.1 hp.2.2)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  exact (Spec.bind S0 F0).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

end LeanPcs
