/-
  Pcs.Whir.Params.Opening

  The deployed WHIR opening satisfies the statement's contract `Pcs.StackedOpeningSound`, with the
  descent from the final polynomial as its extractor.
-/

module

public import Pcs.Whir.Params.DescentCheck
public import Pcs.Whir.Sound.Descent
public import Common.RoundByRound.SpecRules.Leaves
import Common.Field
import Common.FieldBits
import Common.RoundByRound.Prog
import Common.RoundByRound.SpecRules.Basic
import Common.RoundByRound.SpecRules.Bind
import Pcs.FiatShamir.Compile.SpecRules.CommitStack
import Common.Statement.Multilinear
import Pcs.Statement.Parameters
import Common.Statement.Prover.Script
import Common.Statement.Verifier.RoundByRound
import Pcs.Statement.Security
import Pcs.Statement.Scheme
import Common.Statement.Sumcheck
import Pcs.Statement.Whir
import Pcs.Verifier.Phases
import Pcs.Whir.Sound.DescentT

/-!
# The deployed opening is sound

`stackedOpeningSoundWith_descent D`: the deployed stacked opening satisfies
`Pcs.StackedOpeningSoundWith` at level 0's threshold `thr0Of`, with the list bound `listMax₀`
(`candidates_facts`, `ood_row`, `lambda_row`) and the extractor `descentExt D` over any near-tuple
decoder `D`. The extractor runs the ghost opening `verifyStackedOpeningG` on the opening's
transcript for its trace, descends from the final polynomial through the committed words
(`descendTrace`), and returns the stack of level 0's tuple (`EndToEnd.Sound.tupleStack`). The
specification is `deployedStackedSpec`, read on the opening (`verifyStackedOpeningG_unit`); where
it accepts in doom, its trace is good, so the descent ends on a candidate at the threshold that is
not bad (`descend_cand`). `stackedOpeningSound_holds` is the statement.

`shape_commitStack`: the stack's root, as `commitStack` reads it, has level 0's shape.
-/

/-! ## Level 0's stack -/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial

@[expose] public section

/-- **The stack of a level-0 tuple**: block `u` is the `K`-limb of lane `u`'s low part. -/
noncomputable def tupleStack {μ : ℕ} (hμ : laneBits ≤ μ) (U : (Fin laneBits → Bool) → E[X]) :
    Column μ :=
  stackOf hμ fun u x ↦ (lowMsg (μ - laneBits) (U ((bitsEquiv laneBits).symm u)) x).limb 0

/-- A stack whose blocks are a tuple's low parts is the tuple's stack. -/
theorem tupleStack_eq {μ : ℕ} (hμ : laneBits ≤ μ) {U : (Fin laneBits → Bool) → E[X]}
    {q : Column μ} (h : ∀ u, lowMsg (μ - laneBits) (U u) = blockOf q (bitsEquiv laneBits u)) :
    tupleStack hμ U = q := by
  refine eq_of_blockOf_eq hμ fun u ↦ ?_
  rw [tupleStack, blockOf_stackOf]
  funext x
  have hx := congrFun (h ((bitsEquiv laneBits).symm u)) x
  rw [Equiv.apply_symm_apply] at hx
  rw [hx]
  simp [EndToEnd.blockOf, limb_ofK]

end
end LeanVM.Protocol.EndToEnd.Sound

namespace LeanVM.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound (tupleStack tupleStack_eq)
open Polynomial

@[expose] public section

/-! ## The root -/

/-- The stack's word is the first commitment's. -/
theorem shape_word {μ R : ℕ} {cs : List (ℕ × ℕ × Word)} (h : ShapeOK₀ μ R cs) :
    firstWordC cs = some (wordOf cs 0) := by
  obtain ⟨-, W, hW, -⟩ := h
  rw [firstWordC, wordOf, List.head?_eq_getElem?, hW]
  rfl

/-- The stack's root, as `commitStack` reads it, has level 0's shape. -/
theorem shape_commitStack {μ R : ℕ} (h : Whir.Admissible μ R) {e : Ev}
    (hw : ∀ ht w W, e = Ev.commit ht w W → WellShaped w W)
    (ha : (commitStack μ R).after [e] = some (.ret ())) : ShapeOK₀ μ R (commits [e]) := by
  obtain ⟨level, rest, W, hc, he⟩ := Sound.commitStack_after_ret ha
  obtain ⟨level', rest', F⟩ := level0Facts (shapeOK_of_admissible h)
  have heq := F.hc
  rw [hc, Option.some.injEq, List.cons.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hfold := F.hℓ
  have hrate : level.logInvRate = R := by rw [F.hA.head.2, F.hR₀]
  obtain rfl : e = Ev.commit (levelShape μ level (2 ^ level.fold)).1
      (levelShape μ level (2 ^ level.fold)).2 W := by simpa using he
  refine ⟨rfl, W, ?_, ?_⟩
  · simp only [commits, List.getElem?_cons_zero, levelShape, hfold, hrate]
  · have := hw _ _ _ rfl
    rwa [levelShape, hfold] at this

/-- The pooled relation at level 0's threshold is the opening's `StackedPre`. -/
theorem stackedPre_of_pooled {μ R A : ℕ} {claims : List StackClaim} {Bad : Column μ → Prop}
    {cs : List (ℕ × ℕ × Word)} (h : Pcs.Pooled μ R A claims Bad cs) :
    StackedPre μ R A claims Bad cs :=
  ⟨h.1, h.2 _ (shape_word h.1)⟩

/-! ## The descent -/

/-- A level-0 tuple at level 0's threshold whose stacks are not all bad: its stack is a candidate
of the committed word that is not bad. -/
theorem tuple_candidate {μ R : ℕ} (P₀ : LevelCode) (hμ : laneBits ≤ μ)
    (hκ : P₀.κ = μ - laneBits) (hR : P₀.R = R) (hℓ : P₀.ℓ = laneBits) (hthr : P₀.deg < P₀.thr 0)
    (Bad : Column μ → Prop) (cs : List (ℕ × ℕ × Word)) (T : (Fin P₀.ℓ → Bool) → E[X])
    (hT : ¬ lvl0Pred μ Bad cs P₀.ℓ T) (hd : DegLE P₀.deg T)
    (hag : P₀.thr 0 ≤ (agreeT P₀.dom T (rowsOf P₀.ℓ (laneO 0 cs P₀.n))).card) :
    ∃ hm : P₀.ℓ = laneBits, tupleStack hμ (hm ▸ T) ∈ Candidates μ R (P₀.thr 0) (wordOf cs 0) ∧
      ¬ Bad (tupleStack hμ (hm ▸ T)) := by
  obtain ⟨κ, R', ℓ, A, h64, hR1⟩ := P₀
  dsimp only at hκ hR hℓ hthr hT hd hag ⊢
  subst hκ hR hℓ
  obtain ⟨q, hq, hUq⟩ := exists_candidate_of_tuple hμ h64 hthr cs T hd hag
  have he : tupleStack hμ T = q := tupleStack_eq hμ hUq
  refine ⟨rfl, ?_, fun hb ↦ hT fun _ q' hq' ↦ ?_⟩
  · show tupleStack hμ T ∈ _
    rw [he]
    exact hq
  · have : q' = q := eq_of_blockOf_eq hμ fun u ↦ by
      have h1 := hq' ((bitsEquiv laneBits).symm u)
      have h2 := hUq ((bitsEquiv laneBits).symm u)
      rw [Equiv.apply_symm_apply] at h1 h2
      exact h1.symm.trans h2
    rw [this, ← he]
    exact hb

/-- **The descent of a good trace ends on a good candidate** at the deployed parameters: the
descent returns a tuple of level 0, and its stack is a candidate of the committed word at level
0's threshold that is not bad. -/
theorem descend_cand {μ R : ℕ} (h : Whir.Admissible μ R) (D : NearDecoder)
    (Bad : Column μ → Prop) (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ m T, descendTrace D (codesOf μ R) cs tr 0 = some ⟨m, T⟩ ∧
      ∃ (hm : m = laneBits) (hμ : laneBits ≤ μ),
        tupleStack hμ (hm ▸ T) ∈ Candidates μ R (thr0Of μ R) (wordOf cs 0) ∧
          ¬ Bad (tupleStack hμ (hm ▸ T)) := by
  obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible h)
  obtain ⟨T, hd, hT, hrest⟩ := descendTrace_of_traceGood D (codesOf μ R) cs
    (fun i j h1 h2 ↦ codesOf_thr h i j h1 h2) tr 0 _ hg
  have hℓ : (codesOf μ R 0).ℓ = laneBits := by rw [← F.hA.head.1, F.hℓ]
  obtain ⟨hdeg, hag⟩ := hrest (by rw [hℓ]; decide) (deployedBounds (shapeOK_of_admissible h) 0).hA
  obtain ⟨hm, hq, hb⟩ :=
    tuple_candidate (codesOf μ R 0) F.hμ F.hκ₀ F.hR₀ hℓ F.hthr Bad cs T hT hdeg hag
  rw [F.hthr₀] at hq
  exact ⟨_, T, hd, hm, F.hμ, hq, hb⟩

/-! ## The extractor -/

/-- **The descent extractor**, over the near-tuple decoder `D`: the trace the opening's transcript
`l` gives on the ghost opening, descended from its final polynomial through the words committed
in `h₀` and `l` (`descendTrace`), and the stack of level 0's tuple. -/
noncomputable def descentExt (D : NearDecoder) : Pcs.OpeningExtractor := fun μ R claims h₀ l ↦
  match (verifyStackedOpeningG μ R claims).after l with
  | some (.ret tr) => (descendTrace D (codesOf μ R) (commits (h₀ ++ l)) tr 0).bind fun T ↦
    if hm : T.1 = laneBits then
      if hμ : laneBits ≤ μ then some (tupleStack hμ (hm ▸ T.2)) else none
    else none
  | _ => none

/-- On a transcript along which the ghost opening returns `tr`, the extractor descends `tr`. -/
theorem descentExt_of_after (D : NearDecoder) {μ R : ℕ} {claims : List StackClaim}
    {h₀ l : List Ev} {tr : WhirTrace}
    (ha : (verifyStackedOpeningG μ R claims).after l = some (.ret tr)) :
    descentExt D μ R claims h₀ l =
      (descendTrace D (codesOf μ R) (commits (h₀ ++ l)) tr 0).bind fun T ↦
        if hm : T.1 = laneBits then
          if hμ : laneBits ≤ μ then some (tupleStack hμ (hm ▸ T.2)) else none
        else none := by
  simp only [descentExt, ha]

/-- Where the ghost opening returns a good trace after `h₀`, the extractor finds a good stack. -/
theorem extractsGood_of_traceGood (D : NearDecoder) {μ R : ℕ} (h : Whir.Admissible μ R)
    {claims : List StackClaim} {Bad : Column μ → Prop} {h₀ hist : List Ev} {tr : WhirTrace}
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr (commits hist))
    (hl : ∃ l, hist = h₀ ++ l ∧ (verifyStackedOpeningG μ R claims).after l = some (.ret tr)) :
    Pcs.ExtractsGood (descentExt D) μ R (thr0Of μ R) claims Bad h₀ hist := by
  obtain ⟨l, rfl, ha⟩ := hl
  obtain ⟨c, rest, hc⟩ := List.exists_cons_of_ne_nil (traceGood_ne_nil _ _ tr 0 _ hg)
  obtain ⟨m, T, hd, hm, hμ, hq, hb⟩ := descend_cand h D Bad tr _ hg
  refine ⟨l, rfl, wordOf (commits (h₀ ++ l)) 0, ?_, tupleStack hμ (hm ▸ T), ?_, hq, hb⟩
  · rw [hc]
    rfl
  · rw [descentExt_of_after D ha, hd]
    simp only [Option.bind_some]
    rw [dite_eq_left hm, dite_eq_left hμ]

/-! ## The contract -/

/-- The deployed opening from one start history `h₀`: `deployedStackedSpec` from the pooled
relation, with the run that returned (`Spec.atStart`), its trace read by the extractor, on the
opening (`verifyStackedOpeningG_unit`). -/
noncomputable def stackedOpeningSpec (D : NearDecoder) {μ R : ℕ} (h : Whir.Admissible μ R)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1) (Bad : Column μ → Prop)
    (h₀ : List Ev) :
    Spec (verifyStackedOpening μ R claims)
      (fun h ↦ h = h₀ ∧ Pcs.Pooled μ R (thr0Of μ R) claims Bad (commits h))
      (fun _ h ↦ Pcs.ExtractsGood (descentExt D) μ R (thr0Of μ R) claims Bad h₀ h) εmsg
      (EndToEnd.Sound.eBatchOf claims.length (listMax₀ μ R)) 0 :=
  ((Spec.atStart h₀ ((deployedStackedSpec h claims hcl Bad).mono
      (Pre' := fun h ↦ h = h₀ ∧ Pcs.Pooled μ R (thr0Of μ R) claims Bad (commits h))
      (fun _ hp ↦ stackedPre_of_pooled hp.2) (fun _ _ hg ↦ hg) le_rfl le_rfl le_rfl)).bind
    fun _ ↦ (Spec.ret (T := 0)
      (Post := fun _ h ↦ Pcs.ExtractsGood (descentExt D) μ R (thr0Of μ R) claims Bad h₀ h) ()).mono
      (fun _ hp ↦ extractsGood_of_traceGood D h hp.1 hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).congr (verifyStackedOpeningG_unit μ R claims)

/-- **The deployed stacked opening is sound by list decoding**, at level 0's threshold `thr0Of`,
with the list bound `listMax₀` and the descent extractor over any near-tuple decoder. -/
theorem stackedOpeningSoundWith_descent (D : NearDecoder) :
    Pcs.StackedOpeningSoundWith thr0Of listMax₀ (descentExt D) where
  candidates_finite W h := (candidates_facts h W).1
  card_candidates_le W h := (candidates_facts h W).2
  ood_row h := countBits_eq Whir.oodGrindingBits ▸ ood_row h
  lambda_row h := countBits_eq Whir.batchGrindingBits ▸ lambda_row h
  opening h claims _ hcl Bad h₀ := ⟨stackedOpeningSpec D h claims hcl Bad h₀⟩

/-- **The stacked opening is sound** (`Pcs.StackedOpeningSound`), by the deployed WHIR opening. -/
theorem stackedOpeningSound_holds : Pcs.StackedOpeningSound :=
  ⟨thr0Of, listMax₀, descentExt newtonNearDecoder, stackedOpeningSoundWith_descent _⟩

end
end LeanVM.Protocol.Whir.Params
