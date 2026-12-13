/-
  Zkvm.PcsBridge.OpeningIfaceAS

  The deployed opening's interface for the agreement-set extractor: the descent extractor, on
  traces whose start tuples have their levels' degrees.
-/

module

public import Zkvm.PcsBridge.OpeningIface
public import Pcs.Whir.Sound.Lift
import Pcs.Whir.Params.Deployed

/-!
# The opening's interface for the agreement-set extractor

The agreement-set extractor lifts the fold rounds past the first permutation the adversary did not
query (`Pcs.Whir.Sound.descendTraceL`). The lifted descent is the descent where no lifted round is
bad and the trace's start tuples have their levels' degrees (`descendTraceL_eq`, `StartDegs`),
which every good trace has (`startDegs_of_traceGood`). The interface `openingIface D` reads the
statement's contract (`Pcs.ExtractsGood`), which does not carry that fact; `openingIfaceAS D` has
the descent extractor return only on such traces (`descentExtS`), so a good run's trace has the
degrees too (`traceGood_descend`).
-/

namespace LeanVM.Protocol.Whir.Params

open Common Common.Parameters Iop Pcs.Parameters Pcs.Verifier Pcs.Whir.Sound Pcs.Whir.Params
open Pcs.Whir.Sound (tupleStack)
open _root_.Pcs (εmsg laneBits)

@[expose] public section

open Classical in
/-- **The descent extractor on traces with their levels' degrees**: `descentExt D` where the
opening's trace has them (`StartDegs`), nothing otherwise. -/
noncomputable def descentExtS (D : NearDecoder) : Pcs.OpeningExtractor := fun μ R claims h₀ l ↦
  match (verifyStackedOpeningG μ R claims).after l with
  | some (.ret tr) => if StartDegs (codesOf μ R) tr 0 then descentExt D μ R claims h₀ l else none
  | _ => none

/-- Where the ghost opening returns a good trace after `h₀`, the extractor finds a good stack. -/
theorem extractsGood_descentExtS (D : NearDecoder) {μ R : ℕ} (h : Whir.Admissible μ R)
    {claims : List StackClaim} {Bad : Column μ → Prop} {h₀ hist : List Ev} {tr : WhirTrace}
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr (commits hist))
    (hl : ∃ l, hist = h₀ ++ l ∧ (verifyStackedOpeningG μ R claims).after l = some (.ret tr)) :
    Pcs.ExtractsGood (descentExtS D) μ R (thr0Of μ R) claims Bad h₀ hist := by
  obtain ⟨l, hhist, ha⟩ := hl
  obtain ⟨l', hl', W, hW, q, hq, hc, hb⟩ := extractsGood_of_traceGood D h hg ⟨l, hhist, ha⟩
  obtain rfl : l' = l := List.append_cancel_left (hl'.symm.trans hhist)
  have hS : StartDegs (codesOf μ R) tr 0 :=
    startDegs_of_traceGood _ _ (codesOf_fold_le h) tr 0 _ hg
  refine ⟨l', hl', W, hW, q, ?_, hc, hb⟩
  simp only [descentExtS, ha, hS, ↓reduceIte]
  exact hq

/-- The deployed opening from one start history `h₀`, its trace read by `descentExtS`. -/
noncomputable def stackedOpeningSpecS (D : NearDecoder) {μ R : ℕ} (h : Whir.Admissible μ R)
    (claims : List StackClaim) (hcl : ∀ c ∈ claims, IsMultiaffine μ c.1) (Bad : Column μ → Prop)
    (h₀ : List Ev) :
    Spec (verifyStackedOpening μ R claims)
      (fun h ↦ h = h₀ ∧ Pcs.Pooled μ R (thr0Of μ R) claims Bad (commits h))
      (fun _ h ↦ Pcs.ExtractsGood (descentExtS D) μ R (thr0Of μ R) claims Bad h₀ h) εmsg
      (Pcs.eBatchOf claims.length (listMax₀ μ R)) 0 :=
  ((Spec.atStart h₀ ((deployedStackedSpec h claims hcl Bad).mono
      (Pre' := fun h ↦ h = h₀ ∧ Pcs.Pooled μ R (thr0Of μ R) claims Bad (commits h))
      (fun _ hp ↦ stackedPre_of_pooled hp.2) (fun _ _ hg ↦ hg) le_rfl le_rfl le_rfl)).bind
    fun _ ↦ (Spec.ret (T := 0)
      (Post := fun _ h ↦ Pcs.ExtractsGood (descentExtS D) μ R (thr0Of μ R) claims Bad h₀ h) ()).mono
      (fun _ hp ↦ extractsGood_descentExtS D h hp.1 hp.2) (fun _ _ hp ↦ hp) le_rfl le_rfl
      le_rfl).congr (verifyStackedOpeningG_unit μ R claims)

/-- **The deployed stacked opening is sound by list decoding** with `descentExtS`. -/
theorem stackedOpeningSoundWith_descentS (D : NearDecoder) :
    Pcs.StackedOpeningSoundWith thr0Of listMax₀ (descentExtS D) where
  candidates_finite W h := (stackedOpeningSoundWith_descent D).candidates_finite W h
  card_candidates_le W h := (stackedOpeningSoundWith_descent D).card_candidates_le W h
  ood_row h := (stackedOpeningSoundWith_descent D).ood_row h
  lambda_row h := (stackedOpeningSoundWith_descent D).lambda_row h
  opening h claims _ hcl Bad h₀ := ⟨stackedOpeningSpecS D h claims hcl Bad h₀⟩

/-- **The deployed opening's interface for the agreement-set extractor**, over `D`. -/
noncomputable def openingIfaceAS (D : NearDecoder) : EndToEnd.Sound.OpeningIface where
  thr₀ := thr0Of
  listMax₀ := listMax₀
  ext := descentExtS D
  sound := stackedOpeningSoundWith_descentS D

/-- **A good trace of `openingIfaceAS D`**: its start tuples have their levels' degrees, and its
descent over the history's commitments ends on a level-0 tuple whose stack is not bad. -/
theorem traceGood_descend (D : NearDecoder) {μ R : ℕ} {Bad : Column μ → Prop} {tr : WhirTrace}
    {h : List Ev} (hg : (openingIfaceAS D).TraceGood μ R Bad tr h) :
    StartDegs (codesOf μ R) tr 0 ∧ ∃ m T, descendTrace D (codesOf μ R) (commits h) tr 0 =
      some ⟨m, T⟩ ∧ ∃ (hm : m = laneBits) (hμ : laneBits ≤ μ), ¬ Bad (tupleStack hμ (hm ▸ T)) := by
  obtain ⟨claims, h₀, l, rfl, ha, -, -, q, hq, -, hb⟩ := hg
  change descentExtS D μ R claims h₀ l = some q at hq
  simp only [descentExtS, ha] at hq
  split_ifs at hq with hS
  refine ⟨hS, ?_⟩
  rw [descentExt_of_after D ha] at hq
  obtain ⟨⟨m, T⟩, hd, hq⟩ := Option.bind_eq_some_iff.mp hq
  dsimp only at hq
  split_ifs at hq with hm hμ
  cases hq
  exact ⟨m, T, hd, hm, hμ, hb⟩

end
end LeanVM.Protocol.Whir.Params
