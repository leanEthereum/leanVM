/-
  Pcs.Whir.Complete.Scheme

  Completeness of the stacked polynomial commitment scheme, `Pcs.StackedOpeningComplete`
  (`Pcs/Statement/Scheme.lean`), from the completeness of the opening (`openingComplete`).
-/

module

public import Pcs.Statement.Scheme
public import Pcs.Whir.Complete.Opening
import Pcs.Whir.Complete.OpeningProof
import Pcs.Prover.Ntt
import Pcs.Prover.WhirTables

/-!
# Completeness of the scheme

`stackedOpeningComplete_holds`: the statement's honest prover (`Pcs.honestStackedProver`) is the
specification's, the stack's word `stackWordFast` being `stackWord` (`Enc.stackWordFast_eq`) and
the opening `openingByWeights` being `honestOpening` (`openingByWeights_eq`, the same tables).
The commitment follows `commitStack` (`follows_commitStack`), the opening follows
`verifyStackedOpening` from that commitment (`openingComplete`), and a followed program accepts in
the interactive run for every challenge function (`interact_of_follows`).
-/

namespace LeanVM.Protocol.Whir.Complete

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
  LeanVM.Protocol.EndToEnd LeanVM.Prover

@[expose] public section

/-- **The statement's opening on stack claims is the specification's**: both run the levels
`levelsA` from the same stack table (`toList_stackTableA`) and the same weight table. -/
theorem openingByWeights_eq {μ : ℕ} (R : ℕ) (q : Column μ) (claims : List StackClaim) :
    openingByWeights μ R q.values.toArray claims = honestOpening μ R q claims := by
  have h1 : stackTableA μ q.values.toArray = (stackTable μ q).toArray := by
    rw [← Enc.toList_stackTableA q, Array.toArray_toList]
  have h2 : ∀ scales, weightTableA μ scales claims = (basisTable μ scales claims).toArray :=
    fun _ ↦ rfl
  simp only [openingByWeights, honestOpening, h1, h2]
  rfl

/-- **The stacked opening is complete.** -/
theorem stackedOpeningComplete_holds : LeanVM.Protocol.Pcs.StackedOpeningComplete := by
  intro μ R hadm q claims hlen hholds hml chal
  have hfast := Enc.stackWordFast_eq (hadm.2.1.trans (by decide)) R q
  refine ⟨?_, fun h hh ↦ ?_⟩
  · have hF : Follows (fun _ _ _ ↦ True)
        (Script.commitS (stackWord μ R q) >>= fun _ ↦ honestOpening μ R q claims)
        (commitStack μ R >>= fun _ ↦ verifyStackedOpening μ R claims) [] :=
      Follows.bind_of (follows_commitStack hadm q []) fun cs _ _ hcs ↦ by
        rw [hcs, List.nil_append]
        exact openingComplete hadm q claims hlen hholds hml
    obtain ⟨⟨⟩, hb, -⟩ := interact_of_follows chal _ _ [] hF
    rw [LeanVM.Protocol.Pcs.honestStackedProver, hfast, openingByWeights_eq]
    exact hb
  · have hc : commits h = [stackCommit μ R q] := by
      rw [hh, LeanVM.Protocol.Pcs.honestRoot, hfast]; rfl
    obtain ⟨⟨⟩, hb, -⟩ := interact_of_follows chal _ _ h
      (hc ▸ openingComplete hadm q claims hlen hholds hml)
    rw [openingByWeights_eq]
    exact hb

end
end LeanVM.Protocol.Whir.Complete
