/-
  LeanVM.Guest.B1.Pcs.FoldRoundsRole

  `pcs_fold_rounds` meets its role: its relation is the role's meaning, at every specialization.
-/

module

public import LeanVM.Guest.B1.Pcs.FoldRounds
public import LeanVM.Guest.B1.Pcs.Roles
import LeanVM.Guest.B1.Common.Vc

/-!
# The fold rounds' role

`Roles.lean` states what the level's proofs read of `pcs_fold_rounds`
(`MeaningPcsFoldRounds`): a run of the verifier's `foldRounds` on the words at the cursor.
`FoldRounds.lean` proves the sharper `FoldRoundsOut`, which names the words and their run
(`foldRun`). **`pcs_fold_rounds_meaning`** takes one to the other, so that an edit of the roles'
statements rebuilds this module and not the loops' proofs.
-/

@[expose] public section

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (osParams)

/-- **`pcs_fold_rounds`'s relation is its role's meaning**, at every specialization. -/
theorem pcs_fold_rounds_meaning : ∀ e ∈ foldRoundsTable, ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd e.2.1 args rets → MeaningPcsFoldRounds e.1 rd args rets := by
  intro e he rd args rets h
  -- The function has six parameters.
  obtain ⟨fs0, cur, claim, alphas, tabs, rg, rfl⟩ :
      ∃ fs0 cur claim alphas tabs rg, args = [fs0, cur, claim, alphas, tabs, rg] := by
    obtain ⟨⟨fn, hfind, hps, -⟩, -⟩ := foldRoundsTable_ok e he
    obtain ⟨σ, hargs, -⟩ := (rel_iff_fnSem hfind _ _).mp h
    exact ⟨_, _, _, _, _, _, by rw [← hargs, hps]; rfl⟩
  intro S rounds himg hS htabs hlt hrg
  obtain ⟨κ, hκ11, hκ, L, hrd⟩ := himg
  subst hrg
  obtain ⟨rs, hlen, hreads, as, claim', S', hrun, hreadsA, p, hp, rfl⟩ :=
    pcs_fold_rounds_sound e he L hκ hκ11 rd hrd hlt hS (fun _ ↦ htabs) h
  have hruns := foldRounds_runsTo hrun
  rw [hlen] at hruns
  exact ⟨foldWords e.1 rs, as, claim', S', p, hreads, hreadsA, hruns, hp,
    by rw [length_foldWords, hlen]⟩

end LeanVM.Guest.B1.Pcs

end
