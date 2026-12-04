/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TOkFail

  **The terminal's no-panic facts against the Model**: every table's `TOk` over the loop's zip rules out
  `termsFail`.

  ## Main results

  * `tok_terms`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmLoop
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs

namespace Rv64mc.ProofF.Bus.TableSumcheck

open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.FormEval (FormFail)

/-- **No table the terminal reaches panics**: with the loop's zip `c.X` the tables, rows and forms zipped with at
least as many weights, every table's `TOk` gives `¬ termsFail`. -/
theorem tok_terms {c : Tf} {tables : List Model.TableRust} {rows : List (List E × List E)}
    {busForms : List (List Form)} {ws : List E} (hX : c.X = ((tables.zip rows).zip busForms).zip ws)
    (hws : ((tables.zip rows).zip busForms).length ≤ ws.length) (hO : ∀ k, TOk c k) :
    ¬ termsFail tables rows busForms c.fps := by
  rintro ⟨x, hx, hf⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  have hkX : k < c.X.length := by rw [hX, List.length_zip]; omega
  have e : c.X[k] = (((tables.zip rows).zip busForms)[k], ws[k]'(by omega)) := by
    simp only [hX, List.getElem_zip]
  obtain ⟨h1, h2, v, h3⟩ := hO k hkX
  rw [e] at h1 h2
  rcases hf with hf | ⟨f, hf, tm, htm, j, hj, hl⟩ | hf
  · exact h1 hf
  · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hf
    exact h2 n hn ⟨tm, htm, j, hj, hl⟩
  · simp only [Model.dotRust, vals, List.length_map] at h3
    split at h3
    · rename_i hle
      rw [e] at hle
      exact hf hle
    · exact absurd h3 (by simp)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tok_terms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tok_terms

end Rv64mc.ProofF.Bus.TableSumcheck
