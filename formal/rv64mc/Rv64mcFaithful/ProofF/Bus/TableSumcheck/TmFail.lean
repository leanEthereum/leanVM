/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFail

  **`TmS` from the contract's two stops**: a panic of the terminal at table `k` (a `JUMP` column, a form's column,
  the values' `dot`) is `termsFail` (`tm_terms`), so where the transcript after the rows is checked it is
  `TableSumcheckFail`; with the allocation stops from the budget (`tms_room`), `TmS` holds from a stop
  without `Room τ P` and a stop where the Model fails (`tms_all`).

  ## Main results

  * `tm_terms`, `tms_all`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmRoom
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TOkFail

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.Model LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **A panic of the terminal at table `k` is `termsFail`.** -/
theorem tm_terms {c : Tf} {tables : List Model.TableRust} {rows : List (List E × List E)}
    {busForms : List (List Form)} {ws : List E} (hX : c.X = ((tables.zip rows).zip busForms).zip ws) {k : Nat}
    (hk : k < c.X.length)
    (h : (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13) ∨
      (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) ∨
      Model.dotRust c.fps (vals c k hk) = none) :
    termsFail tables rows busForms c.fps := by
  have hk' : k < ((tables.zip rows).zip busForms).length := by
    have := hk; rw [hX, List.length_zip] at this; omega
  have e : c.X[k].1 = ((tables.zip rows).zip busForms)[k] := by simp only [hX, List.getElem_zip]
  refine ⟨c.X[k].1, e ▸ List.getElem_mem hk', ?_⟩
  rcases h with h | ⟨j, hj, tm, htm, i, hi, hl⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨c.X[k].1.2[j], List.getElem_mem hj, tm, htm, i, hi, hl⟩)
  · refine .inr (.inr fun hle => ?_)
    simp only [Model.dotRust, vals, List.length_map] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hne
      exact hne hle

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} {Q : State rvIsa → Prop} {top : Word}

/-- **`TmS` from the contract's stops**: after `sumcheck`'s and the rows' runs, a stop without `Room τ P` (the
terminal's budget within `τ + P`) and a stop where `TableSumcheckFail` holds. -/
theorem tms_all {regs : Reg → Word} {m M' : MachineState} {tables : List Model.TableRust} {heights : List Nat}
    {busForms : List (List Form)} {ws cps fps : List E} {target : E} {t : Model.TState} {ch : List E} {cv : E}
    {t₁ t' : Model.TState} {rows : List (List E × List E)} {wp rp : Word} {lv' : List Hole} {τ' τ P : Nat}
    {bss : Nat → List (List Hole)}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t'))
    (hB : τ' + ((tables.zip busForms).map tcostT).sum ≤ τ + P)
    (hR : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc τ P → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hF : ∀ fr st r' m', r' .x10 = 2 → TableSumcheckFail tables heights busForms fps target t →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) :
    TmS env p L Q top regs m M' tables rows busForms ws cps fps wp rp lv' τ' t'.checked bss := by
  have hX : (tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss).X =
      ((tables.zip rows).zip busForms).zip ws := rfl
  have hf : t'.checked = true → ∀ fr st r' m', r' .x10 = 2 →
      termsFail tables rows busForms fps → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩ :=
    fun hc fr st r' m' h2 ht => hF fr st r' m' h2 (.inr ⟨ch, cv, t₁, hrun, .inr ⟨rows, t', hr, hc, ht⟩⟩)
  refine tms_of hB hR (fun hc k hk fr st r' m' h2 h => hf hc fr st r' m' h2 (tm_terms hX hk (.inl h)))
    (fun hc k hk fr st r' m' h2 h => hf hc fr st r' m' h2 (tm_terms hX hk (.inr (.inl h))))
    (fun hc k hk fr st r' m' h2 h => hf hc fr st r' m' h2 (tm_terms hX hk (.inr (.inr h))))

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tms_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tms_all

end Rv64mc.ProofF.Bus.TableSumcheck
