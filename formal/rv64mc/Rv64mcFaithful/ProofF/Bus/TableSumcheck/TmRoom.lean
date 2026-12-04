/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmRoom

  **`TmS`'s allocation stops from the budget**: at table `k` of the terminal, the top `ttau c k` plus the
  constraints' block, or plus the constraints' and the values' blocks, is within the terminal's budget
  (`ttau c k + tcost X[k] ≤ ttau c X.length`, then `tcost_le`), so a stop without room there is a stop without room
  for the caller's peak (`tm_room`, `tms_room`); `TmS` is then its three panics' stops (`tms_of`).

  ## Main results

  * `tm_room`, `tms_room`, `tms_of`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkAll

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.Model LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Layout.TableConstraints (constraintsP)
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

/-- **Table `k`'s allocations are within the terminal's budget** `B`. -/
theorem tm_room {c : Tf} {tables : List Model.TableRust} {rows : List (List E × List E)}
    {busForms : List (List Form)} {ws : List E} (hX : c.X = ((tables.zip rows).zip busForms).zip ws) {B : Nat}
    (hB : c.τ0 + ((tables.zip busForms).map tcostT).sum ≤ B) {k : Nat} (hk : k < c.X.length) :
    ttau c k + tcost c.X[k] ≤ B := by
  have h1 := ttau_succ c hk
  have h2 : ttau c (k + 1) ≤ c.τ0 + (c.X.map tcost).sum := by
    unfold ttau
    have e := congrArg (fun l => (l.map tcost).sum) (List.take_append_drop (k + 1) c.X)
    simp only [List.map_append, List.sum_append] at e
    omega
  have h3 := tcost_le tables rows busForms ws
  rw [← hX] at h3
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {L : Link} {Q : State rvIsa → Prop} {top : Word}

/-- **`TmS`'s allocation stops** (its second conjunct, and its first's `Room` disjunct) from a stop without room
for `P` at `τ`, the terminal's budget within `τ + P`. -/
theorem tms_room {regs : Reg → Word} {m M' : MachineState} {tables : List Model.TableRust}
    {rows : List (List E × List E)} {busForms : List (List Form)} {ws cps fps : List E} {wp rp : Word}
    {lv' : List Hole} {τ' τ P : Nat} {bss : Nat → List (List Hole)}
    (hB : τ' + ((tables.zip busForms).map tcostT).sum ≤ τ + P)
    (hR : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc τ P → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) :
    let c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss
    (∀ k (hk : k < c.X.length) r M fr st r' m', r' .x10 = 2 →
      ¬ Room env.alloc (ttau c k) (constraintsP c.X[k].1.1.1 r M) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) ∧
    (∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 ∧ 0 < c.X[k].1.2.length ∧ ¬ Room env.alloc
      (ttau c k + (if c.X[k].1.1.1.opcode = 4 then alignSize 32 else 0)) (alignSize (16 * c.X[k].1.2.length)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) := by
  intro c
  have hX : c.X = ((tables.zip rows).zip busForms).zip ws := rfl
  have hb : ∀ k (hk : k < c.X.length), ttau c k + tcost c.X[k] ≤ τ + P := fun k hk => tm_room hX hB hk
  refine ⟨fun k hk r M fr st r' m' h2 hn => hR fr st r' m' h2 fun hr => hn ?_,
    fun k hk fr st r' m' ⟨h2, hp, hn⟩ => hR fr st r' m' h2 fun hr => hn ?_⟩
  · have := hb k hk
    simp only [Room, constraintsP, tcost] at hr this ⊢
    omega
  · have := hb k hk
    have e : allocP (GenF.Layouts.E.byteSize * c.X[k].1.2.length) = alignSize (16 * c.X[k].1.2.length) := by
      simp only [allocP, GenF.Layouts.E.byteSize]; split <;> omega
    simp only [Room, tcost, e] at hr this ⊢
    omega

/-- **`TmS` from its panics' stops** (a `JUMP` column, a form's column, the values' `dot`), the allocation stops
being a stop without room for `P` at `τ` (`tms_room`). -/
theorem tms_of {regs : Reg → Word} {m M' : MachineState} {tables : List Model.TableRust}
    {rows : List (List E × List E)} {busForms : List (List Form)} {ws cps fps : List E} {wp rp : Word}
    {lv' : List Hole} {τ' τ P : Nat} {bss : Nat → List (List Hole)} {ck : Bool}
    (hB : τ' + ((tables.zip busForms).map tcostT).sum ≤ τ + P)
    (hR : ∀ fr st r' m', r' .x10 = 2 → ¬ Room env.alloc τ P → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) :
    let c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss
    (ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
      (c.X[k].1.1.1.opcode = 4 ∧ c.X[k].1.1.2.2.length ≤ 13) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    (ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
      (∃ j, ∃ hj : j < c.X[k].1.2.length, FormFail c.X[k].1.2[j] c.X[k].1.1.2.2) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    (ck = true → ∀ k (hk : k < c.X.length) fr st r' m', r' .x10 = 2 →
      Model.dotRust c.fps (vals c k hk) = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    TmS env p L Q top regs m M' tables rows busForms ws cps fps wp rp lv' τ' ck bss := by
  intro c h1 h3 h4
  obtain ⟨hr1, hr2⟩ := tms_room (L := L) (top := top) (regs := regs) (m := m) (M' := M') (rows := rows) (ws := ws)
    (cps := cps) (fps := fps) (wp := wp) (rp := rp) (lv' := lv') (bss := bss) hB hR
  exact ⟨fun hc k hk r M fr st r' m' h2 h => h.elim (hr1 k hk r M fr st r' m' h2) (h1 hc k hk fr st r' m' h2),
    fun _ => hr2, h3, h4⟩

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tms_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tms_of

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tms_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tms_room

end Rv64mc.ProofF.Bus.TableSumcheck
