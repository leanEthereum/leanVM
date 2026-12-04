/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowsNone

  **`table_sumcheck` with no table** (labels 1089 to 1091 after 1370 to 1377, `campaign/faithful/maps/
  table_sumcheck.md`): the rows' count `0` stored at the frame's `0x178`, to the zip (label 1167).

  ## Main results

  * `z1090`, `z_tail`, `zero_join`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmFree

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
/-- **Labels 1090 and 1091** with a zero count in `a1`: `0` at the frame's `0x178`, to label 1167. -/
theorem z1090 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) {r : Reg → Word}
    (h11 : r .x11 = 0#64) (h2 : r .x2 = top + 18446744073709551040#64)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x11 = 0#64 →
      Mx env Out live lv τ' top ret regs m (M.setMem (top + 18446744073709551416#64) 0#64) →
      At p i Q ret top rest 2334 r' (M.setMem (top + 18446744073709551416#64) 0#64)) :
    At p i Q ret top rest 2180 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have t440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have t176 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := toNat_neg rfl (by omega)
  have hM1 := hM.stk (v := 0#64) hx2 hlim (a := top + 18446744073709551416#64) (by omega) (by omega)
  have hR := And.intro h2 h11
  unfold At
  rv_introT hR
  rv_symTH hp stop [2334] with [hL] using []
  all_goals first
    | exact hk _ (by rw [Tactic.rf_get_x2]) (by rw [Tactic.rf_get_x11]) hM1
    | exact absurd rfl hc

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.z1090' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms z1090

set_option linter.unusedVariables false in -- `hL`, read by the executor's `with`
/-- **Labels 1089 to 1091** after the empty rows (label 1370): the count `min 0 h = 0` stored at the frame's
`0x178`, to label 1167. -/
theorem z_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) {pc : Nat}
    {r : Reg → Word} (hpc : pc = 2178 ∧ r .x22 = 0#64 ∨ pc = 2180 ∧ r .x11 = 0#64)
    (h2 : r .x2 = top + 18446744073709551040#64)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x11 = 0#64 →
      Mx env Out live lv τ' top ret regs m (M.setMem (top + 18446744073709551416#64) 0#64) →
      At p i Q ret top rest 2334 r' (M.setMem (top + 18446744073709551416#64) 0#64)) :
    At p i Q ret top rest pc r M := by
  rcases hpc with ⟨rfl, h22⟩ | ⟨rfl, h11⟩
  · have hR := And.intro h2 h22
    unfold At
    rv_introT hR
    rv_symTH hp stop [2180] with [hL] using []
    exact z1090 hp hL hroom h16 hM hx2 (by rw [Tactic.rf_get_x11]) (by rw [Tactic.rf_get_x2]) hk
  · exact z1090 hp hL hroom h16 hM hx2 h11 h2 hk

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.z_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms z_tail

/-- The memory after the empty rows: the rows' `Vec` `(0, 8, 0)` at the frame's `0x1c0` and the count `0` at
`0x178`. -/
def zM0 (top : Word) (M : MachineState) : MachineState :=
  ((((M.setMem (top + 18446744073709551488#64) 0#64).setMem (top + 18446744073709551496#64) 8#64).setMem
    (top + 18446744073709551504#64) 0#64).setMem (top + 18446744073709551416#64) 0#64)

/-- **Labels 1370 to 1377 and 1089 to 1091**, no table: the empty rows, to label 1167 with `zM0`. -/
theorem zero_join (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h13 : r .x13 = 0#64)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x11 = 0#64 →
      Mx env Out live lv τ' top ret regs m (zM0 top M) → At p i Q ret top rest 2334 r' (zM0 top M)) :
    At p i Q ret top rest 2740 r M := by
  refine rows_empty hp hL hroom h16 hM hx2 h2 fun pc r' hp1 hp2 e2 e26 e21 e11 e22 hM' => ?_
  rw [h13] at hp1 hp2 e11
  refine z_tail hp hL hroom h16 hM' hx2 ?_ e2 ?_
  · by_cases hz : r .x22 ≤ 0#64
    · exact .inl ⟨hp1 hz, by rw [e22]; exact BitVec.le_zero_iff.1 hz⟩
    · exact .inr ⟨hp2 (by bv_omega), e11⟩
  · rw [h13]; exact hk

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.zero_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_join

end Rv64mc.ProofF.Bus.TableSumcheck
