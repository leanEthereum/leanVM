/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermRed

  **`table_sumcheck`'s terminal step's reduction** (labels 1191 to 1234, no call): from the three `clmul`s of the
  weight `w` by the sum `s` of the table's two `dot`s (Karatsuba's, the middle product on `w.2 ^ w.1`,
  `s.2 ^ s.1`), `Model.eMul w s` reduced and added to the terminal `t` (the frame's `0x188`, `0x190`); the table
  index raised; to the next table's head (label 1235) or, after the last, to the comparison (label 1408).

  ## Main results

  * `tm_red`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 60000 in -- one executor stretch and the reduction's normal form
set_option rv_sym.heap true in
/-- **The reduction** (labels 1191 to 1234): `t + w * s` in `(a6, a5)`; table `k + 1` next, or the last done. -/
theorem tm_red (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {w s t : Model.Limbs} {k z : Nat} (hz : z < 2 ^ 64) (hk : k < z)
    {cur a30 : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (h22 : r .x22 = lo128 (Model.clmul w.1 s.1)) (h27 : r .x27 = hi128 (Model.clmul w.1 s.1))
    (h18 : r .x18 = lo128 (Model.clmul w.2 s.2)) (h21 : r .x21 = hi128 (Model.clmul w.2 s.2))
    (h25 : r .x25 = lo128 (Model.clmul (w.2 ^^^ w.1) (s.2 ^^^ s.1)))
    (h26 : r .x26 = hi128 (Model.clmul (w.2 ^^^ w.1) (s.2 ^^^ s.1))) (h24 : r .x24 = BitVec.ofNat 64 k)
    (m188 : M.getMem (top + 18446744073709551432#64) = t.1) (m190 : M.getMem (top + 18446744073709551440#64) = t.2)
    (m180 : M.getMem (top + 18446744073709551424#64) = cur) (m30 : M.getMem (top + 18446744073709551088#64) = a30)
    (m160 : M.getMem (top + 18446744073709551392#64) = BitVec.ofNat 64 z)
    (hk' : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x24 = BitVec.ofNat 64 (k + 1) →
      r' .x16 = t.1 ^^^ (Model.eMul w s).1 → r' .x15 = t.2 ^^^ (Model.eMul w s).2 → r' .x10 = cur →
      r' .x21 = a30 → (k + 1 < z → At p i Q ret top rest 2470 r' M) ∧ (k + 1 = z → At p i Q ret top rest 2816 r' M)) :
    At p i Q ret top rest 2382 r M := by
  have hR := And.intro h2 (And.intro h22 (And.intro h27 (And.intro h18 (And.intro h21 (And.intro h25
    (And.intro h26 h24))))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2470, 2816]
  all_goals rw [m160] at hc
  · refine (hk' _ ?_ ?_ ?_ ?_ ?_ ?_).2 ?_
    · rfl
    · rw [Tactic.rf_get_x24]; bv_omega
    · rw [Tactic.rf_get_x16, m188, eMul_eq_halves']; field_norm; ac_rfl
    · rw [Tactic.rf_get_x15, m190, eMul_eq_halves']; field_norm; ac_rfl
    · rw [Tactic.rf_get_x10, m180]
    · rw [Tactic.rf_get_x21, m30]
    · have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
  · refine (hk' _ ?_ ?_ ?_ ?_ ?_ ?_).1 ?_
    · rfl
    · rw [Tactic.rf_get_x24]; bv_omega
    · rw [Tactic.rf_get_x16, m188, eMul_eq_halves']; field_norm; ac_rfl
    · rw [Tactic.rf_get_x15, m190, eMul_eq_halves']; field_norm; ac_rfl
    · rw [Tactic.rf_get_x10, m180]
    · rw [Tactic.rf_get_x21, m30]
    · rcases Nat.lt_or_ge (k + 1) z with h | h
      · exact h
      · exfalso; apply hc; rw [show z = k + 1 by omega]; bv_omega

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.tm_red

end Rv64mc.ProofF.Bus.TableSumcheck
