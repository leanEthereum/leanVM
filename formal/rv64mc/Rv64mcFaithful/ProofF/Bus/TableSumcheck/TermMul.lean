/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermMul

  **`table_sumcheck`'s terminal step's product** (labels 1337 to 1357): the sum `s` of the table's two `dot`s (the
  forms' in `(a0, a1)`, the constraints' in `(s11, s2)`) times the weight `w` (`(s9, s10)`), three `clmul`s
  (Karatsuba's); then to the reduction (label 1191) when the forms' values own no buffer, else to their free.

  ## Main results

  * `tm_mul`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermRed
import Rv64mcFaithful.ProofF.Field.Clmul

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 20000 in -- one executor stretch over three calls
set_option rv_sym.heap true in
/-- **The product's three `clmul`s** (labels 1337 to 1357): `s = f + c` (the `dot`s), the halves of `w * s`'s
Karatsuba products in `s6`, `s11`, `s2`, `s5`, `s9`, `s10`; the frame above `sp` kept. -/
theorem tm_mul (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needC : Nat} (hC : ClmulC env p L.clmul.idx needC)
    {M : MachineState} (hW : WindowsH env top M) (hroom : env.stackLimit.toNat + 0x240 + needC ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hst : env.Static M) {w f c : Model.Limbs} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h10 : r .x10 = f.1) (h11 : r .x11 = f.2)
    (h27 : r .x27 = c.1) (h18 : r .x18 = c.2) (h25 : r .x25 = w.1) (h26 : r .x26 = w.2)
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      r' .x22 = lo128 (Model.clmul w.1 (f.1 ^^^ c.1)) → r' .x27 = hi128 (Model.clmul w.1 (f.1 ^^^ c.1)) →
      r' .x18 = lo128 (Model.clmul w.2 (f.2 ^^^ c.2)) → r' .x21 = hi128 (Model.clmul w.2 (f.2 ^^^ c.2)) →
      r' .x25 = lo128 (Model.clmul (w.2 ^^^ w.1) ((f.2 ^^^ c.2) ^^^ (f.1 ^^^ c.1))) →
      r' .x26 = hi128 (Model.clmul (w.2 ^^^ w.1) ((f.2 ^^^ c.2) ^^^ (f.1 ^^^ c.1))) →
      r' .x24 = r .x24 → r' .x9 = r .x9 → r' .x19 = r .x19 → r' .x20 = r .x20 →
      (∀ a : Word, top + 18446744073709551040#64 ≤ a → M'.getMem a = M.getMem a) →
      FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (top + 18446744073709551040#64).toNat) M M' →
      env.Static M' → M'.code = M.code →
      (r .x9 = 0#64 → At p i Q ret top rest 2382 r' M') ∧ (r .x9 ≠ 0#64 → At p i Q ret top rest 2716 r' M')) :
    At p i Q ret top rest 2674 r M := by
  have hC' := keepAbove hC
  have hR := And.intro h2 (And.intro h10 (And.intro h11 (And.intro h27 (And.intro h18 (And.intro h25 h26)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [2382, 2716] with [hL] using [hC']
  all_goals
    have hfr : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (top + 18446744073709551040#64).toNat)
        M m3 := by
      have f1 : FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) M m1 := hret1_14
      have f2 : FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) m1 m2 := hret2_14
      have f3 : FrameW (StackW env (top + 18446744073709551040#64) fun _ => False) m2 m3 := hret3_14
      exact ((f1.trans f2 fun _ h => h).trans f3 fun _ h => h).mono fun a h => h.elim id False.elim
    have hab : ∀ a : Word, top + 18446744073709551040#64 ≤ a → m3.getMem a = M.getMem a := fun a ha => by
      rw [hret3_18 a ha, hret2_18 a ha, hret1_18 a ha]
    have hcd : m3.code = M.code := by rw [hret3_19, hret2_19, hret1_19]
  · refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hab hfr hret3_15 hcd).1 hc
    all_goals rfl
  · refine (hk _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hab hfr hret3_15 hcd).2 hc
    all_goals rfl

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.TableSumcheck.tm_mul

end Rv64mc.ProofF.Bus.TableSumcheck
