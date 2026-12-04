/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Weight

  **`Bytecode::evaluate`'s weight** (labels 96 to 159): `high[k] * value` by three `clmul` calls (Karatsuba, the
  reduction inlined; `eMul_eq_halves`, `field_norm`), added to the accumulator; to the outer head (label 160) for
  `k + 1` or, after the zip's last block, to the exit (label 691).

  ## Main results

  * `weight_step`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
theorem weight_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needC : Nat} (hC : ClmulC env p L.clmul.idx needC)
    (hW : WindowsH env top M1) (hroom : env.stackLimit.toNat + 0x1d0 + needC ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (hD : Dt env top M1 bc pt c) {k : Nat} (hk : k < nZ bc pt)
    {r : Reg → Word} {M : MachineState} (hH : HW env top M1 bc pt c k hk r M)
    (hO : ∀ r' M', HO env top M1 bc pt c (k + 1) r' M' → At p i Q ret top rest 320 r' M')
    (hX : ∀ r' M', HX env top M1 bc pt c r' M' → At p i Q ret top rest 1382 r' M') :
    At p i Q ret top rest 192 r M := by
  obtain ⟨h2, ⟨a1, a2, a3⟩, ⟨w1, w2⟩, ⟨v1, v2⟩, hg, hCs, hfr⟩ := hH
  have hst := hfr.2.1
  have hWM : WindowsH env top M := hW.after hfr.2.2
  have hC' := keepAbove hC
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := id hCs
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [1382, 320] with [hL] using [hC']
  all_goals
    have hab : ∀ a : Word, top + 18446744073709551152#64 ≤ a → m3.getMem a = M.getMem a := fun a ha => by
      rw [hret3_18 a ha, hret2_18 a ha, hret1_18 a ha]
    have hK : Keep top M m3 := Keep.of_above (by omega) hab
    have hfr' : Fr env top M1 m3 := hfr.trans (Fr.callee (by omega) (fun a ha => by
      rw [hret3_14 a ha, hret2_14 a ha, hret1_14 a ha]) hret3_15 (by rw [hret3_19, hret2_19, hret1_19]))
    have hk1 : M.getMem (top + 18446744073709551216#64) + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [a3, ofNat_succ]
    have hnb := hD.nzb
    rw [hk1, c8, hD.nn] at hc
  · have hkn : k + 1 = nZ bc pt := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    refine hX _ _ ⟨rfl, ?_, ?_, hkn ▸ hg, hK.cst hCs, hfr'⟩
    · simp only [Tactic.rf_get_x14]
      rw [w1, w2, v1, v2, a1, ← hkn, accK_succ hk, limbs_add_mul, eMul_eq_halves]
      field_norm
      ac_rfl
    · simp only [Tactic.rf_get_x13]
      rw [BitVec.xor_comm (M.getMem (top + 18446744073709551200#64))]
      rw [w1, w2, v1, v2, a2, ← hkn, accK_succ hk, limbs_add_mul, eMul_eq_halves]
      field_norm
      ac_rfl
  · have hkn : k + 1 < nZ bc pt := by
      by_contra h'; exact hc (by rw [show k + 1 = nZ bc pt by omega])
    refine hO _ _ ⟨rfl, hk1, ?_, ?_, hkn, hg, hK.cst hCs, hfr'⟩
    · simp only [Tactic.rf_get_x14]
      rw [w1, w2, v1, v2, a1, accK_succ hk, limbs_add_mul, eMul_eq_halves]
      field_norm
      ac_rfl
    · simp only [Tactic.rf_get_x13]
      rw [BitVec.xor_comm (M.getMem (top + 18446744073709551200#64))]
      rw [w1, w2, v1, v2, a2, accK_succ hk, limbs_add_mul, eMul_eq_halves]
      field_norm
      ac_rfl

end Rv64mc.ProofF.Bytecode.Evaluate
