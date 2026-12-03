/-
  Rv64mcFaithful.ProofF.Field.KInv.Tail

  **`K::inv` from `t60` squared once to the return** (instructions 791 to 947): two more squares, the product by
  `t3`: `t63`, its square: `Model.kInv`, the epilogue restoring the saved registers from the prologue's words.

  ## Main results

  * `tail`
-/

import Rv64mcFaithful.ProofF.Field.KInv.Defs
import Rv64mcFaithful.ProofF.Field.KInvBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Verifier.Field
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.KInv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.KInvBlocks
open Rv64mc.GenF.Verifier.Field.K.Inv (Link tmpl)

set_option rv_sym.heap true in
/-- **The tail**: from `t60` squared once to the return with `Model.kInv`. -/
theorem tail {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 80 + needC ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hpre_2 : regs .x2 = top) (hpre_3 : env.stackLimit.toNat + need ≤ top.toNat)
    (hpre_5 : top.toNat % 16 = 0) (hpre_6 : WindowsH env top m)
    (hk : ∀ r' m', HoldsTH.post env KInv.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top
      regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    ∀ v9 v11 v12 R M, Cut env m top ret regs (t3 (regs .x10)) v9 (Model.kSq (t60 (regs .x10)) 1) v11 v12 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1582, ret, top⟩ :: rest, R, M⟩ := by
  intro v9 v11 v12 R M hI
  rv_introT hI
  rv_symTH hp stop [1670]
  refine total_upd .x10 (v := Model.kSq (t60 (regs .x10)) 2) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 1, kSquare_hi]
    rfl
  rv_symTH hp stop [1758]
  refine total_upd .x10 (v := Model.kSq (t60 (regs .x10)) 3) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 2, kSquare_hi]
    rfl
  rv_symTH hp stop [1786] with [hL] using [hC]
  refine total_upd .x10 (v := t63 (regs .x10)) ?_ ?_
  · rv_mem
    rw [t63, baseMul_code]
  have f0 : FrameW _ _ _ := hI_17
  have f1 : FrameW _ _ _ := hret1_14
  rv_symTH hp with [hL] using [hC]
  · show FrameW _ _ _
    rv_frameTH
    · rw [hpre_2]; exact fun _ h => h
    · rw [hpre_2]; exact stackW_sub 80 rfl (by omega)
  · rw [kInv_eq_t63, kSq_one, kSquare_hi]
    rfl

end Rv64mc.ProofF.Field.KInv
