/-
  Rv64mcFaithful.ProofF.Field.KInv.Squares

  **`K::inv` from `t3` to the first loop's head**: three parts, each one executor run from a cut to the next, the
  inlined squares named at stops by `Model.kSq` (`KInvBlocks.kSquare_lo`), each `clmul` product reduced inline
  named by `Model.baseMul` (`baseMul_code`).

  * `part1`, from instruction 149 (`t3` in `s0`): three squares of `t3`, the product by `t3`, `t6` in `a1`
    (instruction 292);
  * `part2`: three squares of `t6` (instruction 421);
  * `part3`: three more, the product by `t6`, `t12` in `s1` and `a0`, the counter `12` in `a1`: the first loop's
    head (instruction 565).

  ## Main results

  * `part1`, `part2`, `part3`
-/

import Rv64mcFaithful.ProofF.Field.KInv.Defs
import Rv64mcFaithful.ProofF.Field.KInvBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Verifier.Field
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.KInv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.KInvBlocks
open Rv64mc.GenF.Verifier.Field.K.Inv (Link tmpl)

section

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
  (hL : L.WF p)
  (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
    (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
    (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
  (hn : 80 + needC ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
  {m : MachineState} (hpre_2 : regs .x2 = top) (hpre_3 : env.stackLimit.toNat + need ≤ top.toNat)
  (hpre_5 : top.toNat % 16 = 0) (hpre_6 : WindowsH env top m)
include hp hL hC hn hpre_2 hpre_3 hpre_5 hpre_6

set_option rv_sym.heap true in
/-- **From `t3` to `t6`** (instructions 149 to 292). -/
theorem part1
    (hb : ∀ v10 v12 R M, Cut env m top ret regs (t3 (regs .x10)) 0xffff#64 v10 (t6 (regs .x10)) v12 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 584, ret, top⟩ :: rest, R, M⟩) :
    ∀ v10 v11 v12 R M, Cut env m top ret regs (t3 (regs .x10)) 0xffff#64 v10 v11 v12 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩ := by
  intro v10 v11 v12 R M hI
  rv_introT hI
  rv_symTH hp stop [384]
  refine total_upd .x10 (v := Model.kSq (t3 (regs .x10)) 1) ?_ ?_
  · rv_mem
    rw [kSq_one, kSquare_lo]
    rfl
  rv_symTH hp stop [470]
  refine total_upd .x10 (v := Model.kSq (t3 (regs .x10)) 2) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 1, kSquare_lo]
    rfl
  rv_symTH hp stop [556]
  refine total_upd .x10 (v := Model.kSq (t3 (regs .x10)) 3) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 2, kSquare_lo]
    rfl
  rv_symTH hp stop [584] with [hL] using [hC]
  have f0 : FrameW _ _ _ := hI_17
  have f1 : FrameW _ _ _ := hret1_14
  refine hb _ _ _ _ ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hret1_15, ?_,
    fun a ha => ?_⟩
  · rv_mem
    rw [t6, baseMul_code]
  · rv_frameTH
    · exact fun _ h => h
    · exact stackW_sub 80 rfl (by omega)
  · rw [hret1_19, hI_19]
  · rw [hret1_18 a ha, hI_20 a ha]

omit hL hC hn hpre_2 hpre_3 hpre_5 hpre_6 in
set_option rv_sym.heap true in
/-- **Three squares of `t6`** (instructions 292 to 421). -/
theorem part2
    (hb : ∀ v12 R M, Cut env m top ret regs (t3 (regs .x10)) 0xffff#64 (Model.kSq (t6 (regs .x10)) 3)
      (t6 (regs .x10)) v12 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩) :
    ∀ v10 v12 R M, Cut env m top ret regs (t3 (regs .x10)) 0xffff#64 v10 (t6 (regs .x10)) v12 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 584, ret, top⟩ :: rest, R, M⟩ := by
  intro v10 v12 R M hI
  rv_introT hI
  rv_symTH hp stop [670]
  refine total_upd .x10 (v := Model.kSq (t6 (regs .x10)) 1) ?_ ?_
  · rv_mem
    rw [kSq_one, kSquare_lo]
    rfl
  rv_symTH hp stop [756]
  refine total_upd .x10 (v := Model.kSq (t6 (regs .x10)) 2) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 1, kSquare_lo]
    rfl
  rv_symTH hp stop [842]
  refine hb _ _ _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_17, hI_18,
    hI_19, hI_20⟩
  rv_mem
  rw [kSq_succ' _ 2, kSquare_lo]
  rfl

set_option rv_sym.heap true in
/-- **Three more squares of `t6`, the product by `t6`: `t12`**, and the first loop's head (instructions 421 to
565). -/
theorem part3
    (hb : ∀ v12 R M, Cut env m top ret regs (t3 (regs .x10)) (t12 (regs .x10)) (Model.kSq (t12 (regs .x10)) 0)
      12#64 v12 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1130, ret, top⟩ :: rest, R, M⟩) :
    ∀ v12 R M, Cut env m top ret regs (t3 (regs .x10)) 0xffff#64 (Model.kSq (t6 (regs .x10)) 3) (t6 (regs .x10))
      v12 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 842, ret, top⟩ :: rest, R, M⟩ := by
  intro v12 R M hI
  rv_introT hI
  rv_symTH hp stop [928]
  refine total_upd .x10 (v := Model.kSq (t6 (regs .x10)) 4) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 3, kSquare_lo]
    rfl
  rv_symTH hp stop [1014]
  refine total_upd .x10 (v := Model.kSq (t6 (regs .x10)) 5) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 4, kSquare_lo]
    rfl
  rv_symTH hp stop [1100]
  refine total_upd .x10 (v := Model.kSq (t6 (regs .x10)) 6) ?_ ?_
  · rv_mem
    rw [kSq_succ' _ 5, kSquare_lo]
    rfl
  rv_symTH hp stop [1130] with [hL] using [hC]
  have f0 : FrameW _ _ _ := hI_17
  have f1 : FrameW _ _ _ := hret1_14
  refine hb _ _ _ ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hret1_15, ?_,
    fun a ha => ?_⟩
  · rv_mem
    rw [t12, baseMul_code]
  · rv_mem
    rw [kSq_zero, t12, baseMul_code]
  · rv_frameTH
    · exact fun _ h => h
    · exact stackW_sub 80 rfl (by omega)
  · rw [hret1_19, hI_19]
  · rw [hret1_18 a ha, hI_20 a ha]

end

end Rv64mc.ProofF.Field.KInv
