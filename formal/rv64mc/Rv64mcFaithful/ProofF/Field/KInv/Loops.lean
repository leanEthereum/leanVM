/-
  Rv64mcFaithful.ProofF.Field.KInv.Loops

  **`K::inv`'s three square loops**, each by `Total.loop` with the squares left (the counter, decremented by
  `addiw`: `dec_eq`, `dec_zero`) as the measure; the invariant names `a0` as `Model.kSq` of the chain's value after
  the squares done (`KInvBlocks.kSq_succ'`, `kSquare_hi`). Each exit multiplies by `clmul` and reduces inline
  (`baseMul_code`) and sets up the next loop's head.

  * `loop1` (instructions 565 to 626): `t12` squared twelve times, `t24`;
  * `loop2` (627 to 686): `t24` squared twenty-four times, `t48`;
  * `loop3` (687 to 790): `t48` squared twelve times, `t60`, and its first square.

  ## Main definitions

  * `Loop1`, `Loop2`, `Loop3`: the heads' invariants

  ## Main results

  * `loop1`, `loop2`, `loop3`
-/

import Rv64mcFaithful.ProofF.Field.KInv.Defs
import Rv64mcFaithful.ProofF.Field.KInvBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Verifier.Field
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.KInv

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.KInvBlocks
open Rv64mc.GenF.Verifier.Field.K.Inv (Link tmpl)

/-- The first loop's head with `k` squares left: `t12` squared `j` times in `a0`, the counter `k` in `a1`. -/
def Loop1 (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j v12, j + k = 12 ∧ 0 < k ∧
    Cut env m top ret regs (t3 (regs .x10)) (t12 (regs .x10)) (Model.kSq (t12 (regs .x10)) j) (BitVec.ofNat 64 k)
      v12 R M

/-- The second loop's head with `k` squares left: `t24` squared `j` times in `a0`, `t24` in `a1`, the counter `k`
in `a2`. -/
def Loop2 (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j, j + k = 24 ∧ 0 < k ∧
    Cut env m top ret regs (t3 (regs .x10)) (t12 (regs .x10)) (Model.kSq (t24 (regs .x10)) j) (t24 (regs .x10))
      (BitVec.ofNat 64 k) R M

/-- The third loop's head with `k` squares left: `t48` squared `j` times in `a0`, the counter `k` in `a1`. -/
def Loop3 (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j v12, j + k = 12 ∧ 0 < k ∧
    Cut env m top ret regs (t3 (regs .x10)) (t12 (regs .x10)) (Model.kSq (t48 (regs .x10)) j) (BitVec.ofNat 64 k)
      v12 R M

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
/-- **The first loop**: `t12` squared twelve times, the product by `t12`: `t24`, and the second loop's head. -/
theorem loop1
    (hb : ∀ R M, Cut env m top ret regs (t3 (regs .x10)) (t12 (regs .x10)) (Model.kSq (t24 (regs .x10)) 0)
      (t24 (regs .x10)) 24#64 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1254, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, Loop1 env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1130, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (Loop1 env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨j, v12, hjk, hk0, hI⟩ := hI
  rv_introT hI
  rv_symTH hp stop [1220]
  refine total_upd .x10 (v := Model.kSq (t12 (regs .x10)) (j + 1)) ?_ ?_
  · rv_mem
    rw [kSq_succ', kSquare_hi]
    rfl
  rv_symTH hp stop [1254] with [hL] using [hC]
  · -- the back edge
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h | h
      · exact h
      · exact absurd ((dec_zero hk0 (by omega)).2 (by omega)) hc
    have e0 : k - 1 < k := by omega
    have e1 : j + 1 + (k - 1) = 12 := by omega
    have e2 : 0 < k - 1 := by omega
    refine ih (k - 1) _ _ e0 ⟨j + 1, _, e1, e2, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, hI_17, hI_18, hI_19, hI_20⟩
    · rv_mem
      rfl
    · rv_mem
      exact dec_eq hk0 (by omega)
  · -- the exit: `t24`
    obtain rfl := (dec_zero hk0 (by omega)).1 hc
    obtain rfl : j = 11 := by omega
    have f0 : FrameW _ _ _ := hI_17
    have f1 : FrameW _ _ _ := hret1_14
    refine hb _ _ ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hret1_15, ?_,
      fun a ha => ?_⟩
    · rv_mem
      rw [kSq_zero, t24, baseMul_code]
    · rv_mem
      rw [t24, baseMul_code]
    · rv_frameTH
      · exact fun _ h => h
      · exact stackW_sub 80 rfl (by omega)
    · rw [hret1_19, hI_19]
    · rw [hret1_18 a ha, hI_20 a ha]

set_option rv_sym.heap true in
/-- **The second loop**: `t24` squared twenty-four times, the product by `t24`: `t48`, and the third loop's head. -/
theorem loop2
    (hb : ∀ v12 R M, Cut env m top ret regs (t3 (regs .x10)) (t12 (regs .x10)) (Model.kSq (t48 (regs .x10)) 0)
      12#64 v12 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, Loop2 env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1254, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (Loop2 env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨j, hjk, hk0, hI⟩ := hI
  rv_introT hI
  rv_symTH hp stop [1344]
  refine total_upd .x10 (v := Model.kSq (t24 (regs .x10)) (j + 1)) ?_ ?_
  · rv_mem
    rw [kSq_succ', kSquare_hi]
    rfl
  rv_symTH hp stop [1374] with [hL] using [hC]
  · -- the back edge
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h | h
      · exact h
      · exact absurd ((dec_zero hk0 (by omega)).2 (by omega)) hc
    have e0 : k - 1 < k := by omega
    have e1 : j + 1 + (k - 1) = 24 := by omega
    have e2 : 0 < k - 1 := by omega
    refine ih (k - 1) _ _ e0 ⟨j + 1, e1, e2, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, hI_17, hI_18, hI_19, hI_20⟩
    · rv_mem
      rfl
    · rv_mem
      exact dec_eq hk0 (by omega)
  · -- the exit: `t48`
    obtain rfl := (dec_zero hk0 (by omega)).1 hc
    obtain rfl : j = 23 := by omega
    have f0 : FrameW _ _ _ := hI_17
    have f1 : FrameW _ _ _ := hret1_14
    refine hb _ _ _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hret1_15, ?_,
      fun a ha => ?_⟩
    · rv_mem
      rw [kSq_zero, t48, baseMul_code]
    · rv_frameTH
      · exact fun _ h => h
      · exact stackW_sub 80 rfl (by omega)
    · rw [hret1_19, hI_19]
    · rw [hret1_18 a ha, hI_20 a ha]

set_option rv_sym.heap true in
/-- **The third loop**: `t48` squared twelve times, the product by `t12`: `t60`, and its first square
(instruction 791). -/
theorem loop3
    (hb : ∀ v9 v11 v12 R M, Cut env m top ret regs (t3 (regs .x10)) v9 (Model.kSq (t60 (regs .x10)) 1) v11 v12 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1582, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, Loop3 env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (Loop3 env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨j, v12, hjk, hk0, hI⟩ := hI
  rv_introT hI
  rv_symTH hp stop [1464]
  refine total_upd .x10 (v := Model.kSq (t48 (regs .x10)) (j + 1)) ?_ ?_
  · rv_mem
    rw [kSq_succ', kSquare_hi]
    rfl
  rv_symTH hp stop [1494] with [hL] using [hC]
  · -- the back edge
    have hk1 : 1 < k := by
      rcases Nat.lt_or_ge 1 k with h | h
      · exact h
      · exact absurd ((dec_zero hk0 (by omega)).2 (by omega)) hc
    have e0 : k - 1 < k := by omega
    have e1 : j + 1 + (k - 1) = 12 := by omega
    have e2 : 0 < k - 1 := by omega
    refine ih (k - 1) _ _ e0 ⟨j + 1, _, e1, e2, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, hI_17, hI_18, hI_19, hI_20⟩
    · rv_mem
      rfl
    · rv_mem
      exact dec_eq hk0 (by omega)
  · -- the exit: `t60`, then its square
    obtain rfl := (dec_zero hk0 (by omega)).1 hc
    obtain rfl : j = 11 := by omega
    have f0 : FrameW _ _ _ := hI_17
    have f1 : FrameW _ _ _ := hret1_14
    have k1 := hret1_18
    have c1 := hret1_19
    refine total_upd .x10 (v := t60 (regs .x10)) ?_ ?_
    · rv_mem
      rw [t60, baseMul_code]
    rv_symTH hp stop [1582]
    refine hb _ _ _ _ _ ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hret1_15,
      ?_, fun a ha => ?_⟩
    · rv_mem
      rw [kSq_one, kSquare_hi]
      rfl
    · rv_frameTH
      · exact fun _ h => h
      · exact stackW_sub 80 rfl (by omega)
    · rw [c1, hI_19]
    · rw [k1 a ha, hI_20 a ha]

end

end Rv64mc.ProofF.Field.KInv
