/-
  Rv64mc.Proof.Field.ESumU16B

  `E::sum` over `at.iter().map(|&i| low_weights[i as usize])` (`Bytecode::evaluate`'s inner sum, 26) never aborts
  where every index is below the weights' length (`SumSafeB`): `ESumU16T.SumSafeT` with no stopping set, under
  `SumPreB`, `ESumU16T.SumPreT` and that bound (`PosBelow`, which `Bytecode::new`'s positions give,
  `BytecodeOkB.PositionsOk`). The proof is `ESumU16T`'s, the bound carried by the loop. It does not allocate.

  ## Main definitions

  * `PosBelow`, `SumPreB`, `SumSafeB`

  ## Main results

  * `loop_ok`, `total`
-/

import Rv64mc.Proof.Field.ESumU16T

namespace Rv64mc.Proof.Field.ESumU16B

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumWinT
open Rv64mc.Proof.Field.ESumU16T (SumPreT dec_toNat half_sub ret_ok)
open Rv64mc.Gen.Verifier.Field.E.SumMapIterU16EvaluateCloH33077ef9 (Link tmpl)

/-- **The `k` `u16`s from `q` are below `lw`.** -/
def PosBelow (m : MachineState) (q : Word) (k : Nat) (lw : Word) : Prop :=
  ∀ t, t < k → (m.getHalfword (q + BitVec.ofNat 64 (2 * t))).toNat < lw.toNat

/-- The precondition with no abort: `SumPreT`, every index below the weights' length. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧
    PosBelow m (m.getMem (regs .x10)) (((m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat) / 2)
      (m.getMem (m.getMem (regs .x10 + 16#64) + 16#64))

/-- **The contract with no abort**: it returns, writing nothing. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- `PosBelow` past its first `u16`. -/
theorem PosBelow.tail {q lw : Word} {k : Nat} (h : PosBelow m q (k + 1) lw) : PosBelow m (q + 2#64) k lw :=
  fun t ht => by
    have := h (t + 1) (by omega)
    rwa [show q + BitVec.ofNat 64 (2 * (t + 1)) = q + 2#64 + BitVec.ofNat 64 (2 * t) by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega] at this

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The loop from its head with `k` `u16`s left (`x16`), the next at `x14`. -/
theorem loop_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need : Nat}
    (hpanic : Aborts env p L.panicBoundsCheck.idx need) (hk : Cont env p Q ret top rest regs m)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hst : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {ptr lw : Word} (ht : TabW env ptr lw) :
    ∀ k r M, (M = m ∧ r .x1 = ret ∧ r .x2 = top ∧ AbiRegs top regs r ∧ (r .x16).toNat = k ∧ 0 < k ∧
      (r .x14).toNat % 2 = 0 ∧ InWin env (r .x14) (2 * k) ∧ r .x12 = lw ∧ r .x15 = ptr ∧ PosBelow m (r .x14) k lw) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 22, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun k r M ⟨hM, h1, h2, ha, h16, hk0, h14a, hw, h12, h15, hpos⟩ ih => ?_
  subst hM
  have hx14 : (r .x14 + 2#64).toNat = (r .x14).toNat + 2 := toNat_add_ofNat (by unfold InWin at hw; omega)
  rv_symT hp stop [22, 44] with [hL, h1, h2, h12, h15] using [hpanic]
  · rw [h2]; omega
  · rw [h2]; omega
  · -- the bounds check: the index below the weights' length
    have h0 := hpos 0 hk0
    rw [show r .x14 + BitVec.ofNat 64 (2 * 0) = r .x14 by simp] at h0
    have := BitVec.le_def.1 hc
    rw [h12] at this
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth] at this
    have := (MachineState.getHalfword M (r .x14)).isLt
    omega
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).1.1
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).1.2
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).2.1
  · rw [h15]; exact (ht.entry hW (h12 ▸ hc)).2.2
  · have hne : (r .x16 + 18446744073709551615#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [dec_toNat (by omega)] at hne
    refine ih (k - 1) _ _ (by omega) ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · tnorm; exact h1
    · tnorm; exact h2
    · abi_ok ha
    · tnorm; rw [dec_toNat (by omega)]; omega
    · omega
    · tnorm; omega
    · unfold InWin at hw ⊢; tnorm; omega
    · tnorm; exact h12
    · tnorm; exact h15
    · tnorm; exact PosBelow.tail (by rwa [show k - 1 + 1 = k by omega])
  · exact ret_ok hp hk hst hnx (by tnorm; exact h1) (by abi_ok ha)


/-- **`E::sum` over the `u16` indices never aborts** on indices below the weights' length, with no stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need : Nat} (hpanic : Aborts env p L.panicBoundsCheck.idx need) : SumSafeB env p i need := by
  rv_autoT hp with [hL] using [hpanic]
  refine loop_ok hp hL hpanic hk hstop hpre_4 hpre_5 hpre_3 hpre_16 hpre_17 hpre_14 _ _ _
    ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_, ?_, ?_, rfl, rfl, ?_⟩
  all_goals dsimp only [Tactic.rf]
  · rw [half_sub hpre_8]
    have : (m.getMem (regs .x10)).toNat ≠ (m.getMem (regs .x10 + 8#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    omega
  · exact hpre_10
  · rw [half_sub hpre_8, show 2 * (((m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat) / 2) =
      (m.getMem (regs .x10 + 8#64)).toNat - (m.getMem (regs .x10)).toNat by omega]
    exact hpre_11.resolve_left (Ne.symm hc)
  · rw [half_sub hpre_8]; exact hpre_15

end Rv64mc.Proof.Field.ESumU16B

/-- info: 'Rv64mc.Proof.Field.ESumU16B.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumU16B.total
