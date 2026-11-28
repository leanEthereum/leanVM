/-
  Rv64mc.Proof.Runtime.DropVecs

  The drop glue of `Vec<Vec<Form>>`, `Vec<BusBlock>` and `Vec<Table>` meets `DropSpec`: called with a vector's
  elements (`a0` its buffer, `a1` its length), each walks them, `stride` bytes apart, calling the drops of the vectors
  they hold (which `DropSpec` lets take any arguments), and writes only its own frame. The loop runs from `x8` to
  `x9 = x8 + stride * len`, wrapping, so it ends after `len` passes whatever `len` is: its measure is the passes left,
  `x9 = x8 + stride * (k + 1)` (`LoopInv`), and no precondition is needed.

  ## Main definitions

  * `LoopInv`

  ## Main results

  * `vecVecForm_ok`, `vecBusBlock_ok`, `vecTable_ok`
-/

import Rv64mc.Spec.Runtime.Drop
import Rv64mc.Proof.Runtime.CopyP
import Rv64mc.Gen.Tmpl.Core.Ptr.DropGlueVecVecForm
import Rv64mc.Gen.Tmpl.Core.Ptr.DropGlueVecBusBlock
import Rv64mc.Gen.Tmpl.Core.Ptr.DropGlueVecTable
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Runtime.DropVecs

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.CopyP
open Rv64mc.Gen

/-- The loop's head with `k + 1` passes left, `stride` bytes each: the registers and the frame's slots as the
    prologue left them. -/
def LoopInv (env : Env) (stride : Nat) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x9 = R .x8 + BitVec.ofNat 64 (stride * (k + 1)) ∧ R .x2 = top + 0xffffffffffffffe0#64 ∧
    R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x20 = regs .x20 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧
    R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    env.Frame top Tactic.F m M ∧
    ∀ a, top + 0xffffffffffffffe0#64 ≤ a → M.getMem a =
      (((m.setMem (top + 0xfffffffffffffff8#64) ret).setMem (top + 0xfffffffffffffff0#64) (regs .x8)).setMem
        (top + 0xffffffffffffffe8#64) (regs .x9)).getMem a

/-- The loop's measure through a pass: `k + 1` passes of `stride` left from `x`, `k` from `x + stride`. -/
theorem step_eq {x : Word} {stride k : Nat} (hk : k ≠ 0) :
    x + BitVec.ofNat 64 (stride * (k + 1)) = x + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * (k - 1 + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [show k - 1 + 1 = k by omega]
  congr 1
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The prologue's end of the walk: `n << a + n << b`, `n` passes of `2 ^ a + 2 ^ b` bytes. -/
theorem start_eq {n : Word} (a b : Nat) {stride : Nat} (hs : stride = 2 ^ a + 2 ^ b) (hn : n.toNat ≠ 0) :
    n <<< a + n <<< b = BitVec.ofNat 64 (stride * (n.toNat - 1 + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hs]
  rw [show n.toNat - 1 + 1 = n.toNat by omega, Nat.add_mul, Nat.mul_comm (2 ^ a), Nat.mul_comm (2 ^ b)]
  omega

set_option rv_sym.heap true in
/-- **The drop glue of `Vec<Vec<Form>>` meets `DropSpec`**, 24-byte elements, with 32 bytes of stack beyond the inner
    drop's. -/
theorem vecVecForm_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Core.Ptr.DropGlueVecVecForm.Link)
    (hp : p[i]? = some (Core.Ptr.DropGlueVecVecForm.tmpl L)) (hL : L.WF p) {need nd : Nat} (hn : 32 + nd ≤ need)
    (hd : DropSpec env p L.dropGlueVecForm.idx nd) : DropSpec env p i need := by
  rv_auto hp with [hL] using [hd]
  have hl := env.layout
  have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  refine SafeN.loop (I := rvIsa) (LoopInv env 24 ret top regs m) ?_ ((regs .x11).toNat - 1) _ _ ?_
  · intro k R M hI ih
    obtain ⟨h9, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := id hI
    rv_intro hI
    rv_sym hp stop [20, 40] with [hL] using [hd]
    · have hk0 : k ≠ 0 := fun h0 => hc (by subst h0; rfl)
      refine ih (k - 1) _ _ (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Tactic.rf]
        exact step_eq (by omega)
      all_goals try simp only [Tactic.rf]
      all_goals rv_close
    · rv_sym hp with [hL] using [hd]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      rw [start_eq 4 3 (stride := 24) (by decide) hn0]
    all_goals try simp only [Tactic.rf]
    all_goals rv_close

set_option rv_sym.heap true in
/-- **The drop glue of `Vec<BusBlock>` meets `DropSpec`**, 48-byte elements, with 32 bytes of stack beyond the inner
    drop's. -/
theorem vecBusBlock_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Core.Ptr.DropGlueVecBusBlock.Link)
    (hp : p[i]? = some (Core.Ptr.DropGlueVecBusBlock.tmpl L)) (hL : L.WF p) {need nd : Nat} (hn : 32 + nd ≤ need)
    (hd : DropSpec env p L.dropGlueVecForm.idx nd) : DropSpec env p i need := by
  rv_auto hp with [hL] using [hd]
  have hl := env.layout
  have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  refine SafeN.loop (I := rvIsa) (LoopInv env 48 ret top regs m) ?_ ((regs .x11).toNat - 1) _ _ ?_
  · intro k R M hI ih
    obtain ⟨h9, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := id hI
    rv_intro hI
    rv_sym hp stop [20, 40] with [hL] using [hd]
    · have hk0 : k ≠ 0 := fun h0 => hc (by subst h0; rfl)
      refine ih (k - 1) _ _ (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Tactic.rf]
        exact step_eq (by omega)
      all_goals try simp only [Tactic.rf]
      all_goals rv_close
    · rv_sym hp with [hL] using [hd]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      rw [start_eq 5 4 (stride := 48) (by decide) hn0]
    all_goals try simp only [Tactic.rf]
    all_goals rv_close

set_option rv_sym.heap true in
/-- **The drop glue of `Vec<Table>` meets `DropSpec`**, 80-byte elements, with 32 bytes of stack beyond the inner
    drops'. -/
theorem vecTable_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Core.Ptr.DropGlueVecTable.Link)
    (hp : p[i]? = some (Core.Ptr.DropGlueVecTable.tmpl L)) (hL : L.WF p) {need nd : Nat} (hn : 32 + nd ≤ need)
    (hd : DropSpec env p L.dropGlueVecVecForm.idx nd) : DropSpec env p i need := by
  rv_auto hp with [hL] using [hd]
  have hl := env.layout
  have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
  refine SafeN.loop (I := rvIsa) (LoopInv env 80 ret top regs m) ?_ ((regs .x11).toNat - 1) _ _ ?_
  · intro k R M hI ih
    obtain ⟨h9, -, -, -, -, -, -, -, -, -, -, -, hF, -⟩ := id hI
    rv_intro hI
    rv_sym hp stop [20, 48] with [hL] using [hd]
    · have hk0 : k ≠ 0 := fun h0 => hc (by subst h0; rfl)
      refine ih (k - 1) _ _ (by omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Tactic.rf]
        exact step_eq (by omega)
      all_goals try simp only [Tactic.rf]
      all_goals rv_close
    · rv_sym hp with [hL] using [hd]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      rw [start_eq 6 4 (stride := 80) (by decide) hn0]
    all_goals try simp only [Tactic.rf]
    all_goals rv_close

end Rv64mc.Proof.Runtime.DropVecs

/-- info: 'Rv64mc.Proof.Runtime.DropVecs.vecTable_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.DropVecs.vecTable_ok

/-- info: 'Rv64mc.Proof.Runtime.DropVecs.vecVecForm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.DropVecs.vecVecForm_ok

/-- info: 'Rv64mc.Proof.Runtime.DropVecs.vecBusBlock_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.DropVecs.vecBusBlock_ok
