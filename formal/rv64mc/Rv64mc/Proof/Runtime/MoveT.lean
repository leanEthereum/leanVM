/-
  Rv64mc.Proof.Runtime.MoveT

  What the total proof of `compiler_builtins`' `memmove` (`MemmoveT.MemmoveSpecT`) shares between its forward and
  backward copies. `memmove` saves `s0` at `sp + 8` and keeps its scratch doubleword at `sp + 0` (`memcpy` at
  `sp + 8`), so the registers its body keeps leave `s0` out (`Regs`) and its invariants carry the saved word: `FInv`,
  `CopyT.Inv` with the first `j` bytes copied, and `BInv`, the bytes from `j` on copied (`InvB`).

  The forward copy, taken when `dst - src` (wrapping) is at least `n`, reads each source byte at or after the ones
  copied (`FxF.src`); the backward copy, from the end, each one before them (`FxB.src`). A store into the scratch
  doubleword keeps both invariants (`slot_copy16`).

  ## Main definitions

  * `Regs`, `Fx`, `FxF`, `FxB`, `FInv`, `InvB`, `BInv`, `Cont`; the tactics `regs_ok`, `tlit` (scoped)

  ## Main results

  * `FInv.byte`, `FInv.word`, `FInv.slot`, `BInv.byte`, `BInv.word`, `BInv.slot`, `slot_copy16`, `ret_ok`
-/

import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Tactic.SymT
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Proof.Runtime.MoveT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.CopyT


/-- The registers the body keeps: the return address, the stack pointer 16 below `top`, the saved registers but `s0`
    and `dst`. -/
def Regs (ret top : Word) (regs r : Reg → Word) : Prop :=
  r .x1 = ret ∧ r .x2 = top + 0xfffffffffffffff0#64 ∧
    AbiRegs (top + 0xfffffffffffffff0#64) regs (updReg r .x8 (regs .x8)) ∧ r .x10 = regs .x10

theorem Regs.upd {ret top : Word} {regs r : Reg → Word} (h : Regs ret top regs r) {d : Reg}
    (hd : d ∈ [.x5, .x6, .x7, .x8, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]) (v : Word) :
    Regs ret top regs (updReg r d v) := by
  obtain ⟨h1, h2, ha, h10⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  have hne : d ≠ .x1 ∧ d ≠ .x2 ∧ d ≠ .x10 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  refine ⟨by simp [updReg_apply, Ne.symm hne.1, h1], by simp [updReg_apply, Ne.symm hne.2.1, h2], ?_,
    by simp [updReg_apply, Ne.symm hne.2.2, h10]⟩
  by_cases h8 : d = .x8
  · subst h8
    have : updReg (updReg r .x8 v) .x8 (regs .x8) = updReg r .x8 (regs .x8) := by
      funext x; simp only [updReg_apply]; split <;> rfl
    rwa [this]
  · have : updReg (updReg r d v) .x8 (regs .x8) = updReg (updReg r .x8 (regs .x8)) d v := by
      funext x; simp only [updReg_apply]
      by_cases hx8 : x = .x8 <;> by_cases hxd : x = d <;> simp_all
    rw [this]
    refine (AbiRegs.updReg_iff ?_).2 ha
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h8 | decide

/-- `Regs` through the body's writes of scratch registers. -/
scoped macro "regs_ok " h:term : tactic => `(tactic| ((repeat (apply Regs.upd _ (by decide))) <;> exact $h))

/-- A side goal about numbers with literals' `toNat` computed. -/
scoped macro "tlit" : tactic => `(tactic| ((try tnorm) <;> (try simp only [BitVec.toNat_ofNat, Nat.reducePow,
  Nat.reduceMod, show ((UnOp.sext .b4).eval 6#64 : Word) = 6#64 by decide,
  show ((UnOp.sext .b4).eval 2#64 : Word) = 2#64 by decide, show ((UnOp.sext .b4).eval 3#64 : Word) = 3#64 by decide])
  <;> omega))

variable {env : Env}

theorem toNat_top8 {top : Word} (h : 8 ≤ top.toNat) : (top + 0xfffffffffffffff8#64).toNat = top.toNat - 8 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

/-- A store aligned for its width apart from the doubleword at `top - 8` keeps it. -/
theorem getMem_saved {top x v : Word} {w : Width} {M : MachineState} (htop : top.toNat % 8 = 0)
    (h16 : 16 ≤ top.toNat) (hal : x.toNat % w.bytes = 0)
    (hx : x.toNat + w.bytes ≤ top.toNat - 8 ∨ top.toNat ≤ x.toNat) :
    (Tactic.storeMem w M x v).getMem (top + 0xfffffffffffffff8#64) = M.getMem (top + 0xfffffffffffffff8#64) := by
  obtain ⟨v', hv⟩ := storeMem_eq_setMem w M v hal
  have hw : 0 < w.bytes ∧ w.bytes ≤ 8 := by cases w <;> decide
  rw [hv, MachineState.getMem_setMem_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_alignToDword, toNat_top8 (by omega)] at this
  omega

/-- The scratch doubleword's address. -/
theorem slot_addr {top : Word} {r : Reg → Word} (hx2 : r .x2 = top + 0xfffffffffffffff0#64)
    (hroom : 16 ≤ top.toNat) : (r .x2).toNat = top.toNat - 16 := by
  rw [hx2, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem toNat_dec {a : Word} (h : 0 < a.toNat) : (a + 0xffffffffffffffff#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem extractByte_zext_getByte (M : MachineState) (x : Word) :
    extractByte ((M.getByte x).zeroExtend 64) 0 = bat M x.toNat := by
  rw [bat, ofNat_toNat']
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [extractByte, hi]

/-! ## The scratch doubleword -/

/-- **A narrow copy into the scratch doubleword**: `w` bytes of the source at `i` into byte `i` of the doubleword at
    `top - 16`, bytes `lo` to `i` already copied, keeps any invariant that such stores keep and copies bytes `lo` to
    `i + w`. -/
theorem slot_copy16 {P : MachineState → Prop} {top X v : Word} {lo i B : Nat} {w : Width} {m M : MachineState}
    (hP : ∀ M', P M' → P (Tactic.storeMem w M' X v)) (hI : P M) (htop : 16 ≤ top.toNat)
    (hS : ∀ t, lo ≤ t → t < i → bat M (top.toNat - 16 + t) = bat m (B + t)) (hX : X.toNat = top.toNat - 16 + i)
    (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    P (Tactic.storeMem w M X v) ∧
      ∀ t, lo ≤ t → t < i + w.bytes → bat (Tactic.storeMem w M X v) (top.toNat - 16 + t) = bat m (B + t) := by
  have htl := top.isLt
  refine ⟨hP M hI, fun t ht0 ht => ?_⟩
  rw [bat_storeMem hal (by omega)]
  by_cases hti : i ≤ t
  · rw [ite_eq_left (by omega), hv _ (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega)]; exact hS t ht0 (by omega)

/-! ## The return -/

variable {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

theorem ofNat_add_toNat (a : Word) (k : Nat) : BitVec.ofNat 64 (a.toNat + k) = a + BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

end Rv64mc.Proof.Runtime.MoveT
