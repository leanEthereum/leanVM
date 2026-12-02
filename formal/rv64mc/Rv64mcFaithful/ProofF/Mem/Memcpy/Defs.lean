/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Defs

  What the parts of `compiler_builtins`' `memcpy` proof against `MemcpyGH` (`Shared/Contracts/Mem.lean`) share beyond
  the copy's invariants of `Shared/Lemmas/Copy.lean`: the entry's facts with the two ranges apart (`Fx`, `CopyFx`
  and `MemcpyGH`'s apartness, which lets the copy read any source byte, `Fx.read`), the registers the body keeps
  (`Regs`: the return address and the saved registers; `memmove`'s keep `s0` too, so they differ), and the copies
  into the scratch doubleword at `top - 8` (`memmove`'s is at `top - 16`). The byte-level facts about stores and
  loads are the legacy `Proof/Runtime/CopyT.lean`'s, imported.

  ## Main definitions

  * `Fx`, `Regs`
  * the tactic `regs_ok`

  ## Main results

  * `Fx.read`, `slot_copy_from`, `slot_copy`
  * `sext_add2`: `addiw` of 2 on a small value
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.Copy
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Tmpl.CompilerBuiltins.Mem.Memcpy

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat bat_storeMem)

/-- **What the entry gives every part**: `CopyFx`, and the two ranges apart. -/
structure Fx (env : EnvH) (top dst src : Word) (n : Nat) (m : MachineState) : Prop extends
    CopyFx env top dst src n m where
  disj : dst.toNat + n ≤ src.toNat ∨ src.toNat + n ≤ dst.toNat

/-- The registers the body keeps: the return address, the stack pointer 16 below `top`, the saved registers. -/
def Regs (ret top : Word) (regs r : Reg → Word) : Prop :=
  r .x1 = ret ∧ AbiRegs (top + 0xfffffffffffffff0#64) regs r

theorem Regs.upd {ret top : Word} {regs r : Reg → Word} (h : Regs ret top regs r) {d : Reg}
    (hd : d ∈ [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29]) (v : Word) :
    Regs ret top regs (updReg r d v) := by
  obtain ⟨h1, ha⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨?_, (AbiRegs.updReg_iff (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide)).2 ha⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [updReg_apply]

/-- `Regs` through the body's writes of scratch registers. -/
scoped macro "regs_ok " h:term : tactic => `(tactic| ((repeat (apply Regs.upd _ (by decide))) <;> exact $h))

variable {env : EnvH} {top dst src : Word} {n : Nat} {m : MachineState}

/-- `addiw x, x, 2` on a small `x`. -/
theorem sext_add2 {x : Word} (h : x.toNat ≤ 4) : ((UnOp.sext .b4).eval (x + 2#64)).toNat = x.toNat + 2 := by
  have : x = BitVec.ofNat 64 x.toNat := by simp
  generalize x.toNat = c at h this
  subst this
  interval_cases c <;> decide

/-- A source byte reads as at entry while the copy runs. -/
theorem Fx.read {j a : Nat} {M : MachineState} (F : Fx env top dst src n m)
    (hI : CopyInv env top dst src n m M j) (hj : j ≤ n) (ha : src.toNat ≤ a) (hn : a < src.toNat + n) :
    bat M a = bat m a := by
  have hN := F.nums
  have hO := F.off
  have := F.disj
  exact hI.2.2 a (by omega) (by omega) (by omega)

/-- **A narrow copy into the stack slot**: `w` bytes of the source at `i` into byte `i` of the slot at `top - 8`, bytes
`lo` to `i` already copied, keeps `CopyInv` and copies bytes `lo` to `i + w`. -/
theorem slot_copy_from {X v : Word} {j lo i B : Nat} {w : Width} {M : MachineState} (F : Fx env top dst src n m)
    (hI : CopyInv env top dst src n m M j) (hj : j ≤ n)
    (hS : ∀ t, lo ≤ t → t < i → bat M (top.toNat - 8 + t) = bat m (B + t)) (hX : X.toNat = top.toNat - 8 + i)
    (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    CopyInv env top dst src n m (storeMem w M X v) j ∧
      ∀ t, lo ≤ t → t < i + w.bytes → bat (storeMem w M X v) (top.toNat - 8 + t) = bat m (B + t) := by
  have hN := F.nums
  have hO := F.off
  refine ⟨hI.slot F.toCopyFx hj (by omega) (by omega) hal, fun t ht0 ht => ?_⟩
  rw [bat_storeMem hal (by omega)]
  by_cases hti : i ≤ t
  · rw [ite_eq_left (by omega), hv _ (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega)]; exact hS t ht0 (by omega)

/-- `slot_copy_from` from the slot's first byte. -/
theorem slot_copy {X v : Word} {j i B : Nat} {w : Width} {M : MachineState} (F : Fx env top dst src n m)
    (hI : CopyInv env top dst src n m M j) (hj : j ≤ n)
    (hS : ∀ t, t < i → bat M (top.toNat - 8 + t) = bat m (B + t)) (hX : X.toNat = top.toNat - 8 + i)
    (hal : X.toNat % w.bytes = 0) (hiw : i + w.bytes ≤ 8)
    (hv : ∀ u, u < w.bytes → extractByte v u = bat m (B + i + u)) :
    CopyInv env top dst src n m (storeMem w M X v) j ∧
      ∀ t, t < i + w.bytes → bat (storeMem w M X v) (top.toNat - 8 + t) = bat m (B + t) :=
  let ⟨h1, h2⟩ := slot_copy_from (lo := 0) F hI hj (fun t _ => hS t) hX hal hiw hv
  ⟨h1, fun t => h2 t (Nat.zero_le t)⟩

end Rv64mc.ProofF.Mem.Memcpy
