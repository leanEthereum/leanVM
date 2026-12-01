/-
  Rv64mc.Proof.WalkT.CutsB

  The cut after `verify_keccak` (60) that `S7` is proved from, with the separation `S5` ends with (`I524a`): `I541s`
  is `I541` with the column claims' count not `0` and `H5` of their buffer, in place of `S7a`'s `FreshC` (which no
  run where the claims' buffer is `verify_bus_balance`'s satisfies). And what carries `H5` along a part: `Rl`
  composes, `H5` is kept by a memory `Rl` to the current one outside the buffer (a store into the buffer, a call
  writing only the frame), and moves to a buffer allocated afresh by a memory agreeing below the old `NEXT`.

  ## Main definitions

  * `I541s`

  ## Main results

  * `Rl.of`, `Rl.trans`, `H5.keep`, `H5.reloc`
-/

import Rv64mc.Proof.WalkT.S5J

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

variable {env : Env} {top : Word} {regs : Reg → Word} {m M X : MachineState}

/-- **`I541` for `S7`**: the column claims' count (`sp + 0x3d8`) not `0`, and the separation `H5` of their buffer
    (capacity `sp + 0x3c8`, pointer `sp + 0x3d0`). -/
def I541s : Inv := fun env ret top regs m R M =>
  I541 env ret top regs m R M ∧ M.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))

/-- `Rl` from its four parts, the frame words `W5` unfolded. -/
theorem Rl.of {lo hi : Nat} (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → (b.toNat < lo ∨ hi ≤ b.toNat) → X.getMem b = M.getMem b)
    (ht : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1152) ∨
      (top.toNat - 1144 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → X.getMem b = M.getMem b) :
    Rl env top M X lo hi :=
  ⟨hn, hk, ht, hw⟩

/-- **`Rl` composes.** -/
theorem Rl.trans {Y : MachineState} {lo hi : Nat} (h1 : Rl env top M X lo hi) (h2 : Rl env top X Y lo hi) :
    Rl env top M Y lo hi := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  exact ⟨Nat.le_trans a1 a2, fun b hb ho => (b2 b (by omega) ho).trans (b1 b hb ho),
    fun b hb => (c2 b hb).trans (c1 b hb), fun b hb => (d2 b hb).trans (d1 b hb)⟩

/-- **`H5` kept** by a memory `Rl` to the current one outside the buffer. -/
theorem H5.keep {c q : Word} (h : H5 env top regs m M c q)
    (hr : Rl env top M X q.toNat (q.toNat + 48 * c.toNat)) : H5 env top regs m X c q :=
  ⟨h.1, fun Y hY => h.2 Y (hr.trans hY)⟩

/-- **`H5` of a buffer allocated afresh** (at or above `NEXT`), at a memory agreeing with the current one below its
    `NEXT`, at and above `top` and on the words `W5`, `NEXT` no lower. -/
theorem H5.reloc {c q c' q' : Word} (h : H5 env top regs m M c q) (hm : (env.next m).toNat ≤ (env.next M).toNat)
    (hq : (env.next M).toNat ≤ q'.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (ht : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, W5 top b → X.getMem b = M.getMem b) : H5 env top regs m X c' q' := by
  refine ⟨.inr (by omega), fun Y hY => h.2 Y ?_⟩
  obtain ⟨a2, b2, c2, d2⟩ := hY
  exact ⟨by omega, fun b hb _ => (b2 b (by omega) (.inl (by omega))).trans (hk b hb),
    fun b hb => (c2 b hb).trans (ht b hb), fun b hb => (d2 b hb).trans (hw b hb)⟩

end Rv64mc.Proof.WalkT
