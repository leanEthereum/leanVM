/-
  Rv64mcFaithful.ProofF.Mem.Memmove

  **`compiler_builtins`' `memmove` meets `MemmoveGH`** (`Mem/Defs.lean`) on any program holding its template: it
  saves `s0` in its 16-byte frame, then copies forward when `dst - src` (wrapping) is at least `n` (`Memmove/Fwd.lean`'s
  `fwd_ok`) and backward otherwise (`Memmove/Bwd.lean`'s `bwd_ok`), and returns with `[dst, dst + n)` holding what
  `[src, src + n)` held at the entry, every other byte outside its stack kept. The direction keeps the ranges'
  overlap harmless: forward, no destination byte is a source byte at or after it (`FxF`); backward, none is one
  before it (`FxB`).

  ## Main results

  * `fx_of`: the entry's facts from `ReadOk` and `DstOk`
  * `total`
-/

import Rv64mcFaithful.ProofF.Mem.Memmove.Fwd
import Rv64mcFaithful.ProofF.Mem.Memmove.Bwd

namespace Rv64mc.ProofF.Mem.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MoveT (Regs Regs.upd)
open scoped Rv64mc.Proof.Runtime.MoveT
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memmove (Link tmpl)

/-- The entry's facts, from `MemmoveGH`'s precondition, at least one byte. -/
theorem fx_of {env : EnvH} {top dst src : Word} {n : Nat} {m : MachineState} (hW : WindowsH env top m)
    (hroom : env.stackLimit.toNat + 16 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hn : n ≠ 0)
    (hrd : ReadOk env top src n) (hds : DstOk env top dst n) : Fx env top dst src n m := by
  rcases hrd with h | ⟨hw, hso⟩
  · exact absurd h hn
  rcases hds with h | hd
  · exact absurd h hn
  rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := src.isLt; omega)] at hw
  exact ⟨hW, hroom, hal, by omega, hd, by omega, hso⟩

/-- **`memmove` meets `MemmoveGH`**, with at least its 16-byte frame. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hneed : 16 ≤ need) : MemmoveGH env p i need := by
  intro Q ret top rest regs m hpre _ hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hrd, hds⟩, hal⟩, hwin⟩ := hpre
  have hroom : env.stackLimit.toNat + 16 ≤ top.toNat := by omega
  have hR0 : Regs ret top regs (updReg regs .x2 (regs .x2 + 0xfffffffffffffff0#64)) := by
    refine ⟨by simp [updReg_apply, hra], by simp [updReg_apply, hsp], ?_, by simp [updReg_apply]⟩
    simp [AbiRegs, updReg_apply, hsp]
  have h8 : regs .x2 + 0xfffffffffffffff8#64 = top + 0xfffffffffffffff8#64 := by rw [hsp]
  have hIF : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m
      (Tactic.storeMem .b8 m (regs .x2 + 0xfffffffffffffff8#64) (regs .x8)) 0 := by
    rw [h8]; exact FInv.start hroom hal hst
  have hk' : Cont env p Q ret top rest regs m := hk
  have hs8 : (regs .x2 + 0xfffffffffffffff8#64).toNat = top.toNat - 8 := by
    rw [hsp]; exact Rv64mc.Proof.Runtime.MoveT.toNat_top8 (by omega)
  clear hk
  rv_symTH hp stop [118, 8]
  · -- forward: `dst - src`, wrapping, at least `n`
    have hc' := BitVec.le_def.1 hc
    rw [BitVec.toNat_sub] at hc'
    by_cases hn0 : (regs .x12).toNat = 0
    · have hz : regs .x10 + regs .x12 = regs .x10 := by
        rw [show regs .x12 = 0#64 from BitVec.eq_of_toNat_eq hn0, BitVec.add_zero]
      clear hc hc'
      rv_symTH hp stop [136, 148, 480, 492]
      · exact absurd hc (by rw [hz]; exact BitVec.lt_irrefl _)
      · refine ret_ok' hp hwin hroom hal hk' hsp (by regs_ok hR0) ?_
        rw [hn0] at hIF ⊢; exact hIF
      · exact absurd (BitVec.le_def.1 hc_1) (by rw [hn0]; decide)
      · exact absurd (BitVec.le_def.1 hc_1) (by rw [hn0]; decide)
    · have F0 := fx_of hwin hroom hal hn0 (hsp ▸ hrd) (hsp ▸ hds)
      have F : FxF env top (regs .x10) (regs .x11) (regs .x12).toNat m := by
        refine ⟨F0, fun k k' hk hk' he => ?_⟩
        have := (regs .x10).isLt
        have := (regs .x11).isLt
        have := F0.dn
        have := F0.sn
        omega
      clear hc hc'
      exact fwd_ok hp F hk' hsp (by regs_ok hR0) hIF (by simp [updReg_apply]) (by simp [updReg_apply]) hn0

  · -- backward: the destination starts inside the source
    have hc' := BitVec.lt_def.1 hc
    rw [BitVec.toNat_sub] at hc'
    have hn0 : (regs .x12).toNat ≠ 0 := by omega
    have F0 := fx_of hwin hroom hal hn0 (hsp ▸ hrd) (hsp ▸ hds)
    have F : FxB env top (regs .x10) (regs .x11) (regs .x12).toNat m := by
      refine ⟨F0, fun k k' hk hk' he => ?_⟩
      have := (regs .x10).isLt
      have := (regs .x11).isLt
      have := F0.dn
      have := F0.sn
      omega
    clear hc hc'
    exact bwd_ok hp F hk' hsp (by regs_ok hR0) hIF.toB (by simp [updReg_apply]) (by simp [updReg_apply])
end Rv64mc.ProofF.Mem.Memmove

/-- info: 'Rv64mc.ProofF.Mem.Memmove.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.Memmove.total
