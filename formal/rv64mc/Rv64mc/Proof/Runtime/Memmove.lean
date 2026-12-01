/-
  Rv64mc.Proof.Runtime.Memmove

  `compiler_builtins`' `memmove(dst, src, n)` meets `MemmoveSpec` (`Spec/Runtime/Mem.lean`): the total proof
  (`MemmoveProofT.lean`) replayed as a partial one, without the windows. It saves `s0` in its frame, then copies
  forward when `dst - src` (wrapping) is at least `n` (`MemmoveFwd.fwd_ok`) and backward otherwise
  (`MemmoveBwd.bwd_ok`), and returns `dst` with `[dst, dst + n)` holding what `[src, src + n)` held, every other byte
  apart from its stack kept. The destination's stores keep the static data and `NEXT` by `CopyApart`'s `Owned`.

  ## Main results

  * `ok`
-/

import Rv64mc.Proof.Runtime.MemmoveFwd
import Rv64mc.Proof.Runtime.MemmoveBwd

namespace Rv64mc.Proof.Runtime.Memmove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime.CopyT Rv64mc.Proof.Runtime.MoveT
open Rv64mc.Proof.Runtime.CopyP
open Rv64mc.Proof.Runtime.MemmoveFwd (fwd_ok)
open Rv64mc.Proof.Runtime.MemmoveBwd (bwd_ok)
open Rv64mc.Gen.CompilerBuiltins.Mem.Memmove (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **`memmove` meets `MemmoveSpec`**, with its 16-byte frame. -/
theorem ok (hp : p[i]? = some (tmpl L)) : MemmoveSpec env p i 16 := by
  intro G bud Q ret top rest regs m ⟨⟨hra, hsp⟩, hstk, hst, hnx, ⟨⟨hnw1, hnw2, _⟩, hap⟩, hal⟩ hk
  have hR0 : Regs ret top regs (updReg regs .x2 (regs .x2 + 0xfffffffffffffff0#64)) := by
    refine ⟨by simp [updReg_apply, hra], by simp [updReg_apply, hsp], ?_, by simp [updReg_apply]⟩
    simp [AbiRegs, updReg_apply, hsp]
  have h8 : regs .x2 + 0xfffffffffffffff8#64 = top + 0xfffffffffffffff8#64 := by rw [hsp]
  have hroom : env.stackLimit.toNat + 16 ≤ top.toNat := by omega
  have hIF : FInv env top (regs .x10) (regs .x11) (regs .x12).toNat (regs .x8) m
      (Tactic.storeMem .b8 m (regs .x2 + 0xfffffffffffffff8#64) (regs .x8)) 0 := by
    rw [h8]; exact FInv.start hst hnx hroom hal
  unfold NoWrap at hnw1 hnw2
  have hFx (hn0 : (regs .x12).toNat ≠ 0) : FxP env top (regs .x10) (regs .x11) (regs .x12).toNat m :=
    let ⟨hown, hsoff⟩ := hap.resolve_left hn0
    ⟨hroom, hal, InWinP.of_owned (hsp ▸ hown) hnx (by omega), offStack_of_owned (hsp ▸ hown) hnx, hnw2,
      hsp ▸ hsoff⟩
  rv_sym hp stop [8, 128]
  · -- forward: `dst - src`, wrapping, at least `n`
    have hc' := BitVec.le_def.1 hc
    rw [BitVec.toNat_sub] at hc'
    by_cases hn0 : (regs .x12).toNat = 0
    · have hz : regs .x10 + regs .x12 = regs .x10 := by
        rw [show regs .x12 = 0#64 from BitVec.eq_of_toNat_eq hn0, BitVec.add_zero]
      clear hc hc'
      rv_sym hp stop [146, 158, 332, 450]
      · exact absurd hc (by rw [hz]; exact BitVec.lt_irrefl _)
      · refine ret_okP' hp hal hk hsp (by regs_ok hR0) ?_
        rw [hn0] at hIF ⊢; exact hIF
      · exact absurd (BitVec.le_def.1 hc_1) (by rw [hn0]; decide)
      · exact absurd (BitVec.le_def.1 hc_1) (by rw [hn0]; decide)
    · have F : FxFP env top (regs .x10) (regs .x11) (regs .x12).toNat m := by
        refine ⟨hFx hn0, fun k k' hk hk' he => ?_⟩
        have := (regs .x10).isLt
        have := (regs .x11).isLt
        omega
      clear hc hc'
      exact fwd_ok hp F hk hsp (by regs_ok hR0) hIF (by simp [updReg_apply]) (by simp [updReg_apply]) hn0
  · -- backward: the destination starts inside the source
    have hc' := BitVec.lt_def.1 hc
    rw [BitVec.toNat_sub] at hc'
    have hn0 : (regs .x12).toNat ≠ 0 := by omega
    have F : FxBP env top (regs .x10) (regs .x11) (regs .x12).toNat m := by
      refine ⟨hFx hn0, fun k k' hk hk' he => ?_⟩
      have := (regs .x10).isLt
      have := (regs .x11).isLt
      omega
    clear hc hc'
    exact bwd_ok hp F hk hsp (by regs_ok hR0) hIF.toB (by simp [updReg_apply]) (by simp [updReg_apply])

end Rv64mc.Proof.Runtime.Memmove

/-- info: 'Rv64mc.Proof.Runtime.Memmove.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.Memmove.ok
