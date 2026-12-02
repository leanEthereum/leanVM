/-
  Rv64mcFaithful.ProofF.Mem.Memcpy

  **`compiler_builtins::mem::memcpy` is total against `MemcpyGH`** (`BytecodeNew/Cut.lean`) on any program holding
  its template: from a readable source and a destination in the heap or the caller's stack, the two ranges apart, it
  returns with the `n` bytes copied, every other byte outside its stack kept, writing only its 16-byte frame and the
  destination's doublewords, every load and store in a window. Below 16 bytes it copies a byte at a time (`loopD_ok`);
  from 16 on, the bytes up to the destination's first 8-byte boundary (`loopA_ok`), then its doublewords by the
  source's alignment (`words_ok`), then the last bytes. The parts are in `Memcpy/`.

  ## Main results

  * `fx_of`: the entry's facts from the precondition, for a nonempty copy
  * `total`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.Words

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic
open Rv64mc.Proof.Runtime.CopyT (toNat_neg_and7)
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk MemcpyGH)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

/-- **The entry's facts** of a nonempty copy, from `MemcpyGH`'s precondition. -/
theorem fx_of {env : EnvH} {top dst src : Word} {n need : Nat} {m : MachineState} (hneed : 16 ≤ need)
    (hn0 : n ≠ 0) (hwin : WindowsH env top m) (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hR : ReadOk env top src n) (hD : DstOk env top dst n)
    (hdisj : dst.toNat + n ≤ src.toNat ∨ src.toNat + n ≤ dst.toNat) : Fx env top dst src n m := by
  obtain ⟨hw, hoff⟩ := hR.resolve_left hn0
  have hS : (BitVec.ofNat 64 (src.toNat / 8 * 8)).toNat = src.toNat / 8 * 8 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_mul_le_self _ 8) src.isLt)
  have hw' := inWindow_iff.1 hw
  rw [hS] at hw'
  refine ⟨hwin, by omega, hal, by omega, hoff, hD.resolve_left hn0, hdisj⟩

/-- **`memcpy` is total**, with any stack of at least its 16-byte frame. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hneed : 16 ≤ need) : MemcpyGH env p i need := by
  intro Q ret top rest regs m hpre _ hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hRd, hDs, hdisj⟩, hal⟩, hwin⟩ := hpre
  have hR0 : Regs ret top regs (updReg regs .x2 (regs .x2 + 0xfffffffffffffff0#64)) := by
    refine ⟨by simp [updReg_apply, hra], ?_⟩
    simp [AbiRegs, updReg_apply, hsp]
  have hI0 : Inv env top (regs .x10) (regs .x11) (regs .x12).toNat m m 0 := Inv.start hst
  have hk' : Cont env p Q ret top rest regs m := hk
  clear hk
  have h16 : (16#64 : Word).toNat = 16 := rfl
  by_cases hn0 : (regs .x12).toNat = 0
  · have hz : regs .x10 + regs .x12 = regs .x10 := by
      rw [show regs .x12 = 0#64 from BitVec.eq_of_toNat_eq hn0, BitVec.add_zero]
    hide hG := [hR0, hI0, hk', hRd, hDs, hdisj, hwin, hst, hstk, hal]
    rv_symTH hp stop [20, 32, 220, 232]
    all_goals obtain ⟨hR0, hI0, hk', hRd, hDs, hdisj, hwin, hst, hstk, hal⟩ := hG trivial
    all_goals first
      | exact absurd hc (by rw [hz]; exact BitVec.lt_irrefl _)
      | exact absurd (BitVec.le_def.1 hc_1) (by rw [hn0]; decide)
      | (refine ret_ok hp hk' hsp (by regs_ok hR0) ?_
         rw [hn0] at hI0 ⊢; exact hI0)
  · rw [hsp] at hRd hDs
    have F := fx_of hneed hn0 hwin hstk hal hRd hDs hdisj
    have hN := F.nums
    have hmis := toNat_neg_and7 (regs .x10)
    have hE : (regs .x10 + (0#64 - regs .x10 &&& 7#64)).toNat =
        (regs .x10).toNat + (8 - (regs .x10).toNat % 8) % 8 := by
      rw [BitVec.toNat_add, hmis]; omega
    have hNs : (regs .x10 + regs .x12).toNat = (regs .x10).toNat + (regs .x12).toNat := by
      rw [BitVec.toNat_add]; omega
    hide hG := [hR0, hI0, hk', hRd, hDs, hdisj, hwin, hst, hstk, F, hN]
    rv_symTH hp stop [20, 32, 220, 232]
    all_goals obtain ⟨hR0, hI0, hk', hRd, hDs, hdisj, hwin, hst, hstk, F, hN⟩ := hG trivial
    all_goals first
      | (have := BitVec.le_def.1 hc
         rw [hNs] at this
         omega)
      | (refine loopD_ok hp F hk' hsp (regs .x12).toNat _ _ ⟨by regs_ok hR0, ?_, ?_, ?_, ?_, by omega, by omega⟩
         · simpa only [Nat.sub_self] using hI0
         all_goals tomega)
      | (have := BitVec.le_def.1 hc
         rw [hE] at this
         have h16' := BitVec.le_def.1 hc_1
         refine words_ok hp F hk' hsp (j := 0) (by regs_ok hR0) hI0 ?_ ?_ ?_ (by omega)
           (by rw [h16] at h16'; exact h16') ?_ ?_
         all_goals tnorm
         all_goals omega)
      | (have := BitVec.lt_def.1 hc
         rw [hE] at this
         have h16' := BitVec.le_def.1 hc_1
         refine loopA_ok hp F hk' hsp ((8 - (regs .x10).toNat % 8) % 8) _ _ _ ⟨by regs_ok hR0, ?_, ?_, by omega,
           le_rfl, ?_, ?_, ?_, ?_, ?_, by omega, by rw [h16] at h16'; exact h16', ?_, ?_⟩
         · simpa only [Nat.sub_self] using hI0
         all_goals tnorm
         all_goals omega)

end Rv64mc.ProofF.Mem.Memcpy

/-- info: 'Rv64mc.ProofF.Mem.Memcpy.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.Memcpy.total
