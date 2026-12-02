/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Tail

  The end of `memcpy`: the return (label 116, program counter 232) with every byte copied, the last bytes' loop
  (label 110, program counter 220) with the count left as its measure, and its entry after the doublewords (label 106,
  program counter 212).

  ## Main results

  * `ret_ok`, `loopD_ok`, `tail_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.Defs

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_loadVal)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The return, with every byte copied. -/
theorem ret_ok (hp : p[i]? = some (tmpl L)) (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top)
    {r : Reg → Word} {M : MachineState} (hR : Regs ret top regs r)
    (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 232, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h1, ha⟩ := hR
  have hx2 : r .x2 + 16#64 = top := by
    rw [ha.1, BitVec.add_assoc, show (0xfffffffffffffff0#64 + 16#64 : Word) = 0#64 by decide, BitVec.add_zero]
  subst hsp
  have hP := hI.post (r := r)
  rv_symTH hp with [h1, hx2]
  refine hk _ _ ⟨⟨?_, hP.1, hP.2.1, hP.2.2.1⟩, hP.2.2.2⟩
  simpa [AbiRegs, updReg_apply, hx2] using ha.2

theorem toNat_dec {a : Word} (h : 0 < a.toNat) : (a + 0xffffffffffffffff#64).toNat = a.toNat - 1 := by
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem extractByte_zext_getByte (M : MachineState) (x : Word) :
    extractByte ((M.getByte x).zeroExtend 64) 0 = bat M x.toNat := by
  rw [bat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [extractByte, hi]

/-- The last bytes' loop at its head: `c` left, `x13` and `x11` the next byte of each range. -/
def DInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M ((regs .x12).toNat - c) ∧
    (r .x13).toNat = (regs .x10).toNat + ((regs .x12).toNat - c) ∧
    (r .x11).toNat = (regs .x11).toNat + ((regs .x12).toNat - c) ∧ (r .x12).toNat = c ∧ 0 < c ∧
    c ≤ (regs .x12).toNat

/-- The last bytes, one at a time. -/
theorem loopD_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) :
    ∀ c r M, DInv env ret top regs m c r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 220, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (DInv env ret top regs m) fun c r M ⟨hR, hI, h13, h11, h12, hc0, hcn⟩ ih => ?_
  copy_facts F hI.1
  have hN := F.nums
  have hv : extractByte ((M.getByte (r .x11)).zeroExtend 64) 0 =
      bat m ((regs .x11).toNat + ((regs .x12).toNat - c)) := by
    rw [extractByte_zext_getByte, h11]; exact F.read hI (by omega) (by omega) (by omega)
  have hI' := hI.byte F.toCopyFx (x := r .x13) (by omega) (by omega) hv
  have h12' := toNat_dec (a := r .x12) (by omega)
  rv_symTH hp stop [232]
  · refine ih (c - 1) _ _ (by omega) ⟨by regs_ok hR, ?_, ?_, ?_, ?_, ?_, by omega⟩
    · rw [show (regs .x12).toNat - (c - 1) = (regs .x12).toNat - c + 1 by omega]; exact hI'
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; omega
    · have : (r .x12 + 0xffffffffffffffff#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
      omega
  · have : (r .x12 + 0xffffffffffffffff#64).toNat = 0 := by rw [hc]; rfl
    refine ret_ok hp hk hsp (by regs_ok hR) ?_
    rw [show (regs .x12).toNat - c + 1 = (regs .x12).toNat by omega] at hI'; exact hI'

/-- After the doublewords: `j` bytes copied, `x13` the next byte of the destination, `x11 + x15` of the source, and
`x12 % 8` bytes left. -/
theorem tail_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (h13 : (r .x13).toNat = (regs .x10).toNat + j) (h11 : (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j)
    (h12 : (r .x12).toNat % 8 = (regs .x12).toNat - j) (hj : j ≤ (regs .x12).toNat) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 212, ret, top⟩ :: rest, r, M⟩ := by
  have hN := F.nums
  have h7 := Proof.Runtime.Alloc.and7 (r .x12)
  have h11' : (r .x11 + r .x15).toNat = (regs .x11).toNat + j := by rw [BitVec.toNat_add]; omega
  have h14 : (r .x13 + (r .x12 &&& 7#64)).toNat = (regs .x10).toNat + (regs .x12).toNat := by
    rw [BitVec.toNat_add, h7]; omega
  rv_symTH hp stop [220, 232]
  · have hc' := BitVec.le_def.1 hc
    rw [h14, h13] at hc'
    refine ret_ok hp hk hsp (by regs_ok hR) ?_
    rw [show j = (regs .x12).toNat by omega] at hI; exact hI
  · have hc' := BitVec.lt_def.1 hc
    rw [h14, h13] at hc'
    refine loopD_ok hp F hk hsp ((regs .x12).toNat - j) _ _ ⟨by regs_ok hR, ?_, ?_, ?_, ?_, by omega, by omega⟩
    · rw [show (regs .x12).toNat - ((regs .x12).toNat - j) = j by omega]; exact hI
    · tnorm; omega
    · tnorm; omega
    · tnorm; omega

end Rv64mc.ProofF.Mem.Memcpy
