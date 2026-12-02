/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Words

  `memcpy` from 16 bytes on: the bytes up to the destination's first 8-byte boundary (the loop at label 10, program
  counter 20, with the bytes left as its measure), then the destination's doublewords by the source's alignment
  (label 16, program counter 32): the aligned loop (`loopC_ok`) or the misaligned path (`endPartial_ok`).

  ## Main definitions

  * `AInv`

  ## Main results

  * `words_ok`, `loopA_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.First
import Rv64mcFaithful.ProofF.Mem.Memcpy.Aligned

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat toNat_and_not7)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- With the destination aligned after `j` bytes: the doublewords, by the source's alignment. -/
theorem words_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) {j : Nat} {r : Reg → Word} {M : MachineState}
    (hR : Regs ret top regs r) (hI : CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j)
    (h13 : (r .x13).toNat = j) (h14 : (r .x14).toNat = (regs .x10).toNat + j) (ha14 : (r .x14).toNat % 8 = 0)
    (hj : j ≤ 7) (hn : 16 ≤ (regs .x12).toNat) (h11 : r .x11 = regs .x11) (h12 : r .x12 = regs .x12) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, r, M⟩ := by
  have hN := F.nums
  have hA : (r .x11 + r .x13).toNat = (regs .x11).toNat + j := by rw [BitVec.toNat_add, h11]; omega
  have hB : (r .x12 - r .x13).toNat = (regs .x12).toNat - j := by rw [BitVec.toNat_sub, h12]; omega
  have hNw := toNat_and_not7 (r .x12 - r .x13)
  rw [hB] at hNw
  have ho := Proof.Runtime.Alloc.and7 (r .x11 + r .x13)
  rw [hA] at ho
  have hE : (r .x14 + (r .x12 - r .x13 &&& 18446744073709551608#64)).toNat =
      (regs .x10).toNat + j + ((regs .x12).toNat - j - ((regs .x12).toNat - j) % 8) := by
    rw [BitVec.toNat_add, hNw]; omega
  hide hG := [hR, hI, F, hk, hN]
  rv_symTH hp stop [44, 92, 212]
  all_goals obtain ⟨hR, hI, F, hk, hN⟩ := hG trivial
  all_goals first
    | (have := BitVec.le_def.1 hc
       rw [hE, h14] at this
       omega)
    | (have hc' : ((regs .x11).toNat + j) % 8 = 0 := by rw [← ho, hc_1]; rfl
       refine loopC_ok hp F hk hsp ((regs .x12).toNat - j - ((regs .x12).toNat - j) % 8) _ _ ⟨j, by regs_ok hR, hI,
         ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, by omega⟩
       all_goals (tnorm; omega))
    | (have hc' : ¬ ((regs .x11).toNat + j) % 8 = 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [ho, h]; rfl))
       refine endPartial_ok hp F hk hsp (j := j) (o := ((regs .x11).toNat + j) % 8)
         (N := (regs .x12).toNat - j - ((regs .x12).toNat - j) % 8) (by regs_ok hR) hI
         ⟨by omega, by omega, ?_, ?_, ?_, by omega, by omega, by omega, ?_, ?_, rfl, ?_, ?_⟩
       all_goals (tnorm; omega))

/-- The bytes up to the destination's first 8-byte boundary, `mis` of them, at the loop's head with `c` left. -/
def AInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (mis c : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Regs ret top regs r ∧ CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M (mis - c) ∧ (r .x15).toNat = c ∧
    0 < c ∧ c ≤ mis ∧ (r .x16).toNat = (regs .x10).toNat + (mis - c) ∧
    (r .x17).toNat = (regs .x11).toNat + (mis - c) ∧ (r .x13).toNat = mis ∧ (r .x14).toNat = (regs .x10).toNat + mis ∧
    (r .x14).toNat % 8 = 0 ∧ mis ≤ 7 ∧ 16 ≤ (regs .x12).toNat ∧ r .x11 = regs .x11 ∧ r .x12 = regs .x12

/-- The bytes up to the destination's first 8-byte boundary. -/
theorem loopA_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) (mis : Nat) :
    ∀ c r M, AInv env ret top regs m mis c r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 20, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (AInv env ret top regs m mis)
    fun c r M ⟨hR, hI, h15, hc0, hcm, h16, h17, h13, h14, ha14, hm7, hn, h11, h12⟩ ih => ?_
  copy_facts F hI.1
  have hN := F.nums
  have hv : extractByte ((M.getByte (r .x17)).zeroExtend 64) 0 =
      bat m ((regs .x11).toNat + (mis - c)) := by
    rw [extractByte_zext_getByte, h17]; exact F.read hI (by omega) (by omega) (by omega)
  have hI' := hI.byte F.toCopyFx (x := r .x16) h16 (by omega) hv
  have h15' := toNat_dec (a := r .x15) (by omega)
  clear hv
  hide hG := [hR, hI, F, hk, hN, ih, hI', h15, h13, h14, ha14, h11, h12]
  rv_symTH hp stop [32]
  all_goals obtain ⟨hR, hI, F, hk, hN, ih, hI', h15, h13, h14, ha14, h11, h12⟩ := hG trivial
  · have : (r .x15 + 0xffffffffffffffff#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine ih (c - 1) _ _ (by omega) ⟨by regs_ok hR, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_, hm7, hn, ?_, ?_⟩
    · rwa [show mis - c + 1 = mis - (c - 1) by omega] at hI'
    · tnorm; omega
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; rw [toNat_add_ofNat (by omega)]; omega
    · tnorm; exact h13
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h11
    · tnorm; exact h12
  · have : (r .x15 + 0xffffffffffffffff#64).toNat = 0 := by rw [hc]; rfl
    refine words_ok hp F hk hsp (j := mis) (by regs_ok hR) ?_ ?_ ?_ ?_ hm7 hn ?_ ?_
    · rwa [show mis - c + 1 = mis by omega] at hI'
    · tnorm; exact h13
    · tnorm; exact h14
    · tnorm; exact ha14
    · tnorm; exact h11
    · tnorm; exact h12

end Rv64mc.ProofF.Mem.Memcpy
