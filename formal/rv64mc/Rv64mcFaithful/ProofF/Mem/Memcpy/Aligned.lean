/-
  Rv64mcFaithful.ProofF.Mem.Memcpy.Aligned

  `memcpy`'s doublewords with the source as aligned as the destination: the loop (label 46, program counter 92) with
  the bytes left as its measure, each doubleword loaded and stored whole, then the last bytes (`tail_ok`).

  ## Main definitions

  * `CInv`

  ## Main results

  * `loopC_ok`
-/

import Rv64mcFaithful.ProofF.Mem.Memcpy.Tail

namespace Rv64mc.ProofF.Mem.Memcpy

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Tactic Rv64mc.ProofF.Shared
open Rv64mc.Proof.Runtime.CopyT (bat extractByte_getMem)
open Rv64mc.GenF.CompilerBuiltins.Mem.Memcpy (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- The aligned doublewords' loop at its head, `k` bytes of them left: `x14` and `x16` the next doubleword of each
range, both 8-byte aligned, `j` bytes copied. -/
def CInv (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ j, Regs ret top regs r ∧ CopyInv env top (regs .x10) (regs .x11) (regs .x12).toNat m M j ∧
    (r .x14).toNat = (regs .x10).toNat + j ∧ (r .x16).toNat = (regs .x11).toNat + j ∧
    (r .x13).toNat = (regs .x10).toNat + j + k ∧ k % 8 = 0 ∧ 0 < k ∧ (r .x14).toNat % 8 = 0 ∧
    (r .x16).toNat % 8 = 0 ∧ (r .x11).toNat + (r .x15).toNat = (regs .x11).toNat + j + k ∧
    (r .x12).toNat % 8 = (regs .x12).toNat - (j + k) ∧ j + k ≤ (regs .x12).toNat

/-- The doublewords, the source as aligned as the destination. -/
theorem loopC_ok (hp : p[i]? = some (tmpl L)) (F : Fx env top (regs .x10) (regs .x11) (regs .x12).toNat m)
    (hk : CopyCont env p Q ret top rest regs m) (hsp : regs .x2 = top) :
    ∀ k r M, CInv env ret top regs m k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (CInv env ret top regs m)
    fun k r M ⟨j, hR, hI, h14, h16, h13, hk8, hk0, ha14, ha16, h11, h12, hjk⟩ ih => ?_
  copy_facts F hI.1
  have hN := F.nums
  have hv : ∀ t, t < 8 → extractByte (M.getMem (r .x16)) t = bat m ((regs .x11).toNat + j + t) := by
    intro t ht
    rw [extractByte_getMem ha16 ht, h16]; exact F.read hI (by omega) (by omega) (by omega)
  have hI' := hI.word F.toCopyFx (x := r .x14) h14 ha14 (by omega) hv
  have h14' : (r .x14 + 8#64).toNat = (r .x14).toNat + 8 := toNat_add_ofNat (by omega)
  have h16' : (r .x16 + 8#64).toNat = (r .x16).toNat + 8 := toNat_add_ofNat (by omega)
  rv_symTH hp stop [212]
  · have hc' := BitVec.lt_def.1 hc
    rw [h14', h14, h13] at hc'
    refine ih (k - 8) _ _ (by omega) ⟨j + 8, by regs_ok hR, hI', ?_, ?_, ?_, by omega, by omega, ?_, ?_, ?_, ?_,
      by omega⟩ <;> tnorm <;> omega
  · have hc' := BitVec.le_def.1 hc
    rw [h14', h14, h13] at hc'
    refine tail_ok hp F hk hsp (j := j + 8) (by regs_ok hR) hI' ?_ ?_ ?_ (by omega) <;> tnorm <;> omega

end Rv64mc.ProofF.Mem.Memcpy
