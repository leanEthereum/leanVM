/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Err

  `allocate_first_fit`'s `Err` return (label 64, program counter 128): `x10 + 8`, the result's `align`, is set to 0
  (the niche of `Err`) where `firstFit` finds no block, the hole list unchanged.

  ## Main results

  * `errT`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Common
import Rv64mc.Tactic.SymT

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.AllocateFirstFit (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {hs : List Hole} {regs : Reg → Word}
  {m : MachineState} {top Sw ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
/-- **The `Err` return**, where `firstFit` finds no block. -/
theorem errT (hp : p[i]? = some (tmpl L)) (hc : Ctx env hs regs m top Sw)
    (hk : ∀ r' m', HoldsTH.post env (AffPost hs) (AffW hs) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hff : firstFit hs (alignSize (regs .x13).toNat) (regs .x12).toNat = none) {R : Reg → Word}
    (hR : AbiRegs top regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x14 = 8#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, m⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, -⟩ := hc.nums
  have hx1 : 0xa0000000 ≤ (regs .x10).toNat := by omega
  have ha : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  rv_introT hR
  rv_symT hp
  · exact noCodeH hc.win rfl (inWindow_iff.2 (by omega))
  · exact FrameW.setMem (FrameW.refl _ _) (Or.inr (Or.inl rfl))
  · exact env.static_setMem hc.stat (.inr (by omega))
  · rw [hff]
    exact ⟨memNat_setMem_eq ha.symm, holesAt_setMem_above (fun g hg => (hc.hole hg).2.1) hc.pre.1
      fun x hx => by have := hc.below hx; omega⟩
  · exact MachineState.code_setMem

end Rv64mc.ProofF.Alloc.AllocateFirstFit
