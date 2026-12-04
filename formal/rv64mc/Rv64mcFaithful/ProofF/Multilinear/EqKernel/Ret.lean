/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Ret

  **`eq_kernel`'s epilogue** (labels 982 to 996): from `RetAt`, the saved registers restored and the return through
  `EqKernelC`'s return continuation (`Rets`), the blocks in use the entry's and the result's buffer.

  ## Main results

  * `ret`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (eqKernelD EqKernelPost)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat}

set_option rv_sym.heap true in
/-- **The epilogue returns** with `EqKernelPost` under `HeapPost` at `eqKernelD n`. -/
theorem ret : RetGoal env p i L nN nM need := by
  intro X Q ret rest r M he F hE hk hR
  obtain ⟨⟨h2, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩, hIn, bO, hbl, hbs,
    ⟨h, hA, -⟩, hv⟩ := hR
  have hpost : HeapPost X.env.alloc X.live [] X.τ (eqKernelD X.pt.length)
      (EqKernelPost X.env X.pt X.live [] X.τ X.regs X.m r M) M :=
    ⟨h, bO :: X.live, hA, ⟨fun b hb _ => List.mem_cons_of_mem _ hb, fun b hb hbn => by
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact hbs
      · exact absurd hb' hbn⟩,
      ⟨[bO], ⟨by rw [List.diff_nil]; exact List.Perm.refl _, fun b hb => .inl (List.mem_singleton.1 hb ▸ hbl)⟩, hv⟩,
      hIn⟩
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hx1 := hE.x1
  have hx2 := hE.x2
  unfold Rets at hk
  unfold AtO
  rv_introT h2
  rv_symTH hp
  iterate 26 fr_side htop hwin hcode
  · rv_mem; exact f1.trans hx1
  · rv_mem; exact sp_add_frame
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem
    · exact sp_add_frame
    exacts [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13]
  · exact fun a h => h
  · exact hpost

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.ret
