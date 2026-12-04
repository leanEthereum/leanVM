/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Ret

  **`multilinear_eval::<E>`'s epilogue** (labels 980 to 994): from `RetAt`, the saved registers restored and the
  return through `MultilinearEvalEC`'s return continuation (`Rets`), the blocks in use the entry's.

  ## Main results

  * `ret`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Common

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (MultilinearEvalEPost)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat}

set_option rv_sym.heap true in
/-- **The epilogue returns** with `MultilinearEvalEPost` under `HeapPost` at drift `0`, the entry's blocks. -/
theorem ret : RetGoal env p i L nN nM need := by
  intro X Q ret rest r M he F hE hk hR
  obtain ⟨⟨h2, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩, hIn, hres, herr, h,
    hA⟩ := hR
  have hpost : HeapPost X.env.alloc X.live [] X.τ 0
      (fun live' => live' = X.live ∧ MultilinearEvalEPost X.env X.mle X.pt X.live X.τ X.regs X.m r M) M :=
    ⟨h, X.live, hA, PostRel.refl _ _ _ _, rfl, hres, herr, hIn⟩
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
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

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.ret' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.ret
