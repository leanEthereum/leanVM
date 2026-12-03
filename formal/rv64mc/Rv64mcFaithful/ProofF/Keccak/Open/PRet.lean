/-
  Rv64mcFaithful.ProofF.Keccak.Open.PRet

  **`keccak::open`'s epilogue** (labels 1865 to 1879): from the frame (`Fr`) and the call's heap post at the
  epilogue's label, the saved registers restored and the return through `OpenC`'s return continuation (`Rets`).

  ## Main results

  * `ret_of`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Common

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

set_option rv_sym.heap true in
/-- **The epilogue returns** with `OpenPost` under `HeapPost`, from the frame and the post at label 1865. -/
theorem ret_of {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {r : Reg → Word}
    {M : MachineState} (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    (hk : Rets X p Q ret rest) (hFr : Fr X r M)
    (hpost : HeapPost X.env.alloc X.live [] X.τ (openD X.regs X.m)
      (OpenPost X.env X.t X.bs X.c X.v X.live [] X.τ X.regs X.m r M) M) :
    AtO p i Q ret X.top rest 3730 r M := by
  obtain ⟨h2, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, -, -, -, hFW, hSt, hcode, -⟩ := hFr
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x770 ≤ X.top.toNat := by have := F.roomD; omega
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hx1 : X.regs .x1 = ret := hE.1.1.1
  have hx2 : X.regs .x2 = X.top := hE.x2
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

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.ret_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.ret_of
