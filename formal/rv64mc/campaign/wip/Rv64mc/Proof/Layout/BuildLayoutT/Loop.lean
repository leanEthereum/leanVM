/-
  Rv64mc.Proof.Layout.BuildLayoutT.Loop

  `build_layout` (function 45)'s placements loop (labels 411 to 427): `next` over the shunt at `sp + 0xd8`, each
  placement stored into the placements' buffer (grown by `do_reserve_and_handle` when full), until `None`; then the
  residual's error (label 432) or the `Layout`'s stores (label 457).

  ## Main results

  * `pl_loop`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Place
import Rv64mc.Proof.Runtime.DoReserveT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (IterT)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

set_option rv_sym.heap true in
/-- **The placements loop**, from its head (pc 822) to the residual's error (pc 864) or the `Layout`'s stores
    (pc 914). -/
theorem pl_loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needD : Nat} (hnN : 544 + needN ≤ need) (hnD : 544 + needD ≤ need)
    (hnx : PlacementNextT.SpecT env p L.next.idx needN)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h914 : ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (h864 : ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, PI env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PI env top ret regs m) fun n R M hI ih => ?_
  obtain ⟨M0, MT, B, hk0, hq, hl, r2, r19, r24, r9, hSF, hFr, hV, hVf, r22, r21, r8, hIt, hn⟩ := hI
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hIt := fun _ : True => hIt
  rv_introT r2
  rv_symT hp stop [822, 864, 866, 914] with [hL, hnN, hnD] using [hnx, hdr]
  all_goals trace_state
  all_goals sorry

end Rv64mc.Proof.Layout.BuildLayoutT
