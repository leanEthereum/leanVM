/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Fin

  `Subspace::at`'s exit (index 370): the header `(cap, ptr, len)` copied into the result's slot, the saves restored,
  the return with `HeapPost` and `AtPost`.

  ## Main results

  * `fin`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Step

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.Subspace.At (Link tmpl)

set_option rv_sym.heap true in
theorem fin {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {s : Model.SubspaceRust} {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} (hra : regs .x1 = ret)
    (hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    (hW : WindowsH env (regs .x2) m)
    (hslot : SlotH (regs .x2) (regs .x10) GenF.Layouts.Vec.byteSize)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ (atP s regs m)
        (AtPost s live [] τ regs m r' m') m') (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize)) ret
        (regs .x2) regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hI : ExitI env s live τ regs m R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨ptr, bufs, g, B, h2, hsv, ⟨hh0, hh1, hh2⟩, hmem, hbuf, hpb, hel, hA, hPR, hfr, hbnd, hF, hS, hcode⟩ :=
    hI
  obtain ⟨hs8, hs1, hs2⟩ := hslot
  simp only [spF] at h2 hmem hh0
  unfold SavedH pro at hsv
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rv_introT h2
  rv_symTH hp stop [378] with [hlim]
  refine total_upd .x10 (v := BitVec.ofNat 64 s.roots.length) (by rv_mem; exact hh1) ?_
  refine total_upd .x11 (v := ptr) (by rv_mem; exact hh2) ?_
  refine total_upd .x13 (v := regs .x10) (by rv_mem; exact hh0) ?_
  rv_symTH hp with [hlim]
  · exact ((hF.setMem (HeapW.out ⟨le_refl _, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)).setMem
      (HeapW.out ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)).setMem
      (HeapW.out ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩)
  exact post_exit hW (by omega) hs2 hbuf hpb hel hA hPR hfr hbnd

end Rv64mc.ProofF.Whir.SubspaceAt
