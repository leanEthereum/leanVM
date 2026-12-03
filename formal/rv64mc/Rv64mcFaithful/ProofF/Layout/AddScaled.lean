/-
  Rv64mcFaithful.ProofF.Layout.AddScaled

  **`Form::add_scaled` is total** (`AddScaledC`, `Shared/Contracts/Layout.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Layout.Form.AddScaled`), from the contracts of `allocate_first_fit` (`AffSpecT`), `memcpy`
  (`MemcpyGH`), `clmul` (`ClmulC`), `grow_one` for 40-byte terms (`GrowOneSpecT`), `memmove` (`MemmoveGH`), `memcmp`
  (`MemcmpH`) and `halt`.

  `add_scaled(self, other, w)` adds `w` times each term of `other` into `self`, in order: a binary search for the
  term's monomial among `self`'s, then either the product added into the coefficient found, or the monomial cloned
  and a new term inserted at the search's index (growing `self`'s buffer when full).

  **The proof**: the run's fixed facts (`AddScaled/Defs.lean`'s `Fx`) and `other`'s terms (`otherT_of`) from the
  contract's precondition, then `AddScaled/Ends.lean`'s `prologue`, the loop over `other`'s terms by `Auto.loopUp`
  with `AddScaled/Iter.lean`'s `iter` as its body, and the epilogue (`epilogue`, `epilogue_core`).

  ## Main results

  * `run`, `total`
-/

import Rv64mcFaithful.ProofF.Layout.AddScaled.Ends
import Rv64mcFaithful.ProofF.Auto.Loop

namespace Rv64mc.ProofF.Layout.AddScaled

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Alloc.Hyps
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Form.AddScaled (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {E : En} {Q : State rvIsa → Prop} {ret : Word}
  {rest : List Frame}

/-- **The run from the entry**: the prologue, the loop over `other`'s terms, the epilogue; the contract's stop and
return as continuations. -/
theorem run (hae : env.alloc = AllocEnv.image) (F : Fx env p i L (E.regs .x2) E.m)
    (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {needM needC needG needV : Nat}
    (hMc : BytecodeNew.MemcpyGH env p L.memcpy.idx needM)
    (hroomM : env.stackLimit.toNat + 0xc0 + needM ≤ (E.regs .x2).toNat)
    (hC : Hyp.ClmulC env p L.clmul.idx needC)
    (hroomC : env.stackLimit.toNat + 0xc0 + needC ≤ (E.regs .x2).toNat)
    (hG : GrowOneSpecT env 8 40 p L.growOne.idx needG)
    (hroomG : env.stackLimit.toNat + 0xc0 + needG ≤ (E.regs .x2).toNat)
    (hV : Hyp.MemmoveGH env p L.memmove.idx needV)
    (hroomV : env.stackLimit.toNat + 0xc0 + needV ≤ (E.regs .x2).toNat)
    (hMp : Hyp.MemcmpH env p L.memcmp.idx 0) (hret : E.regs .x1 = ret) (hst : env.Static E.m)
    (hpre : AddScaledPre E.f E.g E.lv E.own E.τ E.regs E.m) (hHp : HeapPre env.alloc E.lv E.own E.τ E.m)
    (hgp : E.gp = (E.m.getMem (E.regs .x11 + 8#64)).toNat)
    (hstop : ∀ fr st r' m', HeapStop env.alloc E.τ (addScaledP E.f E.g E.cap0) E.regs E.m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', Ret env E ret r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    At p i Q ret (E.regs .x2) rest 0 E.regs E.m := by
  obtain ⟨hO, hgl⟩ := otherT_of hae hpre hHp hgp
  exact prologue F hpre hHp hst hgp
    (fun r M hI => Auto.loopUp (n := E.g.terms.length) (Inv env E)
      (iter F hae hA8 hF hH hMc hroomM hC hroomC hG hroomG hV hroomV hMp hpre.1 hO hgl
        (fun fr st r' m' h1 h2 => hstop fr st r' m' ⟨h1, h2⟩)
        (fun _ _ hC h2 => epilogue_core F hret hk hC h2)) 0 r M hI.2.1 hI)
    (fun _ _ h2 hsv hst hcd hfw hH => epilogue F hret hk h2 hsv hst hcd hfw hH)

/-- **`add_scaled` is total** (`AddScaledC`), with the callees' contracts at `needM`, `needC`, `needG` and `needV`
bytes of stack below its own 192. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) {need needM needC needG needV : Nat}
    (hn : 0xc0 + max (max needM needC) (max needG needV) ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx)
    (hMc : BytecodeNew.MemcpyGH env p L.memcpy.idx needM) (hC : Hyp.ClmulC env p L.clmul.idx needC)
    (hG : GrowOneSpecT env 8 40 p L.growOne.idx needG) (hV : Hyp.MemmoveGH env p L.memmove.idx needV)
    (hMp : Hyp.MemcmpH env p L.memcmp.idx 0) :
    AddScaledC env p i need := by
  intro f g live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, ⟨hpre, hHp⟩, hal⟩, hw⟩ hstop hk
  subst he2
  have hr : ∀ n, n ≤ max (max needM needC) (max needG needV) →
      env.stackLimit.toNat + 0xc0 + n ≤ (regs .x2).toNat := fun n h => by omega
  exact run (E := ⟨f, g, live, own, τ, regs, m, (m.getMem (regs .x11 + 8#64)).toNat⟩) hae
    ⟨hp, hL, by dsimp only; omega, hal, hw⟩ (hL.d_ALLOCATOR.trans hD) hF hH hMc (hr _ (by omega)) hC
    (hr _ (by omega)) hG (hr _ (by omega)) hV (hr _ (by omega)) hMp he1 hst hpre hHp rfl hstop hk

end Rv64mc.ProofF.Layout.AddScaled

/--
info: 'Rv64mc.ProofF.Layout.AddScaled.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.AddScaled.total
