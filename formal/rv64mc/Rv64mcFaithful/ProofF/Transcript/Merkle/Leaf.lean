/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Leaf

  **Part 2, the leaf** (labels 98 to 149, 279 to 305, 374, 375): from `PathAt k`, the leaf hashed (`leaf_cons`, or
  `leaf_nil` for an empty leaf), then the siblings' count tested (`lf_tail`); to `SibAt k 0`, `Chk k` or the stop
  where the leaf's buffer finds no room.

  ## Main results

  * `leaf_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.LeafN

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-- **Part 2** (labels 98 to 149, 279 to 305): from `PathAt k` to `SibAt k 0`, `Chk k`, or the stop. -/
theorem leaf_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (eA : (0xa0002008#64 : Word).toNat = X.env.alloc.heap) (hF : AffSpecT X.env p L.allocateFirstFit.idx)
    (hcp : MemcpyGH X.env p L.memcpy.idx 16) (hkh : KeccakH X.env p L.keccakHash.idx 1152)
    (hdl : DeallocSpecTC X.env p L.deallocate.idx 80) (hH : HaltH X.env p L.halt.idx)
    (hms : MemsetGH X.env p L.memset.idx 0) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat} (hstop : Stop X p Q)
    (hS : ∀ R M, SibAt X k 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hA : PathAt X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
  leaf_cons hp hL O hA8 eA hF hcp hkh hdl hH hstop (fun _ _ h hl => leaf_nil hp hL O hms hkf hS hC h hl)
    (fun _ _ h => lf_tail hp O hS hC h) hA

end Rv64mc.ProofF.Transcript.Merkle
