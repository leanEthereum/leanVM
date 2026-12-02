/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots

  **`subspace_roots` meets `SubspaceRootsC`** (`Whir/Contracts.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Whir.SubspaceRoots`), on the image's allocator, from `allocate_first_fit`'s, `halt`'s,
  `capacity_overflow`'s, `memmove`'s, `RawVec<K>::grow_one`'s and `deallocate`'s contracts.

  The run: the prologue, `vec![K(1)]` and `Vec::with_capacity(log_n)` (`SubspaceRoots/Entry.lean`,
  `SubspaceRoots/Fill.lean`: the inlined allocations, `halt` only without `Room`, the overflow check), the layer's
  fill loop, then `log_n` passes of the outer loop (`Total.loop` on the passes left): the inner loop over the layer
  (`SubspaceRoots/Inner.lean`, `Total.loop` on the words left), `layer.remove(0)` (`Tail.lean`), `roots.push` with
  its growth (`Grow.lean`, `Push.lean`); the exit (`Fin.lean`, `Ret.lean`: the header into the result's slot, the
  layer freed, the return with `HeapPost`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Fill
import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Outer
import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Inner

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)

/-- **`subspace_roots` meets `SubspaceRootsC`** over any program holding its template, at a stack of its frame
(`0x1d0`) above each callee's need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : GenF.Verifier.Whir.SubspaceRoots.Link.WF p L) (hae : env.alloc = AllocEnv.image)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hD8 : L.d_c8_d07a1b83.addr = 0xa0000348#64)
    (hdat : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx)
    (hcov : AbortsH env p L.capacityOverflow.idx 0) {needM needG needD need : Nat}
    (hM : Pending.MemmoveGH env p L.memmove.idx needM)
    (hG : Rv64mc.ProofF.Alloc.Hyps.GrowOneSpecT env 8 8 p L.growOne.idx needG)
    (hDe : Rv64mc.ProofF.Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    (hnM : 0x1d0 + needM ≤ need) (hnG : 0x1d0 + needG ≤ need) (hnD : 0x1d0 + needD ≤ need) :
    SubspaceRootsC env p i need := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := id hpre
  obtain ⟨rfl, hslot⟩ := hP
  subst hra hsp
  have hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat := by omega
  have hfin : ∀ R M, ExitI env L live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 998, regs .x1, regs .x2⟩ :: rest, R, M⟩ := fun R M hI =>
    fin hae hp hL hD hDe hW (by omega) hal hslot (fun R M hI => ret hp rfl hlim hal hW hslot hk hI) hI
  have houter : ∀ d R M, (∃ k, k + d = (regs .x11).toNat ∧ OuterI env L live τ regs m k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, regs .x1, regs .x2⟩ :: rest, R, M⟩ := by
    refine Total.loop (I := rvIsa) _ fun d R M hI ih => ?_
    obtain ⟨k, hkd, hO⟩ := hI
    have hk' : k < (regs .x11).toNat := by obtain ⟨_, _, _, _, _, h, -⟩ := hO; exact h
    refine outer hp hW hlim hal (fun R M hI => inner hp hW hlim hal (fun R M hI => tail hp hL (memmove_keep hM) hW
      (by omega) hal (fun R M hI => grow hae hp hL hG hW (by omega) hal
        (fun fr st r' m' h1 h2 ha => hstop fr st r' m' ⟨h1, h2⟩ ha) (fun R M hI => push hp hW hlim hal
        (fun R M hI => ih (d - 1) R M (by omega) ⟨k + 1, by omega, hI⟩) hfin hI) hI) hI)
      ((regs .x11).toNat - k) R M ⟨0, by omega, hI⟩) hO
  exact entryA hp hL hae hD haff hhalt hcov (by omega) hpre hstop fun R M hI => entryB hp hL hae hD haff hhalt hW
    hlim hal hslot hstop (fun R M h2n hI => fill hp hW hlim hal (fun R M hI => fillEnd hp hL hD8 hdat hW hlim hal
      (fun R M hI => houter ((regs .x11).toNat) R M ⟨0, by omega, hI⟩) hI) ((regs .x11).toNat - 2) R M
      ⟨0, by omega, hI⟩)
    (fun R M hI => fillEnd hp hL hD8 hdat hW hlim hal (fun R M hI => houter ((regs .x11).toNat) R M
      ⟨0, by omega, hI⟩) hI) hfin hI

end Rv64mc.ProofF.Whir.SubspaceRoots

/-- info: 'Rv64mc.ProofF.Whir.SubspaceRoots.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.SubspaceRoots.total
