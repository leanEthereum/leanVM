/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt

  **`Subspace::at` meets `SubspaceAtC`** (`Whir/Contracts.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Whir.Subspace.At`), on the image's allocator, from `allocate_first_fit`'s, `halt`'s and
  `clmul`'s contracts.

  The run: the prologue and `Vec::with_capacity(roots.len())` (`SubspaceAt/Entry.lean`: the inlined allocation,
  `halt` only where `galloc` fails, so only without `Room` for `atP`), the loop over `roots.iter().zip(&inverses)`
  (`SubspaceAt/Loop.lean`, by `Total.loop` on the elements left: per element the product `basis * inverse` pushed,
  through `clmul` and the inlined reduction, and the basis squared inline and stepped by `root * basis`; the push
  never grows the buffer, its capacity being `roots.len()`), and the exit (`SubspaceAt/Fin.lean`: the header into
  the result's slot, the return with `HeapPost`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Entry
import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Loop
import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Fin

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.GenF.Verifier.Whir.Subspace.At (Link tmpl)

/-- **`Subspace::at` meets `SubspaceAtC`** over any program holding its template, at a stack of its frame (`0xc0`)
above `clmul`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx) {needC need : Nat}
    (hC : Shared.Contracts.ClmulC env p L.clmul.idx needC) (hn : 0xc0 + needC ≤ need) :
    SubspaceAtC env p i need := by
  intro s live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := id hpre
  obtain ⟨rfl, hslot, -⟩ := hP
  subst hra hsp
  have hx10 : env.alloc.top ≤ (regs .x10).toNat := by
    have := hW.heapEnd_le; have := hW.stackLimit_ge; have := hslot.2.1; omega
  refine entry hp hL hae hD haff hhalt (by omega) s live τ hpre hstop
    (fun R M hI => loop hp hL (keep_above hC) hn hstk hal hW hx10 (fun R M hI => fin hp rfl (by omega) hal hW
      hslot hk hI) (min s.roots.length s.inverses.length) R M ⟨0, by omega, hI⟩)
    fun R M hI => fin hp rfl (by omega) hal hW hslot hk hI

end Rv64mc.ProofF.Whir.SubspaceAt

/-- info: 'Rv64mc.ProofF.Whir.SubspaceAt.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.SubspaceAt.total
