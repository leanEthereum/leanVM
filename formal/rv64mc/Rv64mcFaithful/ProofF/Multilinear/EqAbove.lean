/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove

  **`verifier::multilinear::Placement::eq_above` meets `EqAboveC`** over any program holding its template, on the
  image's allocator, from `allocate_first_fit`'s, `eq_eval`'s, `deallocate`'s, the panics' and `halt`'s contracts.
  The parts: `entry` (the prologue, the size check, the empty selector point), `entryT` (the allocation), `loop51`
  (the selector point's coordinates), `tailB1` (`eq_eval` of the block), `tailB2` (the free and the return) and
  `tailZ` (`eq_eval` without a block and the return).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Entry
import Rv64mcFaithful.ProofF.Multilinear.EqAbove.EntryT
import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Loop
import Rv64mcFaithful.ProofF.Multilinear.EqAbove.TailB
import Rv64mcFaithful.ProofF.Multilinear.EqAbove.TailZ

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared.Contracts (EqAboveC EqEvalC)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat}

/-- **`eq_above` meets `EqAboveC`**, with its 96 bytes of frame above its callees' need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hE : EqEvalC env p L.eqEval.idx needE) (hD : DeallocSpecTC env p L.deallocate.idx needE)
    (hO : AbortsH env p L.capacityOverflow.idx needE) (hS : AbortsH env p L.sliceIndexFail.idx needE)
    (hH : HaltH env p L.halt.idx) :
    EqAboveC env p i (96 + needE) := by
  intro pl pt live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨⟨rfl, hP⟩, hHP⟩, hal⟩, hW⟩ := hpre
  obtain ⟨g, hAg, -, hτ⟩ := hHP
  have F : Fx env p i L needE top m := ⟨hp, hL, hA, hae, hF, hE, hD, hO, hS, hH, by omega, hal, hW⟩
  exact entry F hsp hP hAg hτ hst hstop
    (fun R hd0 hd h2 h9 h21 h19 h8 h13 h11 h12 hsv => entryT F hsp hAg hτ hst hstop
      (fun P R M hI => loop51 F hsp (fun R M hI => tailB1 F hsp hP P (tailB2 F hra hsp hP hk P) R M hI)
        (pt.length - pl.variableCount - 1) 0 R M (by have := hI.1; omega) hI)
      R hd0 hd h2 h9 h21 h19 h8 h13 h11 h12 hsv)
    (tailZ F hra hsp hP hk)

end Rv64mc.ProofF.Multilinear.EqAbove

/-- info: 'Rv64mc.ProofF.Multilinear.EqAbove.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqAbove.total
