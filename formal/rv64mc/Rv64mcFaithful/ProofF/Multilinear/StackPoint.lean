/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint

  **`verifier::multilinear::Placement::stack_point` meets `StackPointC`** over any program holding its template, on
  the image's allocator, from `allocate_first_fit`'s, `concat`'s (`ConcatSliceEC`, a hypothesis), `deallocate`'s,
  `capacity_overflow`'s and `halt`'s contracts. The parts: `entry` (the prologue, the capacity check, the empty
  selector point), `entryT` (the allocation), `loop55` (the selector point's coordinates), `concatB` and `concatZ`
  (the slices and `concat`, through `callC`), `tailB` (the free and the return) and `tailZ` (the return).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Entry
import Rv64mcFaithful.ProofF.Multilinear.StackPoint.EntryT
import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Loop
import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Concat
import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Tail

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared.Contracts (StackPointC)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat}

/-- **`stack_point` meets `StackPointC`**, with its 112 bytes of frame above its callees' need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hC : ConcatSliceEC env p L.concat.idx needE) (hD : DeallocSpecTC env p L.deallocate.idx needE)
    (hO : AbortsH env p L.capacityOverflow.idx needE) (hH : HaltH env p L.halt.idx) :
    StackPointC env p i (112 + needE) := by
  intro pl pt stackLog live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hHP⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  obtain ⟨g, hAg, -, hτ⟩ := hHP
  have F : Fx env p i L needE top m := ⟨hp, hL, hA, hae, hF, hC, hD, hO, hH, by omega, hal, hW⟩
  exact entry F hsp hP hAg hτ hst hstop
    (fun R hd0 hd h2 h19 h21 h9 h18 h14 h10 h12 h13 hsv => entryT F hsp hAg hτ hst hstop
      (fun P R M hI => loop55 F hsp
        (fun R M hI => concatB F hsp hP hstop P (tailB F hra hsp hP hI.1 hI.2.1 hk P) R M hI)
        (stackLog - pl.variableCount - 1) 0 R M (by have := hI.1; omega) hI)
      R hd0 hd h2 h19 h21 h9 h18 h14 h10 h12 h13 hsv)
    (fun R M hI => concatZ F hsp hP hstop (tailZ F hra hP hI.1 hk) R M hI)

end Rv64mc.ProofF.Multilinear.StackPoint

/-- info: 'Rv64mc.ProofF.Multilinear.StackPoint.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.StackPoint.total
