/-
  Rv64mcFaithful.ProofF.Field.Powers

  **`verifier::field::powers` meets `PowersC`** over any program holding its template, on the image's allocator, from
  `allocate_first_fit`'s, `capacity_overflow`'s, `clmul`'s and `halt`'s contracts. The parts: `entry` (the size check
  and the empty `Vec`), `entryT` (the allocation), `loop123` (the pushes, by recursion on the powers left) and
  `fin130` (the header moved to the slot).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Field.Powers.Entry
import Rv64mcFaithful.ProofF.Field.Powers.EntryT
import Rv64mcFaithful.ProofF.Field.Powers.Loop
import Rv64mcFaithful.ProofF.Field.Powers.Fin

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared.Contracts (ClmulC PowersC)
open Rv64mc.GenF.Verifier.Field.Powers (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat}

/-- **`powers` meets `PowersC`**, with its 160 bytes of frame above `clmul`'s and `capacity_overflow`'s need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hO : AbortsH env p L.capacityOverflow.idx needC) (hC : ClmulC env p L.clmul.idx needC)
    (hH : HaltH env p L.halt.idx) :
    PowersC env p i (160 + needC) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hHP⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  obtain ⟨g, hAg, -, hτ⟩ := hHP
  have F : Fx env p i L needC top m := ⟨hp, hL, hA, hae, hF, hO, hC, hH, by omega, hal, hW⟩
  have hfin := fin130 F hra hsp hP hk
  exact entry F hsp hAg hτ hst hstop (fun R hn0 hn h2 h13 h19 => entryT F hsp hAg hτ hst hstop
    (fun P R M hI => loop123 F hsp hfin ((regs .x13).toNat - 1) 0 R M (by have := hI.1; omega) hI) R hn0 hn h2 h13
    h19) hfin

end Rv64mc.ProofF.Field.Powers

/-- info: 'Rv64mc.ProofF.Field.Powers.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.Powers.total
