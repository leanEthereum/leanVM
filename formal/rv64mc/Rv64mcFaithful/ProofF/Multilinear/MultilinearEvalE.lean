/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE

  **`verifier::multilinear::multilinear_eval::<E>` meets `MultilinearEvalEC`** over any program holding its
  template, on the image's allocator with the class mask in the data, from the contracts of `allocate_first_fit`,
  `Scaler::new`, `Scaled::mul`, `deallocate`, `panic_bounds_check` and `halt`. The parts
  (`MultilinearEvalE/Parts.lean`): `entry`, `head`, `tab`, `spread`, `inner`, `latch`, `fin`, `ret`.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Entry
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Head
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Tab
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Spread
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Inner
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Latch
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Fin
import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Ret

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (MultilinearEvalEC)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerNewC)
open Rv64mc.ProofF.Field.ScaledMul (ScaledMulC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Multilinear.MultilinearEvalE (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **`multilinear_eval::<E>` meets `MultilinearEvalEC`**, with its `0x260` bytes of frame above `Scaler::new`'s
`208`. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hDA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hae : env.alloc = AllocEnv.image)
    (hA : AffSpecT env p L.allocateFirstFit.idx) (hN : ScalerNewC env p L.new.idx 208)
    (hM : ScaledMulC env p L.mul.idx 112) (hD : DeallocSpecTC env p L.deallocate.idx 80)
    (hPB : AbortsH env p L.panicBoundsCheck.idx 0) (hH : HaltH env p L.halt.idx)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 816 ≤ need) :
    MultilinearEvalEC env p i need :=
  total_of_parts entry head tab spread inner latch fin ret fun _ _ hW hal hroom =>
    ⟨hp, hL, hae, hDA, hA, hN, hM, hD, hPB, hH, hdat, by omega, by omega, by omega, hal, hW⟩

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/--
info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.total
