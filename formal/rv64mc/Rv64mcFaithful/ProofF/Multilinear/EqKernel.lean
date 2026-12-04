/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel

  **`verifier::multilinear::eq_kernel` meets `EqKernelC`** over any program holding its template, on the image's
  allocator with the class mask in the data, from the contracts of `capacity_overflow`, `allocate_first_fit`,
  `memset`, `Scaler::new`, `Scaled::mul`, `deallocate`, `slice_index_fail`, `panic_fmt` and `halt`. The parts
  (`EqKernel/Parts.lean`): `entry`, `head`, `tab`, `spread`, `inner`, `latch`, `ret`.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Entry
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Head
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Tab
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Spread
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Inner
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Latch
import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Ret

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EqKernelC)
open Rv64mc.ProofF.Multilinear.ScalerNew (ScalerNewC)
open Rv64mc.ProofF.Field.ScaledMul (ScaledMulC)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.BytecodeNew (MemsetH)
open Rv64mc.GenF.Verifier.Multilinear.EqKernel (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **`eq_kernel` meets `EqKernelC`**, with its `0x220` bytes of frame above `Scaler::new`'s `208`. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hDA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hCO : AbortsH env p L.capacityOverflow.idx 0)
    (hA : AffSpecT env p L.allocateFirstFit.idx) (hMs : MemsetH env p L.memset.idx 0)
    (hN : ScalerNewC env p L.new.idx 208) (hM : ScaledMulC env p L.mul.idx 112)
    (hD : DeallocSpecTC env p L.deallocate.idx 80) (hSI : AbortsH env p L.sliceIndexFail.idx 0)
    (hPF : AbortsH env p L.panicFmt.idx 0) (hH : HaltH env p L.halt.idx)
    (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) {need : Nat} (hn : 752 ≤ need) :
    EqKernelC env p i need :=
  total_of_parts entry head tab spread inner latch ret fun _ _ hW hal hroom =>
    ⟨hp, hL, hae, hDA, hCO, hA, hMs, hN, hM, hD, hSI, hPF, hH, hdat, by omega, by omega, by omega, hal, hW⟩

end Rv64mc.ProofF.Multilinear.EqKernel

/-- info: 'Rv64mc.ProofF.Multilinear.EqKernel.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.EqKernel.total
