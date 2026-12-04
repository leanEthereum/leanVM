/-
  Rv64mcFaithful.ProofF.Bus.BusLayout

  **`bus_layout` meets `BusLayoutC`** (wave B2), over any program holding its template, on the image's allocator,
  given its callees' contracts; and at the faithful image (`total_image`), where F's `stack_offsets` theorem
  discharges `StackOffsetsC`.

  The run, part by part: `entry` (the saves, the sizes' buffer `S`), `copy` and `blocks` (the sizes), `offs`
  (`stack_offsets`), `place` and `loop2` (the placements' buffer `P`), `free` (the offsets freed), `tables` (the
  tables' buffer `T`), `exit1` (the tables' placements and the result), `exit2` (`S` freed) and `epilogue`.

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Entry
import Rv64mcFaithful.ProofF.Bus.BusLayout.Copy
import Rv64mcFaithful.ProofF.Bus.BusLayout.Ret
import Rv64mcFaithful.ProofF.Multilinear.StackOffsetsImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Link.Verifier.Bus
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- **`bus_layout` meets `BusLayoutC`**, with its 128 bytes of frame above each callee's need. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_1.addr = 0xa0002008#64 ∧
      L.d_ALLOCATOR_2.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_3.addr = 0xa0002008#64 ∧
      L.d_ALLOCATOR_4.addr = 0xa0002008#64)
    (hae : env.alloc = AllocEnv.image) (hF : AffSpecT env p L.allocateFirstFit.idx) {nM nS nD nA : Nat}
    (hM : MemcpyGH env p L.memcpy.idx nM) (hSO : StackOffsetsC env p L.stackOffsets.idx nS)
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hA : AbortsH env p L.assertFailed.idx nA)
    (hC : AbortsH env p L.capacityOverflow.idx 0) (hH : HaltH env p L.halt.idx) (hnM : 128 + nM ≤ need)
    (hnS : 128 + nS ≤ need) (hnD : 128 + nD ≤ need) (hnA : 128 + nA ≤ need) :
    BusLayoutC env p i need := by
  intro fl bl live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hHP⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  obtain ⟨g, hAg, -, hτ⟩ := hHP
  have F : Fx env p i L need Q ret top rest regs m live τ fl bl :=
    { hp, hL, hae, hD, hF, hM := ⟨nM, hM, hnM⟩, hSO := ⟨nS, hSO, hnS⟩, hDe := ⟨nD, hDe, hnD⟩,
      hA := ⟨nA, hA, hnA⟩, hC, hH, hk, hstop, x2 := hsp, stk := hstk, al := hal, win := hW, pre := hP }
  have h111 := fun S bS P bP R M (hC : C111 env live τ top ret regs m fl bl S bS P bP R M) =>
    tables F hC fun T bT R M hC => exit1 F hC fun R M hC => exit2 F hC fun R M hC => epilogue F hC
  have h110 := fun S bS R M (hC : C55 env live τ top ret regs m fl bl S bS R M) =>
    offs F hC fun O oc bO R M hC => place F hC
      (fun P bP R M hC => loop2 F (fun R M hC => free F hC (h111 S bS P bP)) 0 R M hC)
      (fun P bP R M hC => free F hC (h111 S bS P bP)) (h111 S bS)
  exact entry F hAg hτ hra hst (fun S bS R M hC => copy F hC fun S bS R M hC => blocks F hC (h110 S bS))
    fun S bS R M hC => blocks F hC (h110 S bS)

open MachineChecked.RiscV.Lift in
/-- **`bus_layout` of the faithful image meets `BusLayoutC`**, on the image's allocator, for every `need` at least its
own: `stack_offsets` by F's `Multilinear.StackOffsets.total_image`. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Bus.BusLayout ≤ need) :
    BusLayoutC env (liftProg GenF.fns) GenF.Idx.Verifier.Bus.BusLayout need := by
  unfold GenF.Needs.Verifier.Bus.BusLayout at hn
  exact total GenF.Verifier.Bus.BusLayout.tmpl_eq GenF.Verifier.Bus.BusLayout.wf ⟨rfl, rfl, rfl, rfl, rfl⟩ hae
    (Alloc.AllocateFirstFit.total_image env) (Mem.Closure.memcpy_image env (need := 16) le_rfl)
    (Multilinear.StackOffsets.total_image env hae (need := 80) le_rfl)
    (Alloc.Deallocate.total_image env (need := 80) le_rfl)
    (Runtime.Panics.splitOffAssertFailed_image env (need := 48) le_rfl) (Alloc.Halt.capacity_overflow_image env 0)
    (Alloc.Halt.halt_image env) (by omega) (by omega) (by omega) (by omega)

end Rv64mc.ProofF.Bus.BusLayout

/-- info: 'Rv64mc.ProofF.Bus.BusLayout.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.BusLayout.total

/-- info: 'Rv64mc.ProofF.Bus.BusLayout.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.BusLayout.total_image
