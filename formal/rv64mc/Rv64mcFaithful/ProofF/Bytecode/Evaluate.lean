/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate

  **`Bytecode::evaluate` meets `EvaluateC`** (wave B3), over any program holding its template, on the image's
  allocator; and at the faithful image (`total_image`, `eq_kernel` at the image too).

  The run, cut at the labels of `campaign/faithful/maps/bytecode_evaluate.md`: the entry (`Entry`: the size check,
  `Err` with nothing allocated; both `eq_kernel` calls; the frame's constants), the loops (`Loop.outer_loop`) to the
  exit, or the exit at once for an empty zip; the exit (`Exit`: `Ok`, both frees, the epilogue).

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Entry
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Loop
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Multilinear.EqKernelImage
import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mc.GenF.Link.Verifier.Bytecode
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EqKernelC ClmulC)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- **`Bytecode::evaluate` meets `EvaluateC`**, with its `0x1d0` bytes of frame and each callee's need. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hdat : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data)
    {needE needB needC : Nat} (hEK : EqKernelC env p L.eqKernel.idx needE)
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hC : ClmulC env p L.clmul.idx needC)
    (hDe : DeallocSpecTC env p L.deallocate.idx 80) (hnE : 0x1d0 + needE ≤ need) (hnB : 0x1d0 + needB ≤ need)
    (hnC : 0x1d0 + needC ≤ need) (hnD : 0x1d0 + 80 ≤ need) : EvaluateC env p i need := by
  rintro bc bbs pt live own τ Q ret top rest regs m ⟨⟨⟨hx1, hx2⟩, hstk, hst, ⟨⟨rfl, hpre⟩, g, hA, -, hτ⟩, h16⟩, hW⟩
    hstop hk
  have hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat := by omega
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hsl : SlotH live [] top (regs .x10) GenF.Layouts.ResultE.byteSize := hx2 ▸ hpre.1
  have hE : ∀ r M, Ep env live top ret regs m bc pt r M → At p i Q ret top rest 1348 r M :=
    fun r M h => epi hp hL hroom hW h16 hk h
  have hX : ∀ (hs : SizeOk bc pt.length), GoodK bc pt (nZ bc pt) →
      ∀ r M, XC env live top ret regs m (accK bc pt (nZ bc pt)) r M → At p i Q ret top rest 1382 r M :=
    fun hs hg r M h => exit1 hp hL hae hDA hDe (by omega) h16 hW hx2 hsl h fun r' M' h' =>
      exit2 hp hL hae hDe (by omega) h16 hW hx2 hsl (evaluate_some hs) (notFail_of_good hs hg) hE h'
  have h168 := inFrm hroom 18446744073709551168#64 (by decide) (by decide)
  refine entryA hp hL hroom h16 hW hx2 hx1 hst hpre hA hE fun r h52 => ?_
  refine entryB hp hL hEK (by omega) h16 hx2 hpre hstop (fun r M h68 => ?_) h52
    ((Bus.FromElemForms.Mm.mem0 hA hτ hx2 hlim hst hW).stk hx2 hlim h168.1 h168.2) MachineState.getMem_setMem_eq
  refine entryC hp hL hEK (by omega) h16 hx2 hpre hstop (fun r M h78 => ?_) h68
  refine entryD hp hL hroom h16 hx2 hpre hdat (fun r M1 c hO hD hXD => ?_)
    (fun r M hz => hX h78.2.2.1 (by rw [hz]; exact good_zero bc pt) r M) h78
  have hW1 : WindowsH env top M1 := by
    obtain ⟨-, _, _, _, _, -, hM, -⟩ := hXD
    exact hM.2.2.2.2.1
  exact outer_loop hp hL hB hC hW1 (by omega) (by omega) h16
    (fun fr st r' m' h => hstop fr st r' m' ⟨h.1, .inr h.2⟩) hD
    (fun r M hx => hX hD.size hx.2.2.2.1 r M (hx_xc hx2 hlim hx hXD)) _ 0 r M1 rfl hO

open MachineChecked.RiscV.Lift in
/-- **`Bytecode::evaluate` of the faithful image meets `EvaluateC`**, for every `need` at least its generated need,
given the mask `clmul` and `eq_kernel` read among the static data (`eq_kernel` at the image,
`Multilinear.EqKernel.total_image`). -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : GenF.Needs.Verifier.Bytecode.Bytecode.Evaluate ≤ need) :
    EvaluateC env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.Evaluate need := by
  unfold GenF.Needs.Verifier.Bytecode.Bytecode.Evaluate at hn
  exact total hae GenF.Verifier.Bytecode.Bytecode.Evaluate.tmpl_eq GenF.Verifier.Bytecode.Bytecode.Evaluate.wf rfl hd
    (Multilinear.EqKernel.total_image env hae hd le_rfl) (Runtime.Panics.panicBoundsCheck_image env 0)
    (Field.Clmul.total_image env hd le_rfl)
    (Alloc.Deallocate.total_image env le_rfl) (by omega) (by omega) (by omega) (by omega)

end Rv64mc.ProofF.Bytecode.Evaluate

/-- info: 'Rv64mc.ProofF.Bytecode.Evaluate.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bytecode.Evaluate.total

/--
info: 'Rv64mc.ProofF.Bytecode.Evaluate.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bytecode.Evaluate.total_image
