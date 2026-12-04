/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms

  **`<Vec<Form> as SpecFromElem>::from_elem` meets `FromElemFormsC`** (wave B2), over any program holding its
  template, on the image's allocator; and at the faithful image (`total_image`).

  The run, cut at the labels of `FromElemForms/Cuts.lean`: the entry (`entry`); for `n = 0` the element's drop
  (`drop`: each form's terms' buffer, then the element's, through `deallocate`) and the empty result; otherwise the
  rows' buffer, then for `k = 0` the empty rows (`fill`), else the clones (`rows`: the outer loop, each row's buffer
  by the inner loop and its header by `rowEnd`), and the element moved into the last row with the result's header
  (`tail`).

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Entry
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Fill
import Rv64mcFaithful.ProofF.Bus.FromElemForms.RowEnd
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Tail
import Rv64mcFaithful.ProofF.Bus.FromElemForms.DropEnd
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- **`from_elem::<Vec<Form>>` meets `FromElemFormsC`**, with its 240 bytes of frame and `deallocate`'s `nD`. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_1.addr = 0xa0002008#64 ∧
      L.d_ALLOCATOR_2.addr = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) {nD : Nat} (hDe : DeallocSpecTC env p L.deallocate.idx nD)
    (hn : 240 + nD ≤ need) (hH : HaltH env p L.halt.idx) : FromElemFormsC env p i need := by
  rintro fs be live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, ⟨hpre, g, hA, hown, hτ⟩, hal⟩, hw⟩
    hstop hk
  obtain rfl := hpre.1
  have F : Fx env p i L need Q ret top rest regs m live τ fs own :=
    ⟨hp, hL, hae, hD, hF, ⟨nD, hDe, hn⟩, hH, hk, hstop, he2, hstk, hal, hw, hpre, hown⟩
  exact entry F hA hτ he1 hst (fun R M h => drop F hA hst h)
    (fun B R M h => rows F (fun cs R M h' => tail F h' rfl) 0 [] R M h)
    (fun B R M hk0 h => fill F (fun R M h' => tail F h' hk0.symm) 0 R M h) (fun B R M h => tail F h rfl)

open MachineChecked.RiscV.Lift in
/-- **`from_elem::<Vec<Form>>` of the faithful image meets `FromElemFormsC`**, for every `need` at least its
generated need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal ≤ need) :
    FromElemFormsC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal
      need :=
  total hae GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.tmpl_eq
    GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal.wf ⟨rfl, rfl, rfl⟩
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Deallocate.total_image env (need := 80) le_rfl)
    (by unfold GenF.Needs.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal at hn; omega)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Bus.FromElemForms

/-- info: 'Rv64mc.ProofF.Bus.FromElemForms.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.FromElemForms.total

/--
info: 'Rv64mc.ProofF.Bus.FromElemForms.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.FromElemForms.total_image
