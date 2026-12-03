/-
  Rv64mcFaithful.ProofF.Field.ESumChain

  **`<E>::sum::<Chain<IntoIter<E>, IntoIter<E>>>` meets `ESumChainC`** (`Shared/Contracts/Field.lean`) over any
  program holding its template, on the image's allocator, from `HoleList::deallocate`'s contract (`DeallocSpecTC`);
  and at the faithful image (`total_image`, with `Deallocate.total_image`).

  The proof composes the parts: the entry and half `a` (`ESumChainHalfA.lean`: `entry`, `loop1`, `free1`), then
  half `b` and the epilogue (`ESumChainParts.lean`: `mid`, `loop2`, `free2`, `epi`). The sum of both halves is
  `Model.eSum` of their concatenation by `List.foldl_append`.

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Field.ESumChainHalfA
import Rv64mc.GenF.Link.Verifier.Field.E
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Field.ESumChain

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE (Link tmpl)

/-- **`E::sum<Chain>` meets `ESumChainC`**, with its 64 bytes of frame above `deallocate`'s `needD`. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i needD : Nat} {L : Link} (hae : env.alloc = AllocEnv.image)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hA1 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needD) : ESumChainC env p i (64 + needD) := by
  intro xs ys ba bb live own τ Q ret top rest regs m hpre _ hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : Fx env p i L needD top m := ⟨hp, hL, hA, hA1, hD, hae, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have e : Model.eSum (xs.getD [] ++ ys.getD []) = (ys.getD []).foldl Model.eAdd (Model.eSum (xs.getD [])) :=
    List.foldl_append
  exact entry F hsp hP hH hst fun r M hX hB h18 h8 hHS =>
    mid F hP.2.2.1 (fun r' M' hX' h18' h8' hHS' =>
      epi (acc := Model.eSum (xs.getD [] ++ ys.getD [])) F hlive hra hsp hk hX' (by rw [e]; exact h18')
        (by rw [e]; exact h8') hHS') hX hB h18 h8 hHS

open MachineChecked.RiscV.Lift in
/-- **`E::sum<Chain>` of the faithful image meets `ESumChainC`**, on the image's allocator, for every `need` at least
its own (`GenF.Needs`' 144), with `deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat} (hn : 144 ≤ need) :
    ESumChainC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.SumChainIntoIterEIntoIterE need := by
  have h := total (needD := need - 64) hae GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE.tmpl_eq
    GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE.wf
    (GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE.wf.d_ALLOCATOR.trans rfl)
    (GenF.Verifier.Field.E.SumChainIntoIterEIntoIterE.wf.d_ALLOCATOR_1.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env (by omega))
  rwa [show 64 + (need - 64) = need by omega] at h

end Rv64mc.ProofF.Field.ESumChain

/-- info: 'Rv64mc.ProofF.Field.ESumChain.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.ESumChain.total

/--
info: 'Rv64mc.ProofF.Field.ESumChain.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.ESumChain.total_image
