/-
  Rv64mcFaithful.ProofF.Field.EMul

  **`<E as Mul>::mul` meets `EMulC`** over any program holding its template, from `clmul`'s `ClmulC`; and at the
  faithful image (`total_image`).

  The three products go through `ClmulC` (with `keepAbove`, so that the saved registers read back through the
  calls); `reduce` is inlined, without the high words' top-bit terms the compiler knows are zero. Each limb closes by
  `eMul_eq_halves`, `field_norm` and `ac_rfl` (`Shared/Lemmas/FieldBlocks.lean`).

  ## Main results

  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mc.GenF.Link.Verifier.Field.E
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.EMul

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ClmulC EMulC)
open Rv64mc.GenF.Verifier.Field.E.AsMul.Mul (Link tmpl)

set_option rv_sym.heap true in
/-- **`E::mul` meets `EMulC`**, with its 80 bytes of frame above `clmul`'s need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) (hn : 80 + needC ≤ need) :
    EMulC env p i need := by
  have hC' := keepAbove hC
  rv_autoTH hp with [hL] using [hC']
  · have f1 : FrameW _ _ _ := hret1_14
    have f2 : FrameW _ _ _ := hret2_14
    have f3 : FrameW _ _ _ := hret3_14
    show FrameW _ _ _
    rv_frameTH
    all_goals simp only [hpre_2]; exact stackW_sub 80 rfl (by omega)
  all_goals
    rw [eMul_eq_halves]
    field_norm
    ac_rfl

open MachineChecked.RiscV.Lift in
/-- **`E::mul` of the faithful image meets `EMulC`**, for every `need` at least its own (`GenF.Needs`' 240), given
`clmul`'s class mask in `env.data`. -/
theorem total_image (env : EnvH) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) {need : Nat}
    (hn : 240 ≤ need) :
    EMulC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.AsMul.Mul need :=
  total GenF.Verifier.Field.E.AsMul.Mul.tmpl_eq GenF.Verifier.Field.E.AsMul.Mul.wf
    (Clmul.total_image env hd le_rfl) hn

end Rv64mc.ProofF.Field.EMul

/-- info: 'Rv64mc.ProofF.Field.EMul.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.EMul.total_image

/-- info: 'Rv64mc.ProofF.Field.EMul.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Field.EMul.total
