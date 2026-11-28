/-
  Rv64mc.Table.LayoutP8P5g

  Functional contracts at the image (wave 8, track P5, batch 7): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `specExtendFormF`, `specExtendFormW`: `Vec<Form>::spec_extend` from a slice clones its source's `Form`s (given
    its bound's word in the static data)
-/

import Rv64mc.Table.FormT6c
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Proof.Layout.SpecExtendFormF

namespace Rv64mc.Table.LayoutP8P5g

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend` (function 202) clones its source, total,
    given its bound's word in the static data. -/
theorem specExtendFormF (hd : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    SpecExtendFormF.SpecF env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  SpecExtendFormF.totalF env _ _ Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.tmpl_eq
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.wf hd (by decide) (by decide) (by decide)
    (by decide) (Table.AllocT.reserveForm env hnext hend) (Table.RuntimeT.alloc env hnext hend)
    (Table.LayoutP8P5c.cloneUsizeF env hnext hend) (Table.RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem specExtendFormW (hd : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    SpecExtendFormF.specW env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  SpecExtendFormF.ofF (specExtendFormF env hnext hend hd)

end Rv64mc.Table.LayoutP8P5g

/-- info: 'Rv64mc.Table.LayoutP8P5g.specExtendFormF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.specExtendFormF

/-- info: 'Rv64mc.Table.LayoutP8P5g.specExtendFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.specExtendFormW
