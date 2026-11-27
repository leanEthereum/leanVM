/-
  Rv64mc.Table.LayoutT7a7

  Wave 7, track T1, batch 7: the second total contract of `Table::count_columns` (`CountColumnsWinT`, the returned
  slice readable) at the image, from its static table's words (`InData`), the partial proof's `CountColumnsData`
  and the slices' words in the static data (`CountColumnsIn`), three environment facts.

  ## Main results

  * `countColumnsWin`
-/

import Rv64mc.Proof.Layout.CountColumnsWinT
import Rv64mc.Table.RuntimeT
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.LayoutT7a7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

theorem countColumnsWin (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    CountColumnsWinT.SpecT env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns
      Needs.Verifier.Layout.Table.CountColumns :=
  CountColumnsWinT.total env _ _ _ Verifier.Layout.Table.CountColumns.tmpl_eq hin hd hcc
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide)) Verifier.Layout.Table.CountColumns.wf

end Rv64mc.Table.LayoutT7a7

/-- info: 'Rv64mc.Table.LayoutT7a7.countColumnsWin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7a7.countColumnsWin
