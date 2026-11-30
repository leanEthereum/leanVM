/-
  Rv64mc.Proof.Bus.OnStackBound

  `OnStackW.Bound`, the windowed `on_stack` contract's one obligation on the layout, holds of every layout
  `build_layout` returns: it is `LayoutOk.vars` restated over list membership (`of_layoutOk`), and `LayoutOk` is
  proved of `Model.buildLayoutRust`'s value (`LayoutOkModel.buildLayoutRust_ok`).

  ## Main results

  * `of_layoutOk`, `of_buildLayout`
-/

import Rv64mc.Proof.Bus.OnStackW
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.Bus.OnStackBound

open Rv64mc.Proof.Bus.OnStackW Rv64mc.Proof.Layout.LayoutOkB

/-- **`LayoutOk` gives `Bound`**: every committed placement's `variables` is at most `stack_log`. -/
theorem of_layoutOk {l : Model.LayoutRust} (h : LayoutOk l) : Bound l := by
  intro q hq pl hpl
  subst hpl
  obtain ⟨c, hc, he⟩ := List.mem_iff_getElem.1 hq
  exact h.vars c pl (by rw [List.getElem?_eq_getElem hc, he])

/-- **Every layout `build_layout` returns satisfies `Bound`**, for six tables' row counts. -/
theorem of_buildLayout {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : Bound l :=
  of_layoutOk (Layout.LayoutOkModel.buildLayoutRust_ok h hrows)

/-- info: 'Rv64mc.Proof.Bus.OnStackBound.of_buildLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms of_buildLayout

end Rv64mc.Proof.Bus.OnStackBound
