/-
  LeanVM.Compiler.Complete.OfCheckF

  The completeness checks of a placed function, from the fast check.
-/

module

public import LeanVM.Compiler.Complete.OfCheck
public import LeanVM.Compiler.Check.Complete.Fast.FinalF

/-!
# The completeness checks, from the fast check

`cplChecked_of_checkF`: a placed function whose places are a table passes the completeness checks (`CplChecked`) if its
temporaries' cells are apart (`tmpsApartB`) and `Fast.checkF` accepts it, evaluated by the kernel with `fgivenOf`: the
function's table of places, a table of its defining instructions, and the rest read from the program's loop table and
jump tables. The table of instructions is an aid: a wrong one accepts nothing more. `cplChecked_of_slow` is the same for
a function checked in pieces, whose pieces give `checkC`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Core
open LeanVM.Compiler.CheckC (GivenOk checkC)
open LeanVM.Compiler.CheckC.Fast (FGiven Tabs checkF checkC_of_checkF)

@[expose] public section

/-- What the fast check is given of the function `g`: its places `t`, its defining instructions `tb`, and all that the
program's loop table and jump tables say of it. -/
noncomputable def fgivenOf (loops : Loops) (tables : Tables) (g : FnId) (t : PlaceTable) (tb : Tabs) : FGiven where
  P := t
  tb := tb
  reg f := (loops[f]?).any (·.registered)
  shared := tables.shared
  kcs := (constsOf loops g).map fun y => (y.1, limbsOf y.2)

variable {loops : Loops} {tables : Tables} {tf : TracedFn} {pf : Placed} {t : PlaceTable} {tb : Tabs}

theorem givenOk_slow (hl : pf.locs = t.locs) :
    GivenOk loops tables tf pf (fgivenOf loops tables tf.core.id t tb).slow :=
  ⟨fun v l h => by rw [hl, t.locs_get]; exact h, fun _ h => h, fun h => h, fun _ h => h, fun _ h => h⟩

/-- **The completeness checks of a function whose places are the table `t`**, from `checkC`. -/
theorem cplChecked_of_slow (hta : tmpsApartB tf pf = true) (hl : pf.locs = t.locs)
    (h : checkC (fgivenOf loops tables tf.core.id t tb).slow tf.core pf.fn = true) : CplChecked loops tables tf pf :=
  ⟨hta, _, givenOk_slow hl, h⟩

/-- **The completeness checks of a function whose places are the table `t`**, from the fast check. -/
theorem cplChecked_of_checkF (hta : tmpsApartB tf pf = true) (hl : pf.locs = t.locs)
    (h : checkF (fgivenOf loops tables tf.core.id t tb) tf.core pf.fn = true) : CplChecked loops tables tf pf :=
  cplChecked_of_slow hta hl (checkC_of_checkF h)

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.cplChecked_of_checkF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.cplChecked_of_checkF
