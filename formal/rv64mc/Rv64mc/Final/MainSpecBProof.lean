/-
  Rv64mc.Final.MainSpecBProof

  `MainSpecB` at the image with no hypothesis (`mainSpecB_image`): on an input that does not decode, `MainSpecT`
  (`mainSpecT_image` at the static-data facts of `Final/EnvFacts.lean`) stops only with `a0 = 2`, which `MainStopB`
  then allows; on an input that decodes, `Table.BoolB3h.mainB` (no stopping set) at the same facts, raised to
  `Final`'s `need`. Joined by `MainB.mainSpecB_of`. So `rv64_boolVerdict_w`'s second hypothesis is discharged:
  `rv64_boolVerdict_of_w` gives `BoolVerdict image` from `MainSpecW` alone.

  ## Main results

  * `mainSpecB_image`, `rv64_boolVerdict_of_w`
-/

import Rv64mc.Final.EnvFacts
import Rv64mc.Final.HeadlineW
import Rv64mc.Table.BoolB3h

namespace Rv64mc

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Table EnvFacts

/-- **`main` aborts only on an input that does not decode**, at the image. -/
theorem mainSpecB_image : MainSpecB env (liftProg fns) Start.link.main.idx need :=
  MainB.mainSpecB_of
    (mainSpecT_image hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv
      hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst)
    fun words hlen hd => HoldsT.mono_need (BoolB3h.mainB env rfl rfl (by decide) hk hc hdata hdk hdb hdc hds hm0 hm1
      ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho
      hmagic hq hmt hst words hlen hd) (by decide)

/-- **The targeted headline from `main`'s windowed contract alone.** -/
theorem rv64_boolVerdict_of_w (hmain : MainSpecW env (liftProg fns) Start.link.main.idx need) : BoolVerdict image :=
  rv64_boolVerdict_w hmain mainSpecB_image

end Rv64mc

/-- info: 'Rv64mc.mainSpecB_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.mainSpecB_image

/-- info: 'Rv64mc.rv64_boolVerdict_of_w' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_boolVerdict_of_w
