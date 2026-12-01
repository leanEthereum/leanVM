/-
  Rv64mc.Final.HaltsSafelyImage

  `HaltsSafely image` with no hypothesis: `rv64_haltsSafely` (`Final/MainSpecTProof.lean`) at the static-data facts
  `Final/EnvFacts.lean` proves at the image's environment.

  ## Main results

  * `rv64_haltsSafely_image`
-/

import Rv64mc.Final.EnvFacts

namespace Rv64mc

open EnvFacts in
/-- **Every run of the image on an input of fewer than `2^16` words ends at a verdict.** -/
theorem rv64_haltsSafely_image : HaltsSafely image :=
  rv64_haltsSafely hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd
    hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst

end Rv64mc

/-- info: 'Rv64mc.rv64_haltsSafely_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_haltsSafely_image
