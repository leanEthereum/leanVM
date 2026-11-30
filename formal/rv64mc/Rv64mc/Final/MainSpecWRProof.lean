/-
  Rv64mc.Final.MainSpecWRProof

  **The headline theorems with no hypothesis.** `verify_execution`'s combined contract (`Proof.WalkC.specAlCWB`) holds
  at the image (`Table.WalkP8P11.verifyExecutionCW`, track P11) at the environment facts of `Final/EnvFacts.lean` and
  `Final/EnvFactsP11.lean`. With it, `Table.MainP8P12.mainWR` gives `MainSpecWR` at the image (`mainSpecWR_image`),
  so `rv64_safeVerdict_wr` and `rv64_boolVerdict_wr` (`Final/HeadlineWR.lean`) give `SafeVerdict image`
  (`rv64_safeVerdict_image`) and `BoolVerdict image` (`rv64_boolVerdict_image`). `mainWRT_image` is `main` on a
  decodable input of fewer than `maxInputWords` words: it returns, never aborts, with `a0` equal to `0` or `1`, and `0`
  exactly where the Model accepts. The names `rv64_safeVerdict`, `rv64_boolVerdict` are taken by the conditional
  theorems of `Final/Headline.lean`, which stay.

  ## Main results

  * `verifyExecutionCW_image`, `mainWRT_image`, `mainSpecWR_image`, `rv64_safeVerdict_image`, `rv64_boolVerdict_image`
-/

import Rv64mc.Final.HeadlineWR
import Rv64mc.Final.EnvFactsP11
import Rv64mc.Table.MainP8P12
import Rv64mc.Table.WalkP8P11

namespace Rv64mc

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof Rv64mc.Table EnvFacts

/-- **`verify_execution`'s combined contract at the image**, with no hypothesis. -/
theorem verifyExecutionCW_image :
    WalkC.specAlCWB env (liftProg fns) Idx.Verifier.VerifyExecution Needs.Verifier.VerifyExecution :=
  WalkP8P11.verifyExecutionCW env rfl rfl (by decide) hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1
    hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst hhi hz hwb hz11
    hz4

/-- **`main` on a decodable input of fewer than `maxInputWords` words at the image**: it returns with no abort,
    `a0` is `0` or `1`, and `a0 = 0` exactly where the input decodes and the Model accepts (`MainW.MainAcc`). -/
theorem mainWRT_image (words : List Word) (hlen : words.length < maxInputWords) (hd : decodeInput words ≠ none) :
    HoldsT env (liftProg fns) Start.link.main.idx need (MainPre env words) (MainW.MainPostW words)
      (Stop := fun _ _ _ _ => False) :=
  HoldsT.mono_need (MainP8P12.mainWRT env rfl rfl (by decide) hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf
    hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst
    verifyExecutionCW_image words hlen hd) (by decide)

/-- **`main`'s windowed functional contract on the headline's inputs at the image**, with no hypothesis. -/
theorem mainSpecWR_image : MainSpecWR env (liftProg fns) Start.link.main.idx need := fun words hlen =>
  Holds.mono_need (MainP8P12.mainWR env rfl rfl (by decide) hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf
    hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst
    verifyExecutionCW_image words hlen) (by decide)

/-- **The headline**, with no hypothesis: on every input of fewer than `maxInputWords` words the loaded image halts
    with exit code `0`, `1` or `2`, and `0` only on an input that decodes to a proof the verifier accepts. -/
theorem rv64_safeVerdict_image : SafeVerdict image :=
  rv64_safeVerdict_wr mainSpecWR_image

/-- **The targeted headline**, with no hypothesis: `SafeVerdict`, and exit code `2` only on an input that does not
    decode. -/
theorem rv64_boolVerdict_image : BoolVerdict image :=
  rv64_boolVerdict_wr mainSpecWR_image

end Rv64mc

/-- info: 'Rv64mc.verifyExecutionCW_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.verifyExecutionCW_image

/-- info: 'Rv64mc.mainWRT_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.mainWRT_image

/-- info: 'Rv64mc.mainSpecWR_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.mainSpecWR_image

/-- info: 'Rv64mc.rv64_safeVerdict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_safeVerdict_image

/-- info: 'Rv64mc.rv64_boolVerdict_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.rv64_boolVerdict_image
