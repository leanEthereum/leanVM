/-
  Rv64mcFaithful.ProofF.Main.ClosedImage

  **`main` of the faithful image meets `MainC` from environment facts only**: `Main.total_image` with its `WalkC`
  hypothesis discharged by `Walk.total_image`, at `walk`'s generated stack need. `MainC` assumes the image's
  allocator (`env.alloc = AllocEnv.image`), which `Walk.total_image` takes as `hae`. The `Option` niche bound
  `0x0555…` that `main` loads is `TablesData`'s last word, so it is not a separate hypothesis.

  Every fact is satisfiable together with `WindowsH`: `FinalF.mainC_envF` proves them all of the faithful image's
  environment.

  ## Main results

  * `closed_image`: `MainC` at the image, from environment facts only
-/

import Rv64mcFaithful.ProofF.Main.TotalImage
import Rv64mcFaithful.ProofF.Walk.TotalImage

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.ProofF.Shared
open GenF.Verifier.Layout.BuildLayout (d_c8_14ca7de5_words d_c96_da3654e1_words
  d_c48_a47cc263_words d_c32_26fb1651_words d_c32_20f51232_words d_c32_f1efd351_words d_c216_55964384_words)

/-- **`main` of the faithful image meets `MainC`**, for every stack of at least `GenF.Needs.Main` bytes, from
environment facts only: `total_image`'s (`TAG`'s two words, `keccak_f`'s tables, an 8-aligned stack limit, the
paths' capacity bound `0x0249…`) and `Walk.total_image`'s (see there). -/
theorem closed_image (env : EnvH) (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data)
    (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data) (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    (hd2 : (0xa0000330#64, 0x0249249249249249#64) ∈ env.data)
    (hd8 : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data)
    (hda : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ env.data) (hT : TablesData env)
    (dDB : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c8_14ca7de5.addr d_c8_14ca7de5_words)
    (dDT : DataWords env 0xa0000680#64 Layout.BuildLayout.dtW)
    (dCC : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c96_da3654e1.addr
      (d_c96_da3654e1_words GenF.Verifier.Layout.BuildLayout.link))
    (dW : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c48_a47cc263.addr d_c48_a47cc263_words)
    (dC0 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_26fb1651.addr d_c32_26fb1651_words)
    (dC3 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_20f51232.addr d_c32_20f51232_words)
    (dC4 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c32_f1efd351.addr d_c32_f1efd351_words)
    (dC5 : DataWords env GenF.Verifier.Layout.BuildLayout.link.d_c216_55964384.addr d_c216_55964384_words)
    (hd16 : DataWords env 0xa0000420#64 GenF.Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)
    (hd96 : DataWords env 0xa00012b8#64 GenF.Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)
    (hdN : DataWords env 0xa0000a08#64 GenF.Verifier.Bus.TableSumcheck.d_c48_401b839e_words)
    (hlt : Keccak.LinearTranspose.LtData env) (hVD : Keccak.VerifyLayer.VlData env)
    (htabS : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), Whir.SampleQueries.tabW[k]) ∈ env.data)
    (htabM : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), Transcript.Merkle.tabW[k]) ∈ env.data)
    (hcfg : ∀ q ∈ Whir.DeriveConfig.data, q ∈ env.data) {need : Nat} (hn : GenF.Needs.Main ≤ need) :
    MainC env (liftProg GenF.fns) GenF.Idx.Main need := fun he =>
  total_image env htag0 htag1 hdata hsl hT.2.2.2.2.2.2.2.2.2 hd2 hn
    (Walk.total_image env he hdata hsl hd8 hda hT dDB dDT dCC dW dC0 dC3 dC4 dC5 hd16 hd96 hdN hlt hVD htabS htabM
      hcfg le_rfl) he

/-- info: 'Rv64mc.ProofF.Main.closed_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closed_image

end Rv64mc.ProofF.Main
