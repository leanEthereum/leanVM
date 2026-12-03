/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer

  **`verify_layer` meets `VerifyLayerC`** over any program holding its template (`total_of`), from its callees'
  contracts (`Callees`), the image's allocator, the link's allocator references and static data, and the two lemmas
  track T announces on its transcript: `TranscriptAtH.keep` (`TrKeepT`) and `TranscriptAtH.of_sponge` (`TrSpongeT`).
  It is `total_of_parts` (`VerifyLayer/Parts.lean`) with every part's goal, proved in `VerifyLayer/P*.lean`.

  ## Main results

  * `total_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAC
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAD
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PDiamond
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE0
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE1
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PLadder
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PQ
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PR
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PRet
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS1
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS2
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT1
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PU
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PUV
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PW
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PX
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PY
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PZ

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap
open Rv64mc.GenF.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- **`verify_layer` is total** over any program holding its template, from its callees' contracts and T's
announced `TranscriptAtH.keep` and `TranscriptAtH.of_sponge`. -/
theorem total_of (hTK : TrKeepT) (hTS : TrSpongeT) {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hC : Callees env p L need) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hDA1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64)
    (hDA2 : L.d_ALLOCATOR_2.addr = 0xa0002008#64) (hDA3 : L.d_ALLOCATOR_3.addr = 0xa0002008#64)
    (hD : VlDataAt env L) (hNB : L.d_c264_44b8aa4d.addr.toNat + 264 ≤ env.stackLimit.toNat) :
    VerifyLayerC env p i need :=
  total_of_parts hp hL hC hae hDA hDA1 hDA2 hDA3 hD hNB (gA_of hTK) gP (gQ_of hTK) (gR_of hTK) (gS1_of hTK) gS0
    (gS2_of hTK) gT0 (gT1_of hTK) gE0_proof (gU_of hTK hTS) (gV_of hTK) (gW1_of hTK) (gW2_of hTK) (gX_of hTK)
    (gY_of hTK) (gZ_of hTK) (gZ0_of hTK) (gZ1_of hTK) (gAA_of hTK) (gAB_of hTK) (gAC_of hTK hTS) (gAD_of hTK)
    gE1a_proof gE1b_proof gE1c_proof gE1d_proof gL3_proof gL2_proof gL1_proof gL0_proof gRet_proof

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.total_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.total_of
