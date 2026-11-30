/-
  Rv64mc.Proof.Bus.BusBalBC.B

  **Part B of `verify_bus_balance`'s no-abort proof over a join parameter `J`** reading only the claims' words
  (`KeepJ`), from `C2InvB` at instruction 266 to `LInvB0` at the side loop's head (477): `BusBalB.PB.partBM`'s chain
  of runs with `J` carried through every join (`bs1G_ok`, `bs2aG_ok`, `bs2bG_ok`, `fw1G_ok`, `fw2G_ok`, `fw3G_ok`).
  `C2InvB` carries `MemLen`, which `partBM` takes besides.

  ## Main results

  * `partBG`
-/

import Rv64mc.Proof.Bus.BusBalBC.B1
import Rv64mc.Proof.Bus.BusBalBC.B2a
import Rv64mc.Proof.Bus.BusBalBC.B2b
import Rv64mc.Proof.Bus.BusBalBC.BF1
import Rv64mc.Proof.Bus.BusBalBC.BF2
import Rv64mc.Proof.Bus.BusBalBC.BF3

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Bus.BusBalB (ErrPc)
open Rv64mc.Proof.Bus.BusBalB.PB
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **Part B of `verify_bus_balance` with no abort, `J` carried**, from its callees' no-abort contracts with their
    heap use and the two static slices' windows (`eq_factors`, side 2's weights). -/
theorem partBG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needN needS needC needK needD needM needE needG needF needFe needFv : Nat}
    (hn : 1152 ≤ need) (hnN : 1152 + needN ≤ need) (hnS : 1152 + needS ≤ need) (hnC : 1152 + needC ≤ need)
    (hnK : 1152 + needK ≤ need) (hnD : 1152 + needD ≤ need) (hnM : 1152 + needM ≤ need)
    (hnE : 1152 + needE ≤ need) (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need)
    (hnFe : 1152 + needFe ≤ need) (hnFv : 1152 + needFv ≤ need)
    (hns : NsW env p L.nextScalar.idx needN) (hsc : ScW env p L.sumcheck.idx needS)
    (hcat : CsW env p L.concat.idx needC) (hek : EkW env p L.eqKernel.idx needK) (hdt : DtW env p L.dot.idx needD)
    (hem : MuW env p L.mul.idx needM) (hev : EvW env p L.bytecode_Evaluate.idx needE)
    (hgp : GpW env p L.gpow.idx needG) (hfc : FcW env p L.closure2.idx needF)
    (hfe : FeW env p L.form_AsSpecFromElem_FromElemGlobal.idx needFe)
    (hfv : FvWL env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needFv)
    (hst : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    (hst2 : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0) :
    PartBG env p i need := by
  intro Q ret top rest regs m J hKJ hstk h16 hW hC hCB herr hnext R M ⟨hI, hJ⟩
  exact bs1G_ok env p i L hp hL hnN hnS hns hsc hst hKJ hstk h16 hW hC hCB
    (fun pc R M h hx => herr pc (by unfold ErrPc; omega) R M hx)
    (bs2aG_ok env p i L hp hL hnN hnC hns hcat hKJ hstk h16 hW hC hCB (herr 298 (by unfold ErrPc; omega))
    (bs2bG_ok env p i L hp hL hnK hnD hnM hnE hek hdt hem hev hKJ hstk h16 hW hC hCB
      (fun pc R M h hx => herr pc (by unfold ErrPc; omega) R M hx)
    (fw1G_ok env p i L hp hL hnG hnF hgp hfc hKJ hstk h16 hW hC hCB
    (fw2G_ok env p i L hp hL hnFe hnFv hfe hfv hKJ hstk h16 hW hC hCB
    (fw3G_ok env p i L hp hL hst2 hn hKJ hstk h16 hW hC hnext))))) R M ⟨⟨hI, hI.2.2.2.2.2.2⟩, hJ⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.partBG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.partBG
