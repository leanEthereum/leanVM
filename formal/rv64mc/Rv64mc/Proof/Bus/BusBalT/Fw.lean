/-
  Rv64mc.Proof.Bus.BusBalT.Fw

  **The framework and forms part of `verify_bus_balance` holds** (`fw_ok : FwT`, the statement `Total.lean` takes as
  `hfw`): from `BInv` at instruction 364 to `LInv 0` at the side loop's head (477), or the guest's abort, through
  `fw1_ok` (the framework closures, to 409), `fw2_ok` (the forms, to 428) and `fw3_ok` (the sides' records). Its
  hypotheses: the four callees' contracts (`gpow`, `closure#2`, `from_elem::<Form>`, and `from_elem::<Vec<Form>>`'s
  second contract `FromElemVecFormFreshT`), each with `1152` bytes of stack beyond its own, and side 2's static
  weights at `d_c16_4cbbd8ca` in a window and aligned (`hst`, a fact about the image's static data).

  ## Main results

  * `fw_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Fw3
import Rv64mc.Proof.Bus.BusBalT.Total

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`FwT` from the four callees' contracts and side 2's static weights' window.** -/
theorem fw_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needF needE needV : Nat} (hn : 1152 ≤ need) (hnG : 1152 + needG ≤ need)
    (hnF : 1152 + needF ≤ need) (hnE : 1152 + needE ≤ need) (hnV : 1152 + needV ≤ need)
    (hgp : Layout.GpowT.specT env p L.gpow.idx needG) (hfc : FrameworkT.specT env p L.closure2.idx needF)
    (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx needE)
    (hfv : Layout.FromElemVecFormFreshT.SpecT env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needV)
    (hst : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0) :
    FwT env p i need := by
  intro Q ret top rest regs m hstop hstk h16 hW hC hnext
  exact fw1_ok env p i L hp hL hnG hnF hgp hfc hstop hstk h16 hW hC
    (fw2_ok env p i L hp hL hnE hnV hfe hfv hstop hstk h16 hW hC
      (fw3_ok env p i L hp hL hst hn hstk h16 hW hC hnext))

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.fw_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.fw_ok
