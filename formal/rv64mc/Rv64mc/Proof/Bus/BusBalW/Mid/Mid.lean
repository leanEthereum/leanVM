/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Mid

  **The middle of `verify_bus_balance`'s functional proof** (instructions 266 to 477), `Joins.MidH`, from its parts
  over the template, the callees' contracts as hypotheses: the bytecode's share (`bs1_okF`, `bs2a_okF`), its check
  (`bs2b_okF`), the framework closures (`fw1_okF`), the forms (`fw2_okF`), the sides' records (`fw3_okF`).

  ## Main results

  * `mid_okH`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Bs1
import Rv64mc.Proof.Bus.BusBalW.Mid.Fw3

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The middle** (`MidH`): from `C2InvFB` (instruction 266) to `LInvH 0` (477). -/
theorem mid_okH (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needS needC needK needD needM needE needG needF needFE needFV : Nat}
    (hnN : 1152 + needN ≤ need) (hnS : 1152 + needS ≤ need) (hnC : 1152 + needC ≤ need)
    (hnK : 1152 + needK ≤ need) (hnD : 1152 + needD ≤ need) (hnM : 1152 + needM ≤ need)
    (hnE : 1152 + needE ≤ need) (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need)
    (hnFE : 1152 + needFE ≤ need) (hnFV : 1152 + needFV ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needN)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needS)
    (hcat : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hdt : Multilinear.DotLenT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hev : Bytecode.EvaluateW.FnT env p L.bytecode_Evaluate.idx needE)
    (hgp : Layout.GpowT.specT env p L.gpow.idx needG) (hfc : FrameworkW.FnT env p L.closure2.idx needF)
    (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx needFE)
    (hfv : FvL env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needFV)
    (hst : EqStatic env L)
    (hstW : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    (hWS : WStatic env L)
    (hst2 : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0) :
    MidH env p i need := by
  intro a Q ret top rest regs m hcm hnext
  exact bs1_okF env a p i L hp hL hnN hnS hns hnsP hsc hst hstW hcm
    (bs2a_okF env a p i L hp hL hnN hnC hns hnsP hcat hcm
    (bs2b_okF env a p i L hp hL hnK hnD hnM hnE hek hdt hem hev hcm
    (fw1_okF env a p i L hp hL hnG hnF hgp hfc hcm
    (fw2_okF env a p i L hp hL hnFE hnFV hfe hfv hcm
    (fw3_okF env a p i L hp hL hst2 hWS (by omega) hcm hnext)))))

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.mid_okH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.mid_okH
