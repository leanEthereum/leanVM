/-
  Rv64mc.Proof.Bus.BusBalBS.A

  **Part A of `verify_bus_balance`'s fifth no-abort proof** (`BusBalBS.PartAS`): `BusBalBS.partAS` with the claims'
  points apart from their buffer carried beside the claims (`cl1_okS`, `pa_okS`, `pb_okS`, `pc_okS`, `pd_okS`, and
  `pe_okG` over `JCl` and `SP`), under the same callee contracts.

  ## Main results

  * `partAS`
-/

import Rv64mc.Proof.Bus.BusBalBS.A2e

namespace Rv64mc.Proof.Bus.BusBalBS

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PA
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusBalBC
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **Part A of `verify_bus_balance` with no abort, with the claims apart from their buffer**, from the callees'
    no-abort contracts of `BusBalB.PA.partA`. -/
theorem partAS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needGB needGC needSa needSm needK needN needNs needT needFr needC needG needI : Nat}
    (hn : 1152 ≤ need) (hnB : 1152 + needB ≤ need) (hnGB : 1152 + needGB ≤ need) (hnGC : 1152 + needGC ≤ need)
    (hnSa : 1152 + needSa ≤ need) (hnSm : 1152 + needSm ≤ need) (hnK : 1152 + needK ≤ need)
    (hnN : 1152 + needN ≤ need) (hnNs : 1152 + needNs ≤ need) (hnT : 1152 + needT ≤ need)
    (hnFr : 1152 + needFr ≤ need) (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hnI : 1152 + needI ≤ need)
    (hbl : BlW env p L.busLayout.idx needB) (hgb : GbW env p L.busGrindingBits.idx needGB)
    (hgc : GcW env p L.grindCheck.idx needGC) (hsa : SaW env p L.samples.idx needSa)
    (hsm : SmW env p L.sample.idx needSm) (hgk : GkW env p L.verifyGkrGrandProducts.idx needK)
    (hns : NsW env p L.nextScalar.idx needN) (hnss : NssW env p L.nextScalars.idx needNs)
    (htm : TmW env p L.tryMapNeverShortCircuitCH2be087e3.idx needT) (hfr : FrW env p L.«from».idx needFr)
    (hcc : CcW env p L.closure0.idx needC) (hgo : GoW env p L.rawVecColumnClaim_GrowOne.idx needG)
    (hix : ImW env p L.indexMle.idx needI) :
    PartAS env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC hCB herr h532
  obtain ⟨l, bc, hl, hok, hrows⟩ := hCB.lay
  exact fun R M ⟨hE, hT⟩ => bl_okB env p i L hp hL hnB hbl hstk h16 hW hC hCB hl hok herr
    (gk_okB env p i L hp hL hnGB hnGC hnSa hnSm hnK hgb hgc hsa hsm hgk hstk h16 hW hC hCB hok herr
    (sc_okB env p i L hp hL hnN hnNs (needF := 0) (by omega) hns hnss hstk h16 hW hC hCB hl hok herr
    (cl1_okS env p i L hp hL hnT hnFr htm hfr hstk h16 hW hC hCB hl hok
    (pa_okS env p i L hp hL hnC hnG hcc hgo hstk h16 hW hC hCB hl hok
    (pb_okS env p i L hp hstk hn h16 hW hC
    (pc_okS env p i L hp hL hnC hnG hcc hgo hstk h16 hW hC hCB hl hok
    (pd_okS env p i L hp hstk hn h16 hW hC
    (pe_okG env p i L hp hL hnI hix hstk h16 hW hC hl hok hrows
      (keepJ_and (keepJ_JCl (by omega)) (keepJ_SP (by omega))) h532)))))))) R M hE hT

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.partAS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.partAS
