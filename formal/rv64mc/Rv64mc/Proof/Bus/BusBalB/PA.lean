/-
  Rv64mc.Proof.Bus.BusBalB.PA

  **Part A of `verify_bus_balance`'s no-abort proof** (`BusBalB.PartA`): from the prologue (pc 28, `EInv` with
  `TXB` within `0`) to the bytecode's share (pc 532, `C2InvB`), the no-abort port of `BusBalT`'s `bl_ok`, `gk_ok`,
  `sc_ok`, `cl1_ok` and `cl2_ok`: the bus layouts (`bl_okB`), grind and GKR (`gk_okB`), the scalars (`sc_okB`), the
  claims (`cl1_okB`, `pa_okB`, `pb_okB`, `pc_okB`, `pd_okB`, `pe_okB`), over the Model layout `CtxB.lay` gives.
  Every callee is called under its no-abort contract with its heap use, in its `Table` theorem's form; both
  `slice_index_fail` calls are refuted. The charges sum to `cC2 = 60539141`, within `cA` (`cC2_le`).

  ## Main results

  * `partA`
-/

import Rv64mc.Proof.Bus.BusBalB.PACl2e

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **Part A of `verify_bus_balance` with no abort**, from its callees' no-abort contracts with their heap use:
    `bus_layout` with its value (`BoolB2c6PA.busLayoutBFE`), `bus_grinding_bits` (`BoolB2c6PA.busGrindingBitsW`),
    `grind_check`, `samples`, `Sponge::sample`, `next_scalar` (`BoolB1c`), `verify_gkr_grand_products`
    (`BoolB2c3.verifyGkrWV`), `next_scalars` (`BoolB2b2.nextScalarsWE`), `try_map` (`BoolB1a4.tryMapClaimsW`),
    `From` (`BoolB1a3.claimsFromW`), the claim closure (`BoolB2c.columnClaimW`), `grow_one`
    (`BoolB1a2.growOneColumnClaimW`) and `index_mle` (`BoolB1b.indexMleW`). -/
theorem partA (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    PartA env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC hCB _ herr h532
  obtain ⟨l, bc, hl, hok, hrows⟩ := hCB.lay
  exact fun R M ⟨hE, hT⟩ => bl_okB env p i L hp hL hnB hbl hstk h16 hW hC hCB hl hok herr
    (gk_okB env p i L hp hL hnGB hnGC hnSa hnSm hnK hgb hgc hsa hsm hgk hstk h16 hW hC hCB hok herr
    (sc_okB env p i L hp hL hnN hnNs (needF := 0) (by omega) hns hnss hstk h16 hW hC hCB hl hok herr
    (cl1_okB env p i L hp hL hnT hnFr htm hfr hstk h16 hW hC hCB hl hok
    (pa_okB env p i L hp hL hnC hnG hcc hgo hstk h16 hW hC hCB hl hok
    (pb_okB env p i L hp hstk hn h16 hW hC
    (pc_okB env p i L hp hL hnC hnG hcc hgo hstk h16 hW hC hCB hl hok
    (pd_okB env p i L hp hstk hn h16 hW hC
    (pe_okB env p i L hp hL hnI hix hstk h16 hW hC hl hok hrows h532)))))))) R M hE hT

end Rv64mc.Proof.Bus.BusBalB.PA

/-- info: 'Rv64mc.Proof.Bus.BusBalB.PA.partA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalB.PA.partA
