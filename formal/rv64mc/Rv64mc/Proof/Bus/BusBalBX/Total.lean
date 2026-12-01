/-
  Rv64mc.Proof.Bus.BusBalBX.Total

  **`verify_bus_balance` (index 48) never aborts, with its point's and totals' lengths** (`totalBX`, of `specBX`):
  `BusBalB.PD.totalB`'s composition over the parts' statements with the joins `OInvBX` and `FInvBX`.

  * Parts A and B (`partAX`, `partBX`): `BusBalB.PA.partA`'s and `BusBalB.PB.partBM`'s chains of runs, unchanged;
    neither reads the epilogue's continuation, so only their statements differ.
  * The result's stores (`okBX`, `BusBalB.PD.okB`'s run): the result's point length (`+ 64`) is the frame's word
    `sp + 0xe8` and its totals' header (`+ 96`) the frame's `sp + 0x280`, copied (`ok_pt`, `ok_tot`).
  * The epilogue (`finBX`): `PostXX` read from `FInvBX`, the epilogue storing nothing.
  * `withinX`: the heap use, `NEXT` at most `bbB` higher, from `BusBalB.PD.preB_lower` (the precondition is
    `PreB`).

  ## Main results

  * `ok_pt`, `ok_tot`, `okBX`, `finBX`, `partAX`, `partBX`, `totalBX`, `withinX`
-/

import Rv64mc.Proof.Bus.BusBalBX.PC
import Rv64mc.Proof.Bus.BusBalBX.Err
import Rv64mc.Proof.Bus.BusBalB.PA
import Rv64mc.Proof.Bus.BusBalB.PB
import Rv64mc.Proof.Bus.BusBalB.PDTotal

namespace Rv64mc.Proof.Bus.BusBalBX

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB (Cont CtxB C2InvB MemLen PreB bbB)
open Rv64mc.Proof.Bus.BusBalT (Ctx Out OkMem)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

section
variable {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState}

set_option hygiene false in
/-- Reads in the result through the stores into the frame and the result. -/
local macro "rdr" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, BusBalT.rd_r0,
    BusBalT.rd_0r, BusBalT.rd_rf hS hl ht, BusBalT.rd_rf0 hS ht]))

/-- **The result's point length** after the result's stores: the frame's word `sp + 0xe8`. -/
theorem ok_pt (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecLen (OkMem top (regs .x10) M) (regs .x10 + 48#64) = M.getMem (top + 18446744073709550696#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr

/-- **The result's totals' length** after the result's stores: the frame's header's (`sp + 0x280`). -/
theorem ok_tot (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecLen (OkMem top (regs .x10) M) (regs .x10 + 96#64) = vecLen M (top + 18446744073709551104#64) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr

end

set_option rv_sym.heap true in
/-- **The result's stores with no abort**: from `OInvBX` (instruction 843) to `FInvBX` at the epilogue (69). -/
theorem okBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : OkStmtX env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC _ hfin R M
    ⟨⟨⟨h2, h8, hB, hCl, hV, hPt, hF, hBF, hT, hCs⟩, hX0, hFo⟩, hPT⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCl (And.intro hV (And.intro hPt (And.intro hF (And.intro hBF
    (And.intro hT (And.intro hCs (And.intro hX0.1 (And.intro hFo hPT))))))))))
  clear hB hCl hV hPt hF hBF hT hCs hX0 hFo hPT
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  obtain ⟨hB, hCl, hV, hPt, hF, hBF, hT, hCs, hG, hFo, hPT⟩ := hX.down
  obtain ⟨b, r⟩ := BusBalT.ok_fin hC hlim hB hCl hV hPt hF hBF hT
  refine hfin _ _ ⟨⟨⟨rfl, b, r, BusBalT.ok_cf hC hlim hB.1.1.2.1 hBF hCs⟩,
    fun _ => ⟨(BusBalB.PD.ok_x12 hC hlim).trans hG, BusBalB.PD.ok_forms hC hlim hB.1.1.2.1 hBF hFo⟩⟩,
    fun _ => ⟨fun l bc hL => ?_, ?_⟩⟩
  · rw [ok_pt hC hlim]; exact hPT.1 l bc hL
  · rw [ok_tot hC hlim]; exact hPT.2

set_option rv_sym.heap true in
/-- **The epilogue and the return with no abort**: from `FInvBX` to `PostBX`. -/
theorem finBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 1152 ≤ need) : FinStmtX env p i need := by
  intro Q ret top rest regs m hk hstk hal hW h2 R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, ⟨hM, hT, hO, hP⟩, hRes, -⟩, hPX⟩, hXX⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨⟨hT, h2 ▸ hO, hP, hRes⟩, hPX⟩, hXX⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

open BusBalB.PA BusBalT in
/-- **Part A with no abort** over `FInvBX`: `BusBalB.PA.partA`'s chain, which never reads the epilogue's
    continuation. -/
theorem partAX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    PartAX env p i need := by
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

open BusBalB.PB in
/-- **Part B with no abort** over `FInvBX`, from `C2InvB` and `MemLen`: `BusBalB.PB.partBM`'s chain, which never
    reads the epilogue's continuation. -/
theorem partBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    PartBX env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC hCB _ herr hnext R M hI
  exact bs1B_ok env p i L hp hL hnN hnS hns hsc hst hstk h16 hW hC hCB
    (fun pc R M h hx => herr pc (by unfold BusBalB.ErrPc; omega) R M hx)
    (bs2aB_ok env p i L hp hL hnN hnC hns hcat hstk h16 hW hC hCB (herr 298 (by unfold BusBalB.ErrPc; omega))
    (bs2bB_ok env p i L hp hL hnK hnD hnM hnE hek hdt hem hev hstk h16 hW hC hCB
      (fun pc R M h hx => herr pc (by unfold BusBalB.ErrPc; omega) R M hx)
    (fw1B_ok env p i L hp hL hnG hnF hgp hfc hstk h16 hW hC hCB
    (fw2B_ok env p i L hp hL hnFe hnFv hfe hfv hstk h16 hW hC hCB
    (fw3B_ok env p i L hp hL hst2 hn hstk h16 hW hC hnext))))) R M ⟨hI, hI.2.2.2.2.2.2⟩

/-- **`verify_bus_balance` never aborts, with its point's and totals' lengths**: `specBX`, from the statements of
    parts A, B and C over the new joins. -/
theorem totalBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1152 ≤ need) (hA : PartAX env p i need) (hB : PartBX env p i need)
    (hC : PartCX env p i need) : specBX env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hCt : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : CtxB env top regs m := hpre_2 ▸ hpre_9
  have hfin := finBX env p i L hp hn hk hpre_3 hpre_10 hpre_11 hpre_2
  have herr := errBX env p i L hp hn hpre_3 hpre_11 hCt hfin
  refine hA hpre_3 hpre_10 hpre_11 hCt hCB hfin herr
    (hB hpre_3 hpre_10 hpre_11 hCt hCB hfin herr
    (hC hpre_3 hpre_10 hpre_11 hCt hCB hfin herr
      (okBX env p i L hp hn hpre_3 hpre_10 hpre_11 hCt hCB hfin))) _ _
    ⟨⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hCt.tT.frameF hCt.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hCt.tT.frameF hCt.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hCt.tT.frameF hCt.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · have hT := hCt.hT
    have hG := hCB.gr
    unfold Transcript.TranscriptOkB.Ground at hG ⊢
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact hG
  · have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
    repeat rw [BusBalT.next_slot hlim (by decide)]
    exact Nat.le_refl _

/-- **`verify_bus_balance`'s heap use** under the third contract: `NEXT` at most `bbB` bytes higher. -/
theorem withinX {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specBX env p i need)
    (hl : ∀ hE, specBX (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostBX env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + bbB) Out :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => bbB) h hl fun _ _ _ _ _ h hE => BusBalB.PD.preB_lower h hE

end Rv64mc.Proof.Bus.BusBalBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.okBX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.okBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.partAX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.partAX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.partBX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.partBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.totalBX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.totalBX
