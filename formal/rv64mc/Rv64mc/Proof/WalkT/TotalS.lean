/-
  Rv64mc.Proof.WalkT.TotalS

  **`walk` is total** (`totalS`), from its callees' contracts. `totalP` chains the parts as proved, each ending at
  the cut the next starts from: the prologue (as `totalA`'s) to `I14a`, `S0a`, `S1`, `P45`, `S2s` (to `I129a`),
  `P48s` (to `I138s`), `S3s` (to `I252s`), `S4s` (to `I285s`), `S5sa` (to `I524a`), `s6s` (to `I541s`), `s7s` (to
  `I661`), `S8`, `S9`, `P66`, `S10`, the exits `E712`, `E192`, `E236` and the epilogue (`ret_ok`). `totalS` gives
  each part from its proof and the callees' contracts it takes (`halves`, `committed` and `finish` at the second
  contracts `S5Halves`, `S7Committed` and `S10Finish` state).

  ## Main results

  * `totalP`, `totalS`
-/

import Rv64mc.Proof.WalkT.S0
import Rv64mc.Proof.WalkT.S1
import Rv64mc.Proof.WalkT.P45
import Rv64mc.Proof.WalkT.P48S2
import Rv64mc.Proof.WalkT.P48s
import Rv64mc.Proof.WalkT.S3s
import Rv64mc.Proof.WalkT.S4s
import Rv64mc.Proof.WalkT.S5S
import Rv64mc.Proof.WalkT.S6s
import Rv64mc.Proof.WalkT.S7s
import Rv64mc.Proof.WalkT.S9
import Rv64mc.Proof.WalkT.P66
import Rv64mc.Proof.WalkT.Drops

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

/-- **`walk` is total**, given its parts as proved (the strengthened cuts from `I129a` to `I541s`). -/
theorem totalP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0a env p i need) (h1 : S1 env p i need) (h45 : P45 env p i need) (h2 : S2s env p i need)
    (h48 : P48s env p i need) (h3 : S3s env p i need) (h4 : S4s env p i need) (h5 : S5sa env p i need)
    (h6 : Part env p i need 1048 I524a [(1082, I541s), (384, X192)])
    (h7 : Part env p i need 1082 I541s [(1322, I661), (384, X192)]) (h8 : S8 env p i need) (h9 : S9 env p i need)
    (h66 : P66 env p i need) (h10 : S10 env p i need) (e712 : E712 env p i need) (e192 : E192 env p i need)
    (e236 : E236 env p i need) :
    specT env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1264 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have g201 := ret_ok env p i L hp hk hpre_3 hn hpre_7 hpre_8
  have g236 := e236 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g201)
  have g192 := e192 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g236)
  have g712 := e712 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g192)
  have g702 := h10 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g712)
  have g691 := h66 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g702 g712)
  have g665 := h9 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g691 g192)
  have g661 := h8 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g665 g192)
  have g541 := h7 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g661 g192)
  have g524 := h6 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g541 g192)
  have g285 := h5 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g524 g192)
  have g252 := h4 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g285 g192)
  have g138 := h3 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g252 g192)
  have g129 := h48 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g138 g236)
  have g85 := h2 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g129 g236)
  have g73 := h45 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g85 g201)
  have g23 := h1 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes2 g73 g201)
  have g14 := h0 hstop hpre_3 hpre_7 hpre_8 hpre_2 hC (goes1 g23)
  refine g14 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  clear g14 g23 g73 g85 g129 g138 g252 g285 g524 g541 g661 g665 g691 g702 g712 g192 g236 g201 h0 h1 h45 h2 h48 h3
    h4 h5 h6 h7 h8 h9 h66 h10 e712 e192 e236 hk hstop
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · intro b hb
    have ht : 1264 ≤ top.toNat := by omega
    simp (disch := first | exact ht | exact hb | decide) only [getMem_setMem_top]

/-- **`walk` is total**, from its callees' contracts. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nNew nNs nAl nPb nHe nSf n45 nCp nFh nRo n48 nNc nGb nGc nSa nPw nPf nDot nTs nCl nDr nHv nCm nFe nMe nGo
      nVk nRs nBox nExt nGs n66 nFin nDv nDf nDl : Nat}
    (hn : 1264 ≤ need) (bNew : 1264 + nNew ≤ need) (bNs : 1264 + nNs ≤ need) (bAl : 1264 + nAl ≤ need)
    (bPb : 1264 + nPb ≤ need) (bHe : 1264 + nHe ≤ need) (bSf : 1264 + nSf ≤ need) (b45 : 1264 + n45 ≤ need)
    (bCp : 1264 + nCp ≤ need) (bFh : 1264 + nFh ≤ need) (bRo : 1264 + nRo ≤ need) (b48 : 1264 + n48 ≤ need)
    (bNc : 1264 + nNc ≤ need) (bGb : 1264 + nGb ≤ need) (bGc : 1264 + nGc ≤ need) (bSa : 1264 + nSa ≤ need)
    (bPw : 1264 + nPw ≤ need) (bPf : 1264 + nPf ≤ need) (bDot : 1264 + nDot ≤ need) (bTs : 1264 + nTs ≤ need)
    (bCl : 1264 + nCl ≤ need) (bDr : 1264 + nDr ≤ need) (bHv : 1264 + nHv ≤ need) (bCm : 1264 + nCm ≤ need)
    (bFe : 1264 + nFe ≤ need) (bMe : 1264 + nMe ≤ need) (bGo : 1264 + nGo ≤ need) (bVk : 1264 + nVk ≤ need)
    (bRs : 1264 + nRs ≤ need) (bBox : 1264 + nBox ≤ need) (bExt : 1264 + nExt ≤ need) (bGs : 1264 + nGs ≤ need)
    (b66 : 1264 + n66 ≤ need) (bFin : 1264 + nFin ≤ need) (bDv : 1264 + nDv ≤ need) (bDf : 1264 + nDf ≤ need)
    (bDl : 1264 + nDl ≤ need)
    (hnew : Transcript.TranscriptNewT.specT env p L.new.idx nNew)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx nNs)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nAl)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nPb) (hhe : Runtime.Aborts env p L.handleError.idx nHe)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nSf)
    (h45 : Layout.BuildLayoutT.SpecT env p L.buildLayout.idx n45)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx nCp)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx nFh)
    (hro : Whir.ReadOodT.specT env p L.readOod.idx nRo)
    (h48 : Bus.BusBalT.specTC env p L.verifyBusBalance.idx n48)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx nNc)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx nGb)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx nGc)
    (hsa : Transcript.SampleT.specT env p L.sample.idx nSa) (hpw : Field.PowersT.SpecT env p L.powers.idx nPw)
    (hpf : Runtime.Aborts env p L.panicFmt.idx nPf) (hdot : Multilinear.DotOwnT.specT env p L.dot.idx nDot)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx nDot)
    (hts : Bus.TableSumcheckT.specT env p L.tableSumcheck.idx nTs)
    (hcl : Runtime.CloneT.CloneSpecT env 16 p L.clone.idx nCl)
    (hdr : Runtime.DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx nDr)
    (hhv : HoldsT env p L.halves.idx nHv (HvSafePre env) (fun _ _ _ _ => True) Rv64mc.Spec.Hash.DigestHalves.Out)
    (hcm : HoldsT env p L.committed.idx nCm (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hfe : Runtime.FromElemT.FromElemSpecT env p L.fromElemGlobal.idx nFe)
    (hme : Multilinear.MultilinearEvalKT.specT env p L.multilinearEvalK.idx nMe)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx nGo)
    (hvk : Keccak.VerifyKeccakT.specT env p L.verifyKeccak.idx nVk)
    (hrs : Whir.RingSwitchT.specT env p L.ringSwitch.idx nRs)
    (hbox : Runtime.BoxNewUninitT.BoxNewUninitSpecT env 80 p L.boxNewUninit.idx nBox)
    (hext : Runtime.ExtendDesugaredWT.specW env p L.extendDesugaredFilterMapH564fde45.idx nExt)
    (hgs : Runtime.GrowOneT.GrowOneSpecT env Layouts.StackClaim.byteAlign Layouts.StackClaim.byteSize p
      L.rawVecTStackWeightEE_GrowOne.idx nGs)
    (h66 : Whir.VerifyStackedOpeningT.specT env p L.verifyStackedOpening.idx n66)
    (hfin : HoldsT env p L.finish.idx nFin (FinPre env) (fun _ _ _ _ => True))
    (hdv : Runtime.DropT.DropSpecT env p L.dropGlueVecTStackWeightEE.idx nDv)
    (hdf : Runtime.DropSliceT.DropSliceSpecT env 24 p L.dropGlueVecVecForm.idx nDf)
    (hdl : Runtime.DropLayoutT.SpecT env p L.dropGlueLayout.idx nDl) :
    specT env p i need :=
  totalP env p i L hp hn (s0 p i L hp hL bNew hnew) (s1 p i L hp hL bNs bAl bPb bHe bSf hns hal hpb hhe hsf)
    (p45 p i L hp hL b45 h45) (s2s p i L hp hL bCp bNs bFh bPb bRo hcp hns hfh hpb hro) (p48s p i L hp hL b48 h48)
    (s3s p i L hp hL bNc bGb bGc bSa bPw hnc hgb hgc hsa hpw) (s4s env p i L hp hL bPf bDot bTs hpf hdot hne hts)
    (s5sa env p i L hp hL hn bCl bDr bSa bHv bCm bFe bPb bMe bGo hcl hdr hsa hhv hcm hfe hpb hme hgo)
    (s6s env p i L hp hL bPb bSf bVk hpb hsf hvk) (s7s env p i L hp hL bGo bRs bCm bBox hgo hrs hcm hbox)
    (s8 p i L hp hL bExt hext) (s9 p i L hp hL bGs hgs) (p66 p i L hp hL b66 h66) (s10 p i L hp hL bFin hfin)
    (e712 p i L hp hL bDv hdv) (e192 p i L hp hL bDf hdf) (e236 p i L hp hL bDl hdl)

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.totalS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.totalS
