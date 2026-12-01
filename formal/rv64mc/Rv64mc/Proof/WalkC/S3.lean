/-
  Rv64mc.Proof.WalkC.S3

  `walk`'s combined part `S3` (template labels 138 to 251, pc 276 from `I138D` to `I252D` at pc 504): `WalkB.s3X`'s
  and `WalkW.s3W`'s three runs in one (`s3aC`, `s3loopC`, and here `s3cC`, from step 176: `grinding_bits`,
  `grind_check`, `Sponge::sample`, `powers`, each through its contract with no abort and its functional one, `gbC`,
  `gcC`, `saC`, `pwC`). `grind_check` passes at `0` bits (`WalkW.gcW`), so the `Err` exit (pc 384) is never taken.
  `SQ` is kept across each call (`SQ.keepG`) and is `I252D`'s third conjunct; `F3D`'s `LKO` is kept by the four calls'
  agreement and becomes `F252D`'s.

  ## Main definitions

  * `S3D`

  ## Main results

  * `SQ.keepG`, `s3cC`, `s3D`
-/

import Rv64mc.Proof.WalkC.S3A
import Rv64mc.Proof.WalkC.S3L

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM Agree M3 FrameW mem_call)
open Rv64mc.Proof.WalkW (CCs F3 G3 OpW nCs RunEq)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`SQ` kept** by an agreeing memory keeping `S3`'s frame words, the claims live by `G3`. -/
theorem SQ.keepG {top c p t n : Word} {M X : MachineState} {bc : Model.BytecodeRust} {g : WalkW.Gh}
    {bus : Model.BusResultRust} (h : SQ top c M) (hG : G3 env bc top M g bus p t n) (hA : Agree env top M X)
    (hlim : 1264 ≤ top.toNat) (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) : SQ top c X :=
  h.keepC hG.2.1 ⟨hA.next, hA.below⟩ (hs _ (.inl ⟨by tn, by tn⟩)) (hs _ (.inl ⟨by tn, by tn⟩))

/-- `Ground` kept by a memory keeping the transcript's first word. -/
private theorem ground_keepS {top : Word} {M X : MachineState}
    (h : Transcript.TranscriptOkB.Ground M (tr top) false) (hk : X.getMem (tr top) = M.getMem (tr top)) :
    Transcript.TranscriptOkB.Ground X (tr top) false := by
  show X.getMem (tr top) = 0#64
  rw [hk]; exact h

/-- `n_constraints`' Model sum is `2`. -/
private theorem nc_sumC : Model.nConstraintsRust.sum = 2 := by decide

set_option rv_sym.heap true in
/-- **`S3C` from step 176**: `s3cX`'s and `s3cW`'s run in one, `SQ` kept. -/
theorem s3cC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needC needS needW : Nat} (hnG : 1264 + needG ≤ need) (hnC : 1264 + needC ≤ need)
    (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgbT : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hgcT : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hgcF : GrindCheck.spec env p L.grindCheck.idx needC)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaT : Transcript.SampleT.specT env p L.sample.idx needS) (hsaF : Sample.spec env p L.sample.idx needS)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hpwT : Field.PowersT.SpecT env p L.powers.idx needW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : LeanVM.Protocol.Compile.Proof}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hfit : True → (env.next m).toNat + WalkB.k48 + WalkB.cS3 ≤ env.heapEnd.toNat)
    (g504 : Goes env p i Q ret top rest regs m 504 (I252D bc pi pf)) :
    Goes env p i Q ret top rest regs m 352 (C3C bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hXB, hG, hN, h26, h24⟩, hHX⟩,
    ⟨⟨g, bus, tk, ⟨⟨hRun, hT⟩, hGh, hBus, hG3⟩, hLK⟩, h24W⟩, hSQ⟩ := hI
  have hgb' := gbC hgb hgbT
  have hgc' := gcC hgc hgcT hgcF (by omega : 1264 ≤ top.toNat) tk
  have hsa' := saC hsa hsaT hsaF (by omega : 1264 ≤ top.toNat) tk.sponge
  have hpw' := pwC hpw hpwT hlim htop hal
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hM3 (And.intro hpM (And.intro hXB (And.intro hG hHX))))
  have hY := PLift.up (And.intro hRun (And.intro hT (And.intro hGh (And.intro hBus (And.intro hG3
    (And.intro h24W (And.intro hSQ hLK)))))))
  clear hM3 hpM hXB hG hHX hRun hT hGh hBus hG3 h24W hSQ hLK
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  replace hC := fun (_ : True) => hC
  rv_introT hRR
  rv_symT hp stop [384, 504] with [hL, hlim] using [hgb', hgc', hsa', hpw']
  all_goals
    obtain ⟨hM3, hpM, hXB, hG, hHX⟩ := hX.down
    obtain ⟨hRun, hT, hGh, hBus, hG3, h24W, hSQ, hLK⟩ := hY.down
    have hp1 := hret1_16
    unfold GbPostC at hp1
    obtain ⟨⟨-, hn1⟩, hq1⟩ := hp1
    have hq1 := WalkW.gbQ hq1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq1
    rw [h24W, show BinOp.ult.eval (0#64) (2#64 + 3#64) + 18446744073709551615#64 = 0#64 from by decide,
      show (2#64 + 2#64 : Word) = 4#64 from rfl, WalkW.gb_four] at hq1
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    have hs1 : ∀ b : Word, FrameW top b → m1.getMem b = M.getMem b := fun b hb =>
      hr1 b (by unfold FrameW at hb; omega) fun h => h
    have hM31 := hM3.keep hA1 (by omega) hs1
    have hHX1 := hHX.keep hA1 (by omega) hs1
    have hXB1 := hXB.keep hM3 hB (hC trivial) hlim hA1 (hB1.2.2.2.trans hB.2.2.2.symm) hs1
    have hG1 := ground_keepS hG (hr1 _ (by rw [etr]; omega) fun h => h)
    have hpO1 := hA1.owned_keep hpO
    have hT1 := WalkW.trK (hC trivial) hB hA1 (by omega) (fun b h1 h2 => hr1 b (by omega) fun h => h) hT
    have hG31 := WalkW.g3K (hC trivial) hB hM3 hA1 (by omega) hal (fun a h1 h2 _ => hr1 a (by omega) fun h => h)
      hG3
    have hSQ1 := hSQ.keepG hG3 hA1 (by omega) hs1
  · unfold GcPreC
    refine ⟨?_, ?_⟩
    · unfold WalkB.GcPreB WalkT.GcPre; exact ⟨⟨rfl, rfl, hB1.2.1, hB1.2.2.1⟩, hG1, hXB1.1⟩
    · unfold WalkW.GcPreW
      refine ⟨by unfold WalkT.GcPre; exact ⟨rfl, rfl, hB1.2.1, hB1.2.2.1⟩, hT1, ?_⟩
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [hq1]
      rfl
  all_goals
    have hpost := hret2_16
    unfold GcPostC at hpost
    obtain ⟨hpB, hpW⟩ := hpost
    unfold WalkB.GcPostB WalkT.GcPost at hpB
    obtain ⟨⟨hT2', hO2, h3282⟩, hn2⟩ := hpB
    unfold WalkW.GcPostW at hpW
    obtain ⟨-, h10, hT2⟩ := hpW
    obtain ⟨hB2, hA2⟩ := BaseM.call hB1 hret2_14 (fun a ha => by have := WalkT.gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim hT2' hO2 h3282
    obtain ⟨-, -, hr2⟩ := mem_call hB1.1 hret2_14
      (fun a ha => by have := WalkT.gcOut (by omega) rfl ha; omega) hret2_17 hret2_15 hlim
    have hs2 : ∀ b : Word, FrameW top b → m2.getMem b = m1.getMem b := fun b hb =>
      hr2 b (by unfold FrameW at hb; omega) fun ho => by
        have := WalkT.gcOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM32 := hM31.keep hA2 (by omega) hs2
    have hHX2 := hHX1.keep hA2 (by omega) hs2
    have hXB2 := hXB1.keep hM31 hB1 (hC trivial) hlim hA2 h3282 hs2
    have hpO2 := hA2.owned_keep hpO1
    have hnx2 : (env.next m2).toNat ≤ env.heapEnd.toNat := hB2.1.1.2.1
    have hG32 := WalkW.g3K (hC trivial) hB1 hM31 hA2 (by omega) hal (fun a h1 h2 h3 => hr2 a (by omega) fun ho => by
      have := WalkT.gcOut (by omega) rfl ho; omega) hG31
    have hSQ2 := hSQ1.keepG hG31 hA2 (by omega) hs2
  · unfold WalkW.SaPreW
    exact ⟨by unfold WalkT.SaPre; exact ⟨rfl, rfl, hB2.2.1.1, hB2.2.2.1.sponge⟩, hT2.sponge⟩
  · unfold PwPreC
    refine ⟨?_, ?_⟩
    · unfold WalkB.PwPreB WalkT.PwPre
      have hS3 := hret3_16
      unfold SaPostC WalkB.SaPostB at hS3
      have hn3 := hS3.1.2.2
      have hs := nc_sumC
      have hf := hfit trivial
      refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
      · show (R .x24 + 3#64).toNat = _
        rw [toNat_add_ofNat (by omega)]; omega
      · linarith
    · unfold WalkW.PwPreW
      refine ⟨by unfold WalkT.PwPre; exact ⟨rfl, rfl⟩, ?_⟩
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      rw [h24W]
      rfl
  · have hS3 := hret3_16
    unfold SaPostC at hS3
    obtain ⟨hS3B, hS3W⟩ := hS3
    unfold WalkB.SaPostB at hS3B
    obtain ⟨hS3, hGr3, hn3⟩ := hS3B
    unfold WalkW.SaPostW at hS3W
    obtain ⟨-, q10, q11, hSp⟩ := hS3W
    unfold WalkT.SaPost at hS3
    have hq := hB2.2.2.2
    have hpq : (regs .x13).toNat + 48 ≤ (env.next m2).toNat ∨ top.toNat ≤ (regs .x13).toNat := hpO2.1
    have hpq2 : (regs .x13).toNat + 48 < 2 ^ 64 := hpO2.2
    obtain ⟨hT3, hO3, h3283⟩ := hB2.2.1.frameS hS3 hB2.2.2.1 hret3_14 hnx2 (by rw [esp]; omega)
      (fun ho => by have := WalkT.saOut (by omega) rfl ho; rw [toNat_add_ofNat (by omega)] at this; omega)
      (fun k hk ho => by
        have := WalkT.saOut (by omega) rfl ho
        rw [hq, toNat_add_ofNat (by omega)] at this
        rcases hk with rfl | rfl <;> omega)
    obtain ⟨hB3, hA3⟩ := BaseM.call hB2 hret3_14 (fun a ha => by have := WalkT.saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim hT3 hO3 h3283
    obtain ⟨-, -, hr3⟩ := mem_call hB2.1 hret3_14
      (fun a ha => by have := WalkT.saOut (by omega) rfl ha; omega) hret3_17 hret3_15 hlim
    have hs3 : ∀ b : Word, FrameW top b → m3.getMem b = m2.getMem b := fun b hb =>
      hr3 b (by unfold FrameW at hb; omega) fun ho => by
        have := WalkT.saOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM33 := hM32.keep hA3 (by omega) hs3
    have hHX3 := hHX2.keep hA3 (by omega) hs3
    have hXB3 := hXB2.keep hM32 hB2 (hC trivial) hlim hA3 h3283 hs3
    have hpO3 := hA3.owned_keep hpO2
    have hG33 := WalkW.g3K (hC trivial) hB2 hM32 hA3 (by omega) hal (fun a h1 h2 h3 => hr3 a (by omega) fun ho => by
      have := WalkT.saOut (by omega) rfl ho; omega) hG32
    have hSQ3 := hSQ2.keepG hG32 hA3 (by omega) hs3
    have hPS : ProofSafe env m2 (sp top) (tr top) := by
      have h := hO2.2
      unfold ProofSafe proofAddr Env.Live
      simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize] at h ⊢
      rcases h.1 with h' | h'
      · exact .inl h'
      · exact .inr h'
    have hT3' : TranscriptAt env m3 (tr top) { tk with sponge := tk.sponge.sample.2 } :=
      hT2.through (top := sp top) hSp (by simp only [Layouts.Transcript.byteSize]; omega) (by tn) hPS hA3.next
        hnx2 (by tn) fun b hb1 hb2 => by
          rcases hb2 with hb2 | hb2
          · exact hA3.below b hb2
          · exact hr3 b (by rw [esp] at hb2; omega) fun ho => hb1 ho
    have hP4 := hret4_16
    unfold PwPostC at hP4
    obtain ⟨hP4B, hP4W⟩ := hP4
    unfold WalkB.PwPostB WalkT.PwPost at hP4B
    obtain ⟨⟨hV, hLen⟩, hn4⟩ := hP4B
    unfold WalkW.PwPostW at hP4W
    obtain ⟨-, hFr⟩ := hP4W
    obtain ⟨hB4, hA4⟩ := hB3.callKeep hpO3 hret4_14 (fun a ha => by have := WalkT.pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB3.1 hret4_14
      (fun a ha => by have := WalkT.pwOut (by omega) rfl ha; omega) hret4_17 hret4_15 hlim
    have hs4 : ∀ b : Word, FrameW top b → m4.getMem b = m3.getMem b := fun b hb =>
      hr4 b (by unfold FrameW at hb; omega) fun ho => by
        have := WalkT.pwOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hM34 := hM33.keep hA4 (by omega) hs4
    have hHX4 := hHX3.keep hA4 (by omega) hs4
    have hXB4 := hXB3.keep hM33 hB3 (hC trivial) hlim hA4 (hB4.2.2.2.trans hB3.2.2.2.symm) hs4
    have hG4 := ground_keepS hGr3 (hr4 _ (by rw [etr]; omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; rw [etr] at this; omega)
    have hN4 : (env.next m4).toNat ≤ (env.next m).toNat + WalkB.k3 := by
      have ek : WalkB.k3 = WalkB.k48 + WalkB.cS3 := rfl
      rw [ek]
      linarith
    have hG34 := WalkW.g3K (hC trivial) hB3 hM33 hA4 (by omega) hal (fun a h1 h2 h3 => hr4 a (by omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; omega) hG33
    have hT4 := WalkW.trK (hC trivial) hB3 hA4 (by omega) (fun b h1 h2 => hr4 b (by omega) fun ho => by
      have := WalkT.pwOut (by omega) rfl ho; omega) hT3'
    have hSQ4 := hSQ3.keepG hG33 hA4 (by omega) hs4
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hFr
    rw [q10, q11] at hFr
    have hEV := WalkW.eVec_of_fresh hFr (by rw [List.length_map, WalkW.powersM_five]; decide)
    obtain ⟨l, bc', hBL, hOk, hRo, hP⟩ := hXB4.2
    have hsA : ∀ b : Word, FrameW top b → m4.getMem b = M.getMem b := fun b hb =>
      (hs4 b hb).trans ((hs3 b hb).trans ((hs2 b hb).trans (hs1 b hb)))
    have hAll := hA1.trans (hA2.trans (hA3.trans hA4))
    have hLK4 : LKO env bc top m4 (R .x23) (m4.getMem (top + 18446744073709550496#64))
        (m4.getMem (top + 18446744073709550440#64)) g := by
      rw [hsA _ (.inl ⟨by tn, by tn⟩), hsA _ (.inl ⟨by tn, by tn⟩)]
      refine hLK.keep ⟨hAll.next, fun b hb _ => hAll.below b hb, hAll.above, fun b hb => hsA b ?_⟩
      unfold InRange at hb
      rw [show (WalkW.lay top).toNat = top.toNat - 752 by tn] at hb
      unfold FrameW
      omega
    exact g504 _ _ ⟨⟨⟨⟨⟨rfl, rfl, hB4, WalkT.OpeningsT.keep hpM hpO (hA1.trans (hA2.trans (hA3.trans hA4)))⟩, rfl,
      rfl, hM34.1, hM34.2.1, hM34.2.2.1, hM34.2.2.2.1, hM34.2.2.2.2, hV, hLen⟩, ⟨hG4, hXB4.1, hN4⟩,
      ⟨l, bc', hBL, hOk, hRo, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2, h26, h24⟩⟩, hHX4.1, hHX4.2⟩,
      ⟨g, bus, _, _, ⟨⟨RunEq.kTab (WalkW.s3_tables hGh.1.choose_spec) hRun, hT4⟩, hGh, hG34.1, hBus, hEV, hG34.2.1,
        hG34.2.2.1, hG34.2.2.2.1, hG34.2.2.2.2.1, hG34.2.2.2.2.2⟩, hLK4⟩, hSQ4⟩
  · exact absurd h10 hc

/-- `S3D`: `S3C` over the strengthened joins `I138D`, `I252D`. -/
def S3D (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartC env p i need 276 I138D [(504, I252D), (384, X192C)]

/-- **`S3D`**: the bus result's words, `n_constraints`, the grind, `xi`, `powers`, with no abort and functionally,
    from `I138D` to `I252D`. -/
theorem s3D (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needC needS needW : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnC : 1264 + needC ≤ need) (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hnc : HoldsT env p L.nConstraints.idx needK Layout.TableB.OpPre
      (fun r m r' m' => Spec.Layout.Table.NConstraintsPost r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hncT : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hgb : HoldsT env p L.grindingBits.idx needG (fun _ _ => True)
      (fun regs m r' m' => Spec.Transcript.GrindingBits.Post regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hgbT : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : HoldsT env p L.grindCheck.idx needC (Transcript.GrindCheckB.PreBP env)
      (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      GrindCheck.Out)
    (hgcT : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hgcF : GrindCheck.spec env p L.grindCheck.idx needC)
    (hsa : HoldsT env p L.sample.idx needS (Transcript.SampleT.PreT env)
      (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      Sample.Out)
    (hsaT : Transcript.SampleT.specT env p L.sample.idx needS) (hsaF : Sample.spec env p L.sample.idx needS)
    (hpw : HoldsT env p L.powers.idx needW (Field.PowersB.PreB env)
      (fun regs m r' m' => Field.PowersT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget regs m)
      (Spec.Whir.SretOut Layouts.Vec.byteSize))
    (hpwT : Field.PowersT.SpecT env p L.powers.idx needW) : S3D env p i need := by
  intro bc pi pf Q ret top rest regs m hstk h16 hW _ hC hCB _ _ houts
  have g504 : Goes env p i Q ret top rest regs m 504 (I252D bc pi pf) := houts (504, I252D) (by simp)
  have hfit : True → (env.next m).toNat + WalkB.k48 + WalkB.cS3 ≤ env.heapEnd.toNat := fun _ => by
    have f := hCB.fit
    have ew : WalkB.wB = WalkB.k48 + WalkB.cS3 + WalkB.cS4 + WalkB.cS5 + WalkB.cS6 + WalkB.cS7 + WalkB.cS8 +
      WalkB.cS9 + WalkB.cP66 := rfl
    rw [ew] at f
    linarith
  exact s3aC p i L hp hstk (by omega) h16 hW hC fun P hP =>
    s3loopC p i L hp hL hnK hnc hncT hstk h16 hW hC hP
      (s3cC p i L hp hL hnG hnC hnS hnW hgb hgbT hgc hgcT hgcF hsa hsaT hsaF hpw hpwT hstk h16 hW hC hfit g504)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s3D' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s3D
