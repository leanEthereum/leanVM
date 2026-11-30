/-
  Rv64mc.Proof.WalkB.S2X

  `walk`'s part `S2X` (pc 170 to `I129X` at pc 258, or pc 472) with no abort: `S2B`'s last run (`s2cB`, template
  labels 117 to 128: `read_ood`, its tag) again, ending at `I129X`, which adds `s3 = -1` (set at label 125, before
  the tag's test) to `I129B`, as `WalkT.s2cs` does for `I129a`. The first two runs are `S2.lean`'s `s2aB`, `s2bB`.

  ## Main results

  * `s2cX`, `s2X`
-/

import Rv64mc.Proof.WalkB.S2
import Rv64mc.Proof.WalkB.DefsX

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.WalkT (Inv Goes Ctx X236 J RoPre RoPost tOut outs3 mem_call)
open Rv64mc.Proof.WalkB.S2H
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))


set_option rv_sym.heap true in
/-- `S2X` from step 117: `S2.lean`'s `s2cB` to `I129X`, `s3 = -1` set before the tag's test. -/
theorem s2cX (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : RoWB env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g258 : Goes env p i Q ret top rest regs m 258 I129X) :
    Goes env p i Q ret top rest regs m 234 (JB (k45 + 565)) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, hTB, hBc, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hro' := roSealedB hro (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO) hTB.1
    hTB.2.1 hLS.2.1 hLS.2.2 (fitRo2 hTB.2.2 hCB.fit)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  clear hLS hbc hpM hTB hBc hLM hCB
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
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
  rv_introT hRR
  rv_symT hp stop [258, 472] with [hL, hlim] using [hro']
  · unfold RoPreB RoPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM, hTB, hBc, hLM⟩ := hX.down
    have hpost := hret1_16
    unfold RoPostB at hpost
    obtain ⟨hpost, hok1, hnx1'⟩ := hpost
    unfold RoPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA1⟩ := WalkT.BaseM.call hB hret1_14 (fun a ha => by
      have := WalkT.roOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by
      have := WalkT.roOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have k1 : ∀ a : Word, top.toNat ≤ a.toNat + 752 → a.toNat + 568 ≤ top.toNat → m1.getMem a = M.getMem a :=
      fun a h1 h2 => hr1 a (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · have hv := Bus.GkrT.vecOk_of (hV hc)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    obtain ⟨hg1, hlen⟩ := hok1 hc
    have e0' : (lay top).toNat = top.toNat - 752 := e0
    have hLM1 := layM_move hLM hA1 hbc hLS.1.choose_spec.2.2.2.2.2.2.1 fun o h1 h2 => by
      have e : (lay top + BitVec.ofNat 64 o).toNat = top.toNat - 752 + o := by
        rw [toNat_add_ofNat (by omega), e0']
      exact k1 _ (by omega) (by omega)
    have esl : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have kst := k1 (top + 18446744073709551032#64) (by omega) (by omega)
    refine g258 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1,
      hv⟩, tb_mk hTB.2.1 hA1 hB.2.2.2 hpO h328 hg1 (nxRo2 hnx1' hTB.2.2), bcB_keep hbc hBc hA1,
      layM_imp hLM1 fun l bc hBL hI _ => ?_⟩, rfl⟩
    have hs := hBL.stackLog
    rw [lay168, kst, ← hlen] at hs
    show (m1.getMem (top + 18446744073709551072#64)).toNat = l.stackLog
    have e72 : vecLen m1 (slot top) = m1.getMem (top + 18446744073709551072#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    rw [← e72, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hI.ok.stackLog.2 (by decide))]


/-- **`S2X`**: `S2B` to `I129X`, with no abort. -/
theorem s2X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnR : 1264 + needR ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hfh : FhWB env p L.fromHalves.idx needF)
    (hro : RoWB env p L.readOod.idx needR) : S2X env p i need := by
  intro Q ret top rest regs m hstk h16 hW h2 hC hCB houts
  have g258 : Goes env p i Q ret top rest regs m 258 I129X := houts (258, I129X) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  exact s2aB p i L hp hL hnM hcp hstk h16 hW hC g472
    (s2bB p i L hp hL hnN hnF hns hfh hstk h16 hW hC hCB g472
      (s2cX p i L hp hL hnR hro hstk h16 hW hC hCB g472 g258))

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s2X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s2X
