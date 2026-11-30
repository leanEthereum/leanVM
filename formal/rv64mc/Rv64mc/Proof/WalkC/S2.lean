/-
  Rv64mc.Proof.WalkC.S2

  `walk`'s combined part `S2` (pc 170 from `I85C` to `I129C` at pc 258, or `X236C` at pc 472): `s2aC`, `s2bC`
  (`S2A.lean`) and here `s2cC`, `WalkB.s2cY`'s run with no abort carrying `WalkW.s2cW`'s Model facts. `read_ood` is
  called by its no-abort contract and its partial one at once (`roSealedC`, at the `stack_log` word of the moved
  `Layout`): where the Model's `read_ood` fails the slot holds `Err` and the whole run fails (`X236C`); where it
  returns the point and the value, the rest is `kBus` (`F129`) beside `I129Y`.

  ## Main results

  * `s2cC`, `s2C`
-/

import Rv64mc.Proof.WalkC.S2A

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.WalkT (Goes Ctx BaseM sp tr RoPre RoPost tOut outs3 mem_call)
open Rv64mc.Proof.WalkW (RunEq)
open Rv64mc.Proof.WalkB (CtxB k45 k2 CpWB NsWE2 FhWB RoWB RoPreB RoPostB fitRo2 nxRo2 lay168)
open Rv64mc.Proof.WalkB.S2H
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`S2C` from step 117**: `read_ood` with no abort and the Model's point and value, to `I129C`. -/
theorem s2cC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : RoWB env p L.readOod.idx needR)
    (hroF : Spec.Whir.Transcript.readOodSpec env p L.readOod.idx needR)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (g472 : Goes env p i Q ret top rest regs m 472 (X236C bc pi pf))
    (g258 : Goes env p i Q ret top rest regs m 258 (I129C bc pi pf)) :
    Goes env p i Q ret top rest regs m 234 (J2C bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, hTB, hBc, hLM⟩, layout, rows, rate, root, tk,
    ⟨hRun, hTA⟩, h18, hBL, hD, hbl, hsl⟩ := hI
  unfold WalkW.S2P.kO at hRun
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hsw := WalkW.S2P.stk_word hBL
  have hro' := roSealedC hro hroF (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
    hTB.1 hTB.2.1 hLS.2.1 hLS.2.2 (fitRo2 hTB.2.2 hCB.fit) hTA (s := layout.stackLog) (by omega) hsw
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  have hF := PLift.up (And.intro hRun (And.intro h18 (And.intro hBL (And.intro hD (And.intro hbl hsl)))))
  clear hLS hbc hpM hTB hBc hLM hCB hRun hTA h18 hBL hD hbl hsl hsw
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
    unfold RoPostC RoPostB at hpost
    obtain ⟨⟨hpost, hok1, hnx1'⟩, hRF⟩ := hpost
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
  · obtain ⟨hRun, -⟩ := hF.down
    have hnone : (Model.readOodRust layout.stackLog 15).run tk = none := by
      cases hr : (Model.readOodRust layout.stackLog 15).run tk with
      | none => rfl
      | some q =>
        obtain ⟨⟨z, v⟩, t'⟩ := q
        unfold WalkW.S2P.RoF2 at hRF
        rw [hr] at hRF
        exact absurd hc hRF.1
    obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩,
      WalkW.S2P.retW_err3 (RunEq.bind_none hRun hnone)⟩
  · have hv := Bus.GkrT.vecOk_of (hV hc)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    obtain ⟨hg1, hlen⟩ := hok1 hc
    have e0' : (WalkB.lay top).toNat = top.toNat - 752 := e0
    have hLM1 := layM_move hLM hA1 hbc hLS.1.choose_spec.2.2.2.2.2.2.1 fun o h1 h2 => by
      have e : (WalkB.lay top + BitVec.ofNat 64 o).toNat = top.toNat - 752 + o := by
        rw [toNat_add_ofNat (by omega), e0']
      exact k1 _ (by omega) (by omega)
    have esl : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have kst := k1 (top + 18446744073709551032#64) (by omega) (by omega)
    obtain ⟨hRun, h18, hBL, hD, hbl, hsl⟩ := hF.down
    cases hr : (Model.readOodRust layout.stackLog 15).run tk with
    | none =>
      unfold WalkW.S2P.RoF2 at hRF
      rw [hr] at hRF
      exact absurd hRF hc
    | some q =>
      obtain ⟨⟨z, v⟩, t'⟩ := q
      unfold WalkW.S2P.RoF2 at hRF
      rw [hr] at hRF
      obtain ⟨-, hFr, hv1, hv2, hT1⟩ := hRF
      have hzl := WalkW.S2P.readOod_len hr
      obtain ⟨hES, -⟩ := WalkW.S2P.fresh_slice hFr (by omega)
      have hRun1 := RunEq.bind_some hRun hr
      obtain ⟨lm1, hLW⟩ := hLS.1
      have hBL1 := WalkW.S2P.lay_keep hBL hA1 (fun b h1 h2 => hr1 b (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega) (by omega) hbc hLW.2.2.2.2.2.2.1
      have hD1 := WalkW.S2P.root_keep hD (fun b h1 h2 => hr1 b (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega) (by omega) hal
      have hq1 : 1 ≤ rate.toNat := h18 ▸ h18a
      have hq4 : rate.toNat ≤ 4 := h18 ▸ h18b
      refine g258 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1,
        hv⟩, tb_mk hTB.2.1 hA1 hB.2.2.2 hpO h328 hg1 (nxRo2 hnx1' hTB.2.2), bcB_keep hbc hBc hA1,
        layM_imp hLM1 fun l bc' hBL' hI' hP => ⟨?_, hP⟩, rfl⟩,
        ⟨layout, rows, rate, root, z, v⟩, t', ⟨hRun1, hT1⟩, ⟨hbl, hsl.1, hsl.2, hq1, hq4, hzl⟩, hBL1, hD1, h18, hES,
        hv1, hv2⟩
      have hs := hBL'.stackLog
      rw [lay168, kst, ← hlen] at hs
      show (m1.getMem (top + 18446744073709551072#64)).toNat = l.stackLog
      have e72 : vecLen m1 (WalkB.slot top) = m1.getMem (top + 18446744073709551072#64) := by
        rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
      rw [← e72, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hI'.ok.stackLog.2 (by decide))]

/-- **`S2C`**: from `I85C`, the `Layout` moved, `stack_log`'s check, the root, `read_ood`, with no abort and the
    Model's run stepped to `kBus` (`I129C`) or failing with the result's `Err` stored (`X236C`). -/
theorem s2C (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnR : 1264 + needR ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hnsF : Spec.Transcript.NextScalars.spec env p L.nextScalars.idx needN)
    (hfh : FhWB env p L.fromHalves.idx needF) (hro : RoWB env p L.readOod.idx needR)
    (hroF : Spec.Whir.Transcript.readOodSpec env p L.readOod.idx needR) : S2C env p i need := by
  intro bc pi pf Q ret top rest regs m hstk h16 hW h2 hC hCB _ _ houts
  have g258 : Goes env p i Q ret top rest regs m 258 (I129C bc pi pf) := houts (258, I129C) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 (X236C bc pi pf) := houts (472, X236C) (by simp)
  exact s2aC p i L hp hL hnM hcp hstk h16 hW hC g472
    (s2bC p i L hp hL hnN hnF hns hnsF hfh hstk h16 hW hC hCB g472
      (s2cC p i L hp hL hnR hro hroF hstk h16 hW hC hCB g472 g258))

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s2C' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s2C
