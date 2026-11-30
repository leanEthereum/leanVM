/-
  Rv64mc.Proof.WalkB.S2Y

  `walk`'s part `S2Y` (pc 170 from `I85Y` to `I129Y` at pc 258, or pc 472) with no abort: `S2.lean`'s runs `s2aB`,
  `s2bB` and `S2X.lean`'s `s2cX` again, between the cuts `JY k45` (pc 194) and `JY (k45 + 565)` (pc 234), which
  carry the Model layout's `BusColsOk` (`LayM`'s predicate, moved and kept with the `Layout` by `layM_move`).

  ## Main definitions

  * `JY`

  ## Main results

  * `s2aY`, `s2bY`, `s2cY`, `s2Y`
-/

import Rv64mc.Proof.WalkB.S2X
import Rv64mc.Proof.WalkB.DefsY

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.WalkT (Inv Goes Ctx BaseM BcT sp tr Agree I85 I129 X236 J LayS CpPre CpPost NsPre NsPost FhPre
  RoPre RoPost cpOut nsOut fhOut tOut moved stk_of ld_goals outs2 outs3 mem_call)
open Rv64mc.Proof.WalkB.S2H
open Rv64mc.Proof.Layout.LayoutOkB (BusColsOk)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `JB` with the Model layout `BusColsOk`. -/
def JY (c : Nat) : Inv := fun env ret top regs m R M =>
  J env ret top regs m R M ∧ TB env top m c M ∧ BcB env top regs M ∧ LayM env M (lay top) BusColsOk

set_option rv_sym.heap true in
/-- `S2Y` to step 97: `s2aB`'s run, `BusColsOk` moved with the `Layout`. -/
theorem s2aY (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 1264 + needM ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g194 : Goes env p i Q ret top rest regs m 194 (JY k45)) : Goes env p i Q ret top rest regs m 170 I85Y := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, h21, h20, h19, -, lm, hLay⟩, hTB, hBc, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hcp' := cpSealedB hcp (M1 := M) hlim hW.top_le hal hW.nextAddr_ge
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x21 = M.getMem (top + 18446744073709551056#64) ∧ R .x20 = M.getMem (top + 18446744073709551064#64) ∧
      R .x19 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h21, h20, h19⟩
  clear hR2 hR8 h22 h21 h20 h19
  have hX := PLift.up (And.intro hLay (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  clear hLay hbc hpM hTB hBc hLM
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
  rv_symT hp stop [194, 472] with [hL, hlim] using [hcp']
  · unfold CpPre; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hLay, hbc, hpM, hTB, hBc, hLM⟩ := hX.down
    have hcpB := hret1_16
    unfold CpPostB at hcpB
    obtain ⟨hcpw, hcpn⟩ := hcpB
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => by
      have := cpOut (by omega) hal rfl rfl ha; omega) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by
      have := cpOut (by omega) hal rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
    have e8 : (top + 18446744073709550872#64).toNat = top.toNat - 744 := by tn
    have e16 : (top + 18446744073709550880#64).toNat = top.toNat - 736 := by tn
    have esl : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have etr : (tr top).toNat = top.toNat - 1112 := by tn
    have hpO1 := hA1.owned_keep hpO
    obtain ⟨b1, a1⟩ := hB1.slot (a := top + 18446744073709550864#64)
      (v := M.getMem (top + 18446744073709551056#64)) hpO1 (by omega) (by omega) (.inl (by omega)) hlim
    obtain ⟨b2, a2⟩ := b1.slot (a := top + 18446744073709550872#64)
      (v := M.getMem (top + 18446744073709551064#64)) (a1.owned_keep hpO1) (by omega) (by omega) (.inl (by omega)) hlim
    obtain ⟨b3, a3⟩ := b2.slot (a := top + 18446744073709550880#64)
      (v := M.getMem (top + 18446744073709551072#64)) (a2.owned_keep (a1.owned_keep hpO1)) (by omega) (by omega)
      (.inl (by omega)) hlim
    have hA := hA1.trans (a1.trans (a2.trans a3))
    unfold CpPost at hcpw
    have hmv := moved (by omega) hal hcpw
    have hLay' := WalkT.LayW.move hLay (.inr ⟨by omega, by omega⟩) (by omega) hmv hA.next
      (fun x hx => hA.below x hx)
    have ksl : (((m1.setMem (top + 18446744073709550864#64) (M.getMem (top + 18446744073709551056#64))).setMem
        (top + 18446744073709550872#64) (M.getMem (top + 18446744073709551064#64))).setMem
        (top + 18446744073709550880#64) (M.getMem (top + 18446744073709551072#64))).getMem
        (top + 18446744073709551032#64) = m1.getMem (top + 18446744073709551032#64) := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · obtain ⟨l1, n1⟩ := hLay'.set_out (top := top) (r := regs .x10) (v := 18446744073709551615#64) hhS (by omega)
      (by have := b3.1.1.2.1; omega) (by omega)
    obtain ⟨l2, -⟩ := l1.set_out (top := top) (r := regs .x10 + 8#64) (v := 28#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) (by rw [n1]; have := b3.1.1.2.1; omega) (by omega)
    exact g472 _ _ ⟨⟨rfl, WalkT.outs2 b3.1 hC hlim⟩, lm, l2⟩
  · have hs := stk_of hc
    rw [← ksl] at hs
    have hk1 : ∀ a : Word, a.toNat + 8 ≤ top.toNat - 752 → top.toNat ≤ a.toNat + 1264 →
        m1.getMem a = M.getMem a := fun a h1 h2 => hr1 a h2 fun ho => by
      have := cpOut (by omega) hal rfl rfl ho; omega
    refine g194 _ _ ⟨⟨⟨rfl, rfl, b3, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b,
      ⟨lm, hLay'⟩, hs⟩, tb_mk hTB.2.1 hA hB.2.2.2 hpO ?_ ?_ ?_, bcB_keep hbc hBc hA,
      layM_move hLM hA hbc hLay.2.2.2.2.2.2.1 fun o h1 h2 => ?_⟩
    · rw [st3L (by omega) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)), hk1 _
        (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    · show _ = 0#64
      rw [st3L (by omega) (.inl (by omega)), hk1 _ (by omega) (by omega)]
      exact hTB.1
    · rw [st3L_next hlim]; have := hTB.2.2; omega
    · exact hmv (BitVec.ofNat 64 o) (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)


set_option rv_sym.heap true in
/-- `S2Y` from step 97 to step 117: `s2bB`'s run, `BusColsOk` kept with the `Layout`. -/
theorem s2bY (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 1264 + needN ≤ need) (hnF : 1264 + needF ≤ need)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hfh : FhWB env p L.fromHalves.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g234 : Goes env p i Q ret top rest regs m 234 (JY (k45 + 565))) :
    Goes env p i Q ret top rest regs m 194 (JY k45) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, hTB, hBc, hLM⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealedB2 hns (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO) hTB.1
    hTB.2.1 (fitNs2 hTB.2.2 hCB.fit)
  have hfh' := fhSealedB hfh hlim hW.top_le hal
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
  rv_symT hp stop [234, 472] with [hL, hlim] using [hns', hfh']
  · unfold NsPreB2 NsPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM, hTB, hBc, hLM⟩ := hX.down
    have hpost := hret1_16
    unfold NsPostB2 at hpost
    obtain ⟨hpost, hg1, hlen1, hnx1'⟩ := hpost
    unfold NsPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA1⟩ := WalkT.BaseM.call hB hret1_14 (fun a ha => by
      have := WalkT.nsOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by
      have := WalkT.nsOut (by omega) rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
    have etr : (tr top).toNat = top.toNat - 1112 := by tn
    have hsl : slot top + 16#64 = top + 18446744073709551072#64 := by rw [BitVec.add_assoc]; rfl
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · exfalso; have h2 := hlen1 hc_1; rw [hsl, hc] at h2; exact absurd h2 (by decide)
  · exfalso; have h2 := hlen1 hc_1; rw [hsl, hc] at h2; exact absurd h2 (by decide)
  iterate 8
    first
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.2.1
      | exact (ld_goals hV hnx1 hW hc_1 hc_2 hc).2.2.2.2.2.2.2
  · unfold FhPre; exact ⟨rfl, rfl⟩
  · have hpO1 := hA1.owned_keep hpO
    obtain ⟨hB4, hA4⟩ := hB1.callKeep hpO1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB1.1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_17 hret4_15 hlim
    have hLS4 := hLS1.keep hA4 (by omega) fun b h1 h2 => hr4 b (by omega) fun ho => by
      have := fhOut (by omega) hal rfl ho; omega
    have hA := hA1.trans hA4
    have hn4 := hret4_16
    unfold FhPostB at hn4
    have k4 : ∀ a : Word, top.toNat ≤ a.toNat + 752 → a.toNat + 568 ≤ top.toNat → m4.getMem a = M.getMem a :=
      fun a h1 h2 =>
      (hr4 a (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega).trans
        (hr1 a (by omega) fun ho => by rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega)
    have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by rw [toNat_add_ofNat (by omega), etr]; omega
    refine g234 _ _ ⟨⟨⟨rfl, rfl, hB4, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, hLS4⟩,
      tb_mk hTB.2.1 hA hB.2.2.2 hpO ?_ ?_ ?_, bcB_keep hbc hBc hA,
      layM_move hLM hA hbc hLS.1.choose_spec.2.2.2.2.2.2.1 fun o h1 h2 => ?_⟩
    · rw [hr4 (tr top + 328#64) (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega]; exact h328
    · show _ = 0#64
      rw [hr4 (tr top) (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega]; exact hg1
    · exact nx565 hn4 hnx1' hTB.2.2
    · have e0' : (lay top).toNat = top.toNat - 752 := e0
      have e : (lay top + BitVec.ofNat 64 o).toNat = top.toNat - 752 + o := by
        rw [toNat_add_ofNat (by omega), e0']
      exact k4 _ (by omega) (by omega)


set_option rv_sym.heap true in
/-- `S2Y` from step 117: `S2X.lean`'s `s2cX` to `I129Y`, `BusColsOk` kept with the `Layout`. -/
theorem s2cY (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : RoWB env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g258 : Goes env p i Q ret top rest regs m 258 I129Y) :
    Goes env p i Q ret top rest regs m 234 (JY (k45 + 565)) := by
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
    refine g258 _ _ ⟨⟨⟨rfl, rfl, hB1, WalkT.OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1,
      hv⟩, tb_mk hTB.2.1 hA1 hB.2.2.2 hpO h328 hg1 (nxRo2 hnx1' hTB.2.2), bcB_keep hbc hBc hA1,
      layM_imp hLM1 fun l bc hBL hI hP => ⟨?_, hP⟩, rfl⟩
    have hs := hBL.stackLog
    rw [lay168, kst, ← hlen] at hs
    show (m1.getMem (top + 18446744073709551072#64)).toNat = l.stackLog
    have e72 : vecLen m1 (slot top) = m1.getMem (top + 18446744073709551072#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    rw [← e72, hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hI.ok.stackLog.2 (by decide))]

/-- **`S2Y`**: `S2B` from `I85Y` to `I129Y`, with no abort. -/
theorem s2Y (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnR : 1264 + needR ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hfh : FhWB env p L.fromHalves.idx needF)
    (hro : RoWB env p L.readOod.idx needR) : S2Y env p i need := by
  intro Q ret top rest regs m hstk h16 hW h2 hC hCB houts
  have g258 : Goes env p i Q ret top rest regs m 258 I129Y := houts (258, I129Y) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  exact s2aY p i L hp hL hnM hcp hstk h16 hW hC g472
    (s2bY p i L hp hL hnN hnF hns hfh hstk h16 hW hC hCB g472
      (s2cY p i L hp hL hnR hro hstk h16 hW hC hCB g472 g258))

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s2Y' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s2Y
