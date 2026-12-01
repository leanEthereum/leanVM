/-
  Rv64mc.Proof.WalkC.S2A

  `walk`'s combined part `S2`, its first two runs (template labels 85 to 117): `WalkB.s2aY` and `WalkB.s2bY` with no
  abort, carrying `WalkW.s2aW`'s and `WalkW.s2bW`'s Model facts. The `Layout` moved to `sp + 0x200` (`memcpy` by its
  no-abort contract), `stack_log`'s check failing `kLay`'s `require` (`X236C`) or passing to `J1C`; then
  `next_scalars(2)` (`nsSealedC2`: on `Err` the whole run fails, else two elements, so the bounds checks never fail),
  `from_halves` (`fhSealedC`, the Model's root at `sp + 0x380`), to `J2C`.

  ## Main results

  * `s2aC`, `s2bC`
-/

import Rv64mc.Proof.WalkC.S2Call

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.WalkT (Goes Ctx BaseM sp tr CpPre CpPost NsPre NsPost FhPre cpOut nsOut fhOut tOut moved stk_of
  ld_goals outs2 outs3 mem_call)
open Rv64mc.Proof.WalkW (RunEq rootA)
open Rv64mc.Proof.WalkB (CtxB k45 JY CpWB NsWE2 FhWB CpPostB NsPreB2 NsPostB2 cpSealedB fitNs2 nx565 st3L st3L_next)
open Rv64mc.Proof.WalkB.S2H
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`S2C` to step 97**: the `Layout` moved, `stack_log`'s check, with no abort and the Model's `kLay`. -/
theorem s2aC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 1264 + needM ≤ need) (hcp : CpWB env p L.memcpy.idx needM)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 (X236C bc pi pf))
    (g194 : Goes env p i Q ret top rest regs m 194 (J1C bc pi pf)) :
    Goes env p i Q ret top rest regs m 170 (I85C bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, h21, h20, h19, -, lm, hLay⟩, hTB, hBc, hLM⟩, layout, rows,
    rate, tk, ⟨hRun, hTA⟩, h18, hBL, ⟨lm0, hbl⟩, hrows⟩ := hI
  have hsl := (Layout.LayoutOkModel.buildLayoutRust_ok hbl hrows).stackLog
  rw [WalkW.S2P.kLay_eq] at hRun
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hcp' := cpSealedB hcp (M1 := M) hlim hW.top_le hal hW.nextAddr_ge
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x21 = M.getMem (top + 18446744073709551056#64) ∧ R .x20 = M.getMem (top + 18446744073709551064#64) ∧
      R .x19 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h21, h20, h19⟩
  clear hR2 hR8 h22 h21 h20 h19
  have hX := PLift.up (And.intro hLay (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  have hF := PLift.up (And.intro hRun (And.intro hTA (And.intro h18 (And.intro hBL (And.intro hbl hsl)))))
  clear hLay hbc hpM hTB hBc hLM hRun hTA h18 hBL hbl hsl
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
    obtain ⟨hRun, hTA, h18, hBL, hbl, hsl⟩ := hF.down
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
    have hBL' := WalkW.S2P.builtLayoutAt_agree hBL hA (fun c h1 h2 => by
      have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      exact hmv (BitVec.ofNat 64 c) (by rw [ec]; omega) (by rw [ec]; omega)) hLay.2.2.2.2.2.2.1 hbc.2.1 hbc.2.2.1
    have hw : m1.getMem (top + 18446744073709551032#64) = BitVec.ofNat 64 layout.stackLog := by
      rw [← ksl]; exact WalkW.S2P.stk_word hBL'
  · have hn : ¬ (16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30) := by
      rw [hw] at hc
      rintro ⟨h1, h2⟩
      have := hsl.2
      bv_omega
    have hnone := RunEq.bind_none hRun (by simp only [WalkW.S2P.require_run, hn, ↓reduceIte])
    obtain ⟨l1, n1⟩ := hLay'.set_out (top := top) (r := regs .x10) (v := 18446744073709551615#64) hhS (by omega)
      (by have := b3.1.1.2.1; omega) (by omega)
    obtain ⟨l2, -⟩ := l1.set_out (top := top) (r := regs .x10 + 8#64) (v := 28#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) (by rw [n1]; have := b3.1.1.2.1; omega) (by omega)
    exact g472 _ _ ⟨⟨⟨rfl, outs2 b3.1 hC hlim⟩, lm, l2⟩, WalkW.S2P.retW_err2 hnone⟩
  · have hs := stk_of hc
    rw [← ksl] at hs
    have hy : 16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30 := by
      have := hsl.2
      have hs' := hs
      rw [ksl, hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hs'
      exact hs'
    have hRun' := RunEq.bind_some hRun (a := ()) (t' := tk)
      (by simp only [WalkW.S2P.require_run, hy, and_self, ↓reduceIte])
    have hTA' := WalkW.S2P.trAt_keep hTA hA (fun b h1 h2 => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact hr1 b (by omega) fun ho => by have := cpOut (by omega) hal rfl rfl ho; omega)
      (by omega) hB.2.2.2 hpO
    have hk1 : ∀ a : Word, a.toNat + 8 ≤ top.toNat - 752 → top.toNat ≤ a.toNat + 1264 →
        m1.getMem a = M.getMem a := fun a h1 h2 => hr1 a h2 fun ho => by
      have := cpOut (by omega) hal rfl rfl ho; omega
    refine g194 _ _ ⟨⟨⟨⟨rfl, rfl, b3, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b,
      ⟨lm, hLay'⟩, hs⟩, tb_mk hTB.2.1 hA hB.2.2.2 hpO ?_ ?_ ?_, bcB_keep hbc hBc hA,
      layM_move hLM hA hbc hLay.2.2.2.2.2.2.1 fun o h1 h2 => ?_⟩,
      layout, rows, rate, tk, ⟨hRun', hTA'⟩, h18, hBL', ⟨lm0, hbl⟩, hy⟩
    · rw [st3L (by omega) (.inl (by rw [toNat_add_ofNat (by omega)]; omega)), hk1 _
        (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
    · show _ = 0#64
      rw [st3L (by omega) (.inl (by omega)), hk1 _ (by omega) (by omega)]
      exact hTB.1
    · rw [st3L_next hlim]; have := hTB.2.2; omega
    · exact hmv (BitVec.ofNat 64 o) (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)

set_option rv_sym.heap true in
/-- **`S2C` from step 97 to step 117**: `next_scalars(2)`, the length checks (never failing: two elements),
    `from_halves`, with no abort and the Model's root. -/
theorem s2bC (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 1264 + needN ≤ need) (hnF : 1264 + needF ≤ need)
    (hns : NsWE2 env p L.nextScalars.idx needN) (hnsF : Spec.Transcript.NextScalars.spec env p L.nextScalars.idx needN)
    (hfh : FhWB env p L.fromHalves.idx needF)
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (g472 : Goes env p i Q ret top rest regs m 472 (X236C bc pi pf))
    (g234 : Goes env p i Q ret top rest regs m 234 (J2C bc pi pf)) :
    Goes env p i Q ret top rest regs m 194 (J1C bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, hTB, hBc, hLM⟩, layout, rows, rate, tk, ⟨hRun, hTA⟩,
    h18, hBL, hbl, hsl⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealedC2 hns hnsF (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
    hTB.1 hTB.2.1 (fitNs2 hTB.2.2 hCB.fit) hTA
  have hfh' := fhSealedC hfh hlim hW.top_le hal
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc (And.intro hpM (And.intro hTB (And.intro hBc hLM)))))
  have hF := PLift.up (And.intro hRun (And.intro hTA (And.intro h18 (And.intro hBL (And.intro hbl hsl)))))
  clear hLS hbc hpM hTB hBc hLM hCB hRun hTA h18 hBL hbl hsl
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
    unfold NsPostC2 NsPostB2 at hpost
    obtain ⟨⟨hpost, hg1, hlen1, hnx1'⟩, hNF⟩ := hpost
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
    have hsl : WalkB.slot top + 16#64 = top + 18446744073709551072#64 := by rw [BitVec.add_assoc]; rfl
  · obtain ⟨hRun, -⟩ := hF.down
    have hnone : (Model.TM.nextScalars 2).run tk = none := by
      cases hr : (Model.TM.nextScalars 2).run tk with
      | none => rfl
      | some q =>
        unfold WalkW.S2P.Ns2F at hNF
        rw [hr] at hNF
        exact absurd hc (WalkW.S2P.fresh_tag hNF.1)
    obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩,
      WalkW.S2P.retW_err3 (RunEq.bind_none hRun hnone)⟩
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
    unfold FhPostC at hn4
    obtain ⟨hfP, hn4⟩ := hn4
    have k4 : ∀ a : Word, top.toNat ≤ a.toNat + 752 → a.toNat + 568 ≤ top.toNat → m4.getMem a = M.getMem a :=
      fun a h1 h2 =>
      (hr4 a (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega).trans
        (hr1 a (by omega) fun ho => by rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega)
    have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by rw [toNat_add_ofNat (by omega), etr]; omega
    obtain ⟨hRun, -, h18, hBL, hbl, hsl⟩ := hF.down
    cases hr : (Model.TM.nextScalars 2).run tk with
    | none =>
      unfold WalkW.S2P.Ns2F at hNF
      rw [hr] at hNF
      exact absurd hNF hc_1
    | some q =>
      obtain ⟨xs, t'⟩ := q
      unfold WalkW.S2P.Ns2F at hNF
      rw [hr] at hNF
      obtain ⟨hFr, hT1⟩ := hNF
      have hlen : xs.length = 2 := Model.Returns.nextScalars 2 tk xs t' hr
      obtain ⟨-, hel⟩ := WalkW.S2P.fresh_slice hFr (by omega)
      obtain ⟨pg0, pg1⟩ := WalkW.S2P.pair_get hel hlen
      have hD : DigestAt m4 (rootA top)
          (Model.digestFromHalvesRust (Model.limbs (xs.getD 0 0)) (Model.limbs (xs.getD 1 0))) :=
        ⟨by simp [Model.digestFromHalvesRust, Model.length_toLeBytes], by rw [pg0, pg1]; exact hfP.1⟩
      have hRun1 := RunEq.bind_some hRun hr
      unfold WalkW.S2P.cR at hRun1
      have hRun2 := RunEq.bind_some hRun1 (WalkW.S2P.ghostRoot_run _ _ _ t')
      have hT4 := WalkW.S2P.trAt_keep hT1 hA4 (fun b h1 h2 => hr4 b (by omega) fun ho => by
        have := fhOut (by omega) hal rfl ho; omega) (by omega) hB1.2.2.2 hpO1
      obtain ⟨lm0, hLW⟩ := hLS.1
      obtain ⟨lm1, hLW1⟩ := hLS1.1
      have hBL1 := WalkW.S2P.lay_keep hBL hA1 (fun b h1 h2 => hr1 b (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega) (by omega) hbc hLW.2.2.2.2.2.2.1
      have hBL4 := WalkW.S2P.lay_keep hBL1 hA4 (fun b h1 h2 => hr4 b (by omega) fun ho => by
        have := fhOut (by omega) hal rfl ho; omega) (by omega) (hbc.keep hA1) hLW1.2.2.2.2.2.2.1
      refine g234 _ _ ⟨⟨⟨⟨rfl, rfl, hB4, WalkT.OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, hLS4⟩,
        tb_mk hTB.2.1 hA hB.2.2.2 hpO ?_ ?_ ?_, bcB_keep hbc hBc hA,
        layM_move hLM hA hbc hLS.1.choose_spec.2.2.2.2.2.2.1 fun o h1 h2 => ?_⟩,
        layout, rows, rate, _, _, ⟨hRun2, WalkW.S2P.trAt_roots hT4 _⟩, h18, hBL4, hD, hbl, hsl⟩
      · rw [hr4 (tr top + 328#64) (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega]; exact h328
      · show _ = 0#64
        rw [hr4 (tr top) (by omega) fun ho => by have := fhOut (by omega) hal rfl ho; omega]; exact hg1
      · exact nx565 hn4 hnx1' hTB.2.2
      · have e0' : (WalkB.lay top).toNat = top.toNat - 752 := e0
        have e : (WalkB.lay top + BitVec.ofNat 64 o).toNat = top.toNat - 752 + o := by
          rw [toNat_add_ofNat (by omega), e0']
        exact k4 _ (by omega) (by omega)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.s2bC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s2bC
