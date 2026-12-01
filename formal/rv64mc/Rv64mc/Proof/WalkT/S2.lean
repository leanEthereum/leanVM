/-
  Rv64mc.Proof.WalkT.S2

  `walk`'s part `S2` (template labels 85 to 128): the `Layout` moved from the slot `sp + 0x2c0` to `sp + 0x200`
  (`memcpy` of its last 168 bytes, three stores; `LayW.move`), `stack_log`'s check (`Err` into the result, `X236`),
  `next_scalars(2)` into the slot (`Err` to `X236`; fewer than two scalars a panic), `Digest::from_halves` of the
  two scalars into the root at `sp + 0x380`, `read_ood` into the slot (`Err` to `X236`), then `I129`. Three runs
  between the cuts `I85` (pc 170), `J` (pcs 194 and 234) and `I129` (pc 258); every call through a sealed contract
  (`S2Call`, `nsSealed`).

  ## Main definitions

  * `J`

  ## Main results

  * `s2a`, `s2b`, `s2c`, `s2`
-/

import Rv64mc.Proof.WalkT.S2Call

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `S2`'s cut after `stack_log`'s check (step 97, pc 194) and after the root (step 117, pc 234): `K`, the public
    input in `s6`, `BcT`, `log_inv_rate` (`s2`) from `1` to `4`, the moved `Layout` and `stack_log` (`LayS`). -/
def J : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ BcT env M top (regs .x11) ∧ 1 ≤ (R .x18).toNat ∧
    (R .x18).toNat ≤ 4 ∧ LayS env top regs M

set_option rv_sym.heap true in
/-- `S2` to step 97: the `Layout` moved, `stack_log`'s check. -/
theorem s2a (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 1264 + needM ≤ need) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g194 : Goes env p i Q ret top rest regs m 194 J) : Goes env p i Q ret top rest regs m 170 I85 := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, h21, h20, h19, -, lm, hLay⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hcp' := cpSealed hcp (M1 := M) hlim hW.top_le hal hW.nextAddr_ge
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x21 = M.getMem (top + 18446744073709551056#64) ∧ R .x20 = M.getMem (top + 18446744073709551064#64) ∧
      R .x19 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h21, h20, h19⟩
  clear hR2 hR8 h22 h21 h20 h19
  have hX := PLift.up (And.intro hLay (And.intro hbc hpM))
  clear hLay hbc hpM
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
    obtain ⟨hLay, hbc, hpM⟩ := hX.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => by
      have := cpOut (by omega) hal rfl rfl ha; omega) hret1_17 hret1_15 hlim
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
    have e8 : (top + 18446744073709550872#64).toNat = top.toNat - 744 := by tn
    have e16 : (top + 18446744073709550880#64).toNat = top.toNat - 736 := by tn
    have esl : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have hpO1 := hA1.owned_keep hpO
    obtain ⟨b1, a1⟩ := hB1.slot (a := top + 18446744073709550864#64)
      (v := M.getMem (top + 18446744073709551056#64)) hpO1 (by omega) (by omega) (.inl (by omega)) hlim
    obtain ⟨b2, a2⟩ := b1.slot (a := top + 18446744073709550872#64)
      (v := M.getMem (top + 18446744073709551064#64)) (a1.owned_keep hpO1) (by omega) (by omega) (.inl (by omega)) hlim
    obtain ⟨b3, a3⟩ := b2.slot (a := top + 18446744073709550880#64)
      (v := M.getMem (top + 18446744073709551072#64)) (a2.owned_keep (a1.owned_keep hpO1)) (by omega) (by omega)
      (.inl (by omega)) hlim
    have hA := hA1.trans (a1.trans (a2.trans a3))
    have hcpw := hret1_16
    unfold CpPost at hcpw
    have hLay' := LayW.move hLay (.inr ⟨by omega, by omega⟩) (by omega) (moved (by omega) hal hcpw) hA.next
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
    exact g472 _ _ ⟨⟨rfl, outs2 b3.1 hC hlim⟩, lm, l2⟩
  · have hs := stk_of hc
    rw [← ksl] at hs
    exact g194 _ _ ⟨⟨rfl, rfl, b3, OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, ⟨lm, hLay'⟩, hs⟩

set_option rv_sym.heap true in
/-- `S2` from step 97 to step 117: `next_scalars(2)`, the length checks, `from_halves`. -/
theorem s2b (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF needP : Nat} (hnN : 1264 + needN ≤ need) (hnF : 1264 + needF ≤ need)
    (hnP : 1264 + needP ≤ need) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g234 : Goes env p i Q ret top rest regs m 234 J) : Goes env p i Q ret top rest regs m 194 J := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hns' := nsSealed hns (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
  have hfh' := fhSealed hfh hlim hW.top_le hal
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc hpM))
  clear hLS hbc hpM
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
  rv_symT hp stop [234, 472] with [hL, hlim] using [hns', hfh', hpb]
  · unfold NsPre; exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM⟩ := hX.down
    have hpost := hret1_16
    unfold NsPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA1⟩ := BaseM.call hB hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by have := nsOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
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
      hret4_16 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB1.1 hret4_14 (fun a ha => by have := fhOut (by omega) hal rfl ha; omega)
      hret4_16 hret4_15 hlim
    have hLS4 := hLS1.keep hA4 (by omega) fun b h1 h2 => hr4 b (by omega) fun ho => by
      have := fhOut (by omega) hal rfl ho; omega
    have hA := hA1.trans hA4
    exact g234 _ _ ⟨⟨rfl, rfl, hB4, OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, hLS4⟩

set_option rv_sym.heap true in
/-- `S2` from step 117: `read_ood`, its tag. -/
theorem s2c (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : Whir.ReadOodT.specT env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g258 : Goes env p i Q ret top rest regs m 258 I129) : Goes env p i Q ret top rest regs m 234 J := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hro' := roSealed hro (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc hpM))
  clear hLS hbc hpM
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
  · unfold RoPre; exact ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    obtain ⟨hLS, hbc, hpM⟩ := hX.down
    have hpost := hret1_16
    unfold RoPost at hpost
    obtain ⟨hT, hO, h328, hV⟩ := hpost
    obtain ⟨hB1, hA1⟩ := BaseM.call hB hret1_14 (fun a ha => by have := roOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by have := roOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim
    have hLS1 := hLS.keep hA1 (by omega) fun b h1 h2 => hr1 b (by omega) fun ho => by
      rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hB1.1.1.2.1
    have e0 : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  · obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩
  · have hv := Bus.GkrT.vecOk_of (hV hc)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    exact g258 _ _ ⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1, hv⟩

/-- **`S2`**: the `Layout` moved, `stack_log`'s check, the root, `read_ood`. -/
theorem s2 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needP needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnP : 1264 + needP ≤ need) (hnR : 1264 + needR ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hro : Whir.ReadOodT.specT env p L.readOod.idx needR) : S2 env p i need := by
  intro Q ret top rest regs m hstop hstk h16 hW h2 hC houts
  have g258 : Goes env p i Q ret top rest regs m 258 I129 := houts (258, I129) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  exact s2a p i L hp hL hnM hcp hstk h16 hW hC g472
    (s2b p i L hp hL hnN hnF hnP hns hfh hpb hstop hstk h16 hW hC g472
      (s2c p i L hp hL hnR hro hstop hstk h16 hW hC g472 g258))

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s2
