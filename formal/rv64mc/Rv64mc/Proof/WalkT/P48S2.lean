/-
  Rv64mc.Proof.WalkT.P48S2

  `walk`'s part `S2` to `I129a` (`s2s`): `S2`'s last run (`s2c`, template labels 117 to 128: `read_ood`, its tag)
  again, ending at `I129a`, which adds `s3 = -1` (set at label 125, before the tag's test) to `I129`; `P48` needs it.
  The first two runs are `S2`'s `s2a`, `s2b`.

  ## Main results

  * `s2cs`, `s2s`
-/

import Rv64mc.Proof.WalkT.S2
import Rv64mc.Proof.WalkT.CutsA

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- `S2` from step 117 to `I129a`: `read_ood`, its tag, `s3 = -1`. -/
theorem s2cs (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : Whir.ReadOodT.specT env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 X236)
    (g258 : Goes env p i Q ret top rest regs m 258 I129a) : Goes env p i Q ret top rest regs m 234 J := by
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
    exact g258 _ _ ⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1, hv⟩, rfl⟩

/-- **`S2` to `I129a`**: the `Layout` moved, `stack_log`'s check, the root, `read_ood`, `s3 = -1`. -/
theorem s2s (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needP needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnP : 1264 + needP ≤ need) (hnR : 1264 + needR ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hro : Whir.ReadOodT.specT env p L.readOod.idx needR) : S2s env p i need := by
  intro Q ret top rest regs m hstop hstk h16 hW h2 hC houts
  have g258 : Goes env p i Q ret top rest regs m 258 I129a := houts (258, I129a) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 X236 := houts (472, X236) (by simp)
  exact s2a p i L hp hL hnM hcp hstk h16 hW hC g472
    (s2b p i L hp hL hnN hnF hnP hns hfh hpb hstop hstk h16 hW hC g472
      (s2cs p i L hp hL hnR hro hstop hstk h16 hW hC g472 g258))

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.s2s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.s2s
