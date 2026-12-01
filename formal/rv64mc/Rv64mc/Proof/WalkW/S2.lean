/-
  Rv64mc.Proof.WalkW.S2

  `walk`'s functional part `S2` (template labels 85 to 128), from `I85Ws` (`I85W` with the six announced rows) to
  `I129Wa` (`I129W` with `s3 = -1`) and the error exit `X236W`: `s2aW` (the `Layout` moved, `stack_log`'s check),
  `s2bW` (the root), and here `s2cW`, `WalkT.s2cs` re-run with `read_ood`'s partial contract (`roSealed2`). Where
  the Model's `read_ood` fails the slot holds `Err` and the whole run fails; where it returns the point and the value,
  the code keeps the point's slice in `s5`, `s4` and the value's limbs in `s11`, `s9` (`FrR`), and the rest is `kBus`
  (`F129`), the point of `stack_log` elements (`readOod_len`, `GhOk`). The exit carries `s3 = -1` (`I129Wa`, as
  `WalkT.s2cs`'s `I129a`), which `verify_bus_balance`'s tag test (`P48W`) compares with.

  ## Main definitions

  * `I129Wa`, `S2Ws`

  ## Main results

  * `s2cW`, `s2Ws`
-/

import Rv64mc.Proof.WalkW.S2B
import Rv64mc.Proof.WalkT.CutsA

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `I129W` with `s3 = -1` (`WalkT.I129a`, set at label 125, before the tag's test): `verify_bus_balance`'s tag
    test compares with it. -/
abbrev I129Wa : InvW := fun bc pi pf env ret top regs m R M => I129a env ret top regs m R M ∧ F129 env bc pi pf top R M

set_option rv_sym.heap true in
/-- **`S2W` from step 117**: `read_ood`, its tag. -/
theorem s2cW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need) (hro : Whir.ReadOodT.specT env p L.readOod.idx needR)
    (hroF : Spec.Whir.Transcript.readOodSpec env p L.readOod.idx needR)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf))
    (g258 : Goes env p i Q ret top rest regs m 258 (I129Wa bc pi pf)) :
    Goes env p i Q ret top rest regs m 234 (J2W bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, hLS⟩, layout, rows, rate, root, tk, ⟨hRun, hTA⟩, h18, hBL,
    hD, hbl, hsl⟩ := hI
  unfold S2P.kO at hRun
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hro' := S2P.roSealed2 hro hroF (M1 := M) hlim hW.top_le hal hB.2.1 hB.2.2.1 (by rw [hB.2.2.2]; exact hpO)
    hTA (s := layout.stackLog) (by omega)
  have hsw := S2P.stk_word hBL
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hLS (And.intro hbc hpM))
  have hF := PLift.up (And.intro hRun (And.intro h18 (And.intro hBL (And.intro hD (And.intro hbl
    (And.intro hsl hsw))))))
  clear hLS hbc hpM hRun hTA h18 hBL hD hbl hsl hsw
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
  · unfold S2P.RoPre2 RoPre; exact ⟨⟨rfl, rfl, rfl, rfl⟩, hF.down.2.2.2.2.2.2⟩
  all_goals
    obtain ⟨hLS, hbc, hpM⟩ := hX.down
    have hpost := hret1_16
    unfold S2P.RoPost2 at hpost
    obtain ⟨hRo, hRF⟩ := hpost
    unfold RoPost at hRo
    obtain ⟨hT, hO, h328, hV⟩ := hRo
    obtain ⟨hB1, hA1⟩ := BaseM.call hB hret1_14 (fun a ha => by have := roOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim hT hO h328
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by have := roOut (by omega) rfl rfl ha; omega)
      hret1_17 hret1_15 hlim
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
        unfold S2P.RoF2 at hRF
        rw [hr] at hRF
        exact absurd hc hRF.1
    obtain ⟨lm, hl⟩ := hLS1.1
    exact g472 _ _ ⟨⟨⟨rfl, outs3 hB1.1 hC hlim⟩, lm, hl.out3 hhS hwS'.2 (by omega) hnx1 (by omega)⟩,
      S2P.retW_err3 (RunEq.bind_none hRun hnone)⟩
  · obtain ⟨hRun, h18, hBL, hD, hbl, hsl, -⟩ := hF.down
    cases hr : (Model.readOodRust layout.stackLog 15).run tk with
    | none =>
      unfold S2P.RoF2 at hRF
      rw [hr] at hRF
      exact absurd hRF hc
    | some q =>
      obtain ⟨⟨z, v⟩, t'⟩ := q
      unfold S2P.RoF2 at hRF
      rw [hr] at hRF
      obtain ⟨-, hFr, hv1, hv2, hT1⟩ := hRF
      have hzl := S2P.readOod_len hr
      obtain ⟨hES, -⟩ := S2P.fresh_slice hFr (by omega)
      have hRun1 := RunEq.bind_some hRun hr
      obtain ⟨lm1, hLW⟩ := hLS.1
      have hBL1 := S2P.lay_keep hBL hA1 (fun b h1 h2 => hr1 b (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega) (by omega) hbc hLW.2.2.2.2.2.2.1
      have hD1 := S2P.root_keep hD (fun b h1 h2 => hr1 b (by omega) fun ho => by
        rcases tOut (by decide) (by omega) rfl rfl ho with h | h <;> omega) (by omega) hal
      have hv := Bus.GkrT.vecOk_of (hV hc)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
      have hr1 : 1 ≤ rate.toNat := h18 ▸ h18a
      have hr4 : rate.toNat ≤ 4 := h18 ▸ h18b
      exact g258 _ _ ⟨⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, h18a, h18b, hLS1, hbc.keep hA1, hv⟩, rfl⟩,
        ⟨layout, rows, rate, root, z, v⟩, t', ⟨hRun1, hT1⟩, ⟨hbl, hsl.1, hsl.2, hr1, hr4, hzl⟩, hBL1, hD1, h18, hES,
        hv1, hv2⟩

/-- **`S2W` from `I85Ws` to `I129Wa`**: `S2W` with the entry's announced rows six and the exit's `s3 = -1`. -/
def S2Ws (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  PartW env p i need 170 I85Ws [(258, I129Wa), (472, X236W)]

/-- **`S2W` from `I85Ws` to `I129Wa`**: the `Layout` moved, `stack_log`'s check, the root, `read_ood`. -/
theorem s2Ws (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM needN needF needP needR : Nat} (hnM : 1264 + needM ≤ need) (hnN : 1264 + needN ≤ need)
    (hnF : 1264 + needF ≤ need) (hnP : 1264 + needP ≤ need) (hnR : 1264 + needR ≤ need)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsF : Spec.Transcript.NextScalars.spec env p L.nextScalars.idx needN)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hro : Whir.ReadOodT.specT env p L.readOod.idx needR)
    (hroF : Spec.Whir.Transcript.readOodSpec env p L.readOod.idx needR) : S2Ws env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk h16 hW _ hC _ _ houts
  have g258 : Goes env p i Q ret top rest regs m 258 (I129Wa bc pi pf) := houts (258, I129Wa) (by simp)
  have g472 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf) := houts (472, X236W) (by simp)
  exact s2aW p i L hp hL hnM hcp bc pi pf hstk h16 hW hC g472
    (s2bW p i L hp hL hnN hnF hnP hns hnsF hfh hpb bc pi pf hstop hstk h16 hW hC g472
      (s2cW p i L hp hL hnR hro hroF bc pi pf hstop hstk h16 hW hC g472 g258))

/-- `S2Ws` is `S2W`: its joins are `Defs`' own. -/
theorem S2Ws_eq (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : S2Ws env p i need = S2W env p i need := rfl

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s2Ws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s2Ws
