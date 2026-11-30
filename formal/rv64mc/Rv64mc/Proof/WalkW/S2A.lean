/-
  Rv64mc.Proof.WalkW.S2A

  `walk`'s functional part `S2`, its first run (template labels 85 to 97): `WalkT.s2a` re-run with the functional
  facts carried. The `Layout` moved from the slot `sp + 0x2c0` to `sp + 0x200` is the Model's (`builtLayoutAt_agree`);
  its `stack_log` word is the Model's `stack_log`, below `64` (`LayoutOk`, from the six announced rows), so the
  check passes exactly where `kLay`'s `require` does: past it, the rest is `next_scalars(2)` then `cR` (`J1W`); where
  it fails, the whole run fails and the result's tag is `Err` (`X236W`).

  `I85Ws` is `I85W` with the announced rows six: `F85` does not carry it, and `stack_log`'s bound needs it.

  ## Main definitions

  * `F85s`, `I85Ws`, `FJ1`, `J1W`

  ## Main results

  * `s2aW`
-/

import Rv64mc.Proof.WalkW.S2Call
import Rv64mc.Proof.Layout.LayoutOkModel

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

/-- `F85` (the announced rows six). -/
abbrev F85s := F85

/-- `I85` with `F85s`. -/
abbrev I85Ws : InvW := fun bc pi pf env ret top regs m R M => I85 env ret top regs m R M ∧ F85s env bc pi pf top R M

/-- At `J` (pc 194), `stack_log`'s check passed: the rest is `next_scalars(2)` then `cR`; the moved `Layout`. -/
def FJ1 (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ (layout : Model.LayoutRust) (rows : List (BitVec 64)) (rate : BitVec 64) (tk : Model.TState),
    Rest env bc pi pf top M (Model.TM.nextScalars 2 >>= S2P.cR bc pi layout rows rate) tk ∧ R .x18 = rate ∧
      BuiltLayoutAt env M (lay top) layout bc ∧ (∃ lm, Model.buildLayoutRust bc.len lm rows = some layout) ∧
      16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30

/-- `J` with `FJ1`. -/
def J1W : InvW := fun bc pi pf env ret top regs m R M => J env ret top regs m R M ∧ FJ1 env bc pi pf top R M

set_option rv_sym.heap true in
/-- **`S2W` to step 97**: the `Layout` moved, `stack_log`'s check. -/
theorem s2aW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 1264 + needM ≤ need) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g472 : Goes env p i Q ret top rest regs m 472 (X236W bc pi pf))
    (g194 : Goes env p i Q ret top rest regs m 194 (J1W bc pi pf)) :
    Goes env p i Q ret top rest regs m 170 (I85Ws bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hbc, h18a, h18b, h21, h20, h19, -, lm, hLay⟩, layout, rows, rate, tk,
    ⟨hRun, hTA⟩, h18, hBL, ⟨lm0, hbl⟩, hrows⟩ := hI
  have hsl := (Layout.LayoutOkModel.buildLayoutRust_ok hbl hrows).stackLog
  rw [S2P.kLay_eq] at hRun
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
    ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩
  have hcp' := cpSealed hcp (M1 := M) hlim hW.top_le hal hW.nextAddr_ge
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x21 = M.getMem (top + 18446744073709551056#64) ∧ R .x20 = M.getMem (top + 18446744073709551064#64) ∧
      R .x19 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h21, h20, h19⟩
  clear hR2 hR8 h22 h21 h20 h19
  have hX := PLift.up (And.intro hLay (And.intro hbc hpM))
  have hF := PLift.up (And.intro hRun (And.intro hTA (And.intro h18 (And.intro hBL (And.intro hbl hsl)))))
  clear hLay hbc hpM hRun hTA h18 hBL hbl hsl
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
    obtain ⟨hRun, hTA, h18, hBL, hbl, hsl⟩ := hF.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => by
      have := cpOut (by omega) hal rfl rfl ha; omega) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => by have := cpOut (by omega) hal rfl rfl ha; omega)
      hret1_17 hret1_15 hlim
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
    have hmv := moved (by omega) hal hcpw
    have hLay' := LayW.move hLay (.inr ⟨by omega, by omega⟩) (by omega) hmv hA.next (fun x hx => hA.below x hx)
    have ksl : (((m1.setMem (top + 18446744073709550864#64) (M.getMem (top + 18446744073709551056#64))).setMem
        (top + 18446744073709550872#64) (M.getMem (top + 18446744073709551064#64))).setMem
        (top + 18446744073709550880#64) (M.getMem (top + 18446744073709551072#64))).getMem
        (top + 18446744073709551032#64) = m1.getMem (top + 18446744073709551032#64) := by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hBL' := S2P.builtLayoutAt_agree hBL hA (fun c h1 h2 => by
      have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      exact hmv (BitVec.ofNat 64 c) (by rw [ec]; omega) (by rw [ec]; omega)) hLay.2.2.2.2.2.2.1 hbc.2.1 hbc.2.2.1
    have hw : m1.getMem (top + 18446744073709551032#64) = BitVec.ofNat 64 layout.stackLog := by
      rw [← ksl]; exact S2P.stk_word hBL'
    clear hcpw hmv
  · have hn : ¬ (16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30) := by
      rw [hw] at hc
      rintro ⟨h1, h2⟩
      have := hsl.2
      bv_omega
    have hnone := RunEq.bind_none hRun (by simp only [S2P.require_run, hn, ↓reduceIte])
    obtain ⟨l1, n1⟩ := hLay'.set_out (top := top) (r := regs .x10) (v := 18446744073709551615#64) hhS (by omega)
      (by have := b3.1.1.2.1; omega) (by omega)
    obtain ⟨l2, -⟩ := l1.set_out (top := top) (r := regs .x10 + 8#64) (v := 28#64)
      (by rw [toNat_add_ofNat (by omega)]; omega) (by omega) (by rw [n1]; have := b3.1.1.2.1; omega) (by omega)
    exact g472 _ _ ⟨⟨⟨rfl, outs2 b3.1 hC hlim⟩, lm, l2⟩, S2P.retW_err2 hnone⟩
  · have hs := stk_of hc
    rw [← ksl] at hs
    have hy : 16 ≤ layout.stackLog ∧ layout.stackLog ≤ 30 := by
      have := hsl.2
      rw [ksl, hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hs
      exact hs
    have hRun' := RunEq.bind_some hRun (a := ()) (t' := tk) (by simp only [S2P.require_run, hy, and_self, ↓reduceIte])
    have hTA' := S2P.trAt_keep hTA hA (fun b h1 h2 => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact hr1 b (by omega) fun ho => by have := cpOut (by omega) hal rfl rfl ho; omega)
      (by omega) hB.2.2.2 hpO
    exact g194 _ _ ⟨⟨⟨rfl, rfl, b3, OpeningsT.keep hpM hpO hA⟩, rfl, hbc.keep hA, h18a, h18b, ⟨lm, hLay'⟩, hs⟩,
      layout, rows, rate, tk, ⟨hRun', hTA'⟩, h18, hBL', ⟨lm0, hbl⟩, hy⟩

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s2aW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s2aW
