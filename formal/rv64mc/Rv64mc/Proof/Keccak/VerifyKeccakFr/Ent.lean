/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.Ent

  `VerifyKeccakW.Ent.entAW` and `VerifyKeccakW.entW2` (labels 14 to 114) where the mirror's run returns openings
  (`RunSome`): the same proofs with every `Err` exit refuted by its failing run instead of handed to the epilogue
  (`entAS`, `entS`).

  ## Main results

  * `entAS`, `entS`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyKeccakW.Ent
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- `grind_check`'s pre with values, the grinding numerator `w` meeting `hw`. -/
local macro "gpreW" f:ident c:ident t:ident k:ident hw:term : tactic => `(tactic| (
  have b0 := bs_slot (c := 18446744073709549144#64) (v := regs .x16) hC.tO hlim (by decide) (by decide) hX.down.1
  obtain ⟨b1, rd1⟩ := base_none b0 hlim $f $c $t $k
  have hK := (keepHA_slot (c := 18446744073709549144#64) (v := regs .x16) hX.down.1 hlim (by decide)).trans
    (keepHA_none ($f).1 rd1)
  unfold GcPreW GcPre
  exact ⟨⟨rfl, rfl, b1⟩, keepHA_tr hX.down.1 hT0 hX.down.2 hK, gc_bits $hw, gb_lt⟩))

set_option hygiene false in
/-- `grind_check` passed: `I81W`, `s0` meeting `hs`. -/
local macro "gokW" f:ident c:ident t:ident k:ident g:ident M:ident hs:term : tactic => `(tactic| (
  have b0 := bs_slot (c := 18446744073709549144#64) (v := regs .x16) hC.tO hlim (by decide) (by decide) hX.down.1
  obtain ⟨b1, -⟩ := base_none b0 hlim $f $c $t $k
  unfold GcPostW TrPost at $g:ident
  obtain ⟨⟨b2, k2⟩, gv⟩ := $g:ident
  obtain ⟨e15, h4⟩ := chk_ok hc_1
  have h48 : ($M).getMem (top + 18446744073709549144#64) = regs .x16 := by
    rw [k2 _ (by rw [slot_eq hlim (by decide)]; omega) (by rw [slot_eq hlim (by decide)]; omega)
      (.inr (Nat.zero_le _)), $k:ident _ (sp_le hlim (by decide))]
    exact MachineState.getMem_setMem_eq
  exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, by rw [e15]; exact h4, h48, b2⟩, $hs,
    gok_vals (req_ok hP hc_1) gv hc⟩, e15⟩))

set_option hygiene false in
/-- `grind_check`'s `Err`: three words into the result, the run fails. -/
local macro "gerrW" g:ident : tactic => `(tactic| (
  unfold GcPostW TrPost at $g:ident
  obtain ⟨⟨b2, -⟩, gv⟩ := $g:ident
  exact absurd (gerr_run (req_ok hP hc_1) gv hc) hsome))

set_option rv_sym.heap true in
/-- **The shape's check and the grind with values** (labels 14 to 81): from `EInv` and the transcript `t`, to
    `I81W` and the entry's `instance.len == log_steps` (`hnext`); every `Err` refuted, the run returning
    openings (`hsome`). -/
theorem entAS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG : Nat} (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hsome : RunSome regs t inst output)
    (hnext : ∀ R M, I81W env ret top regs m t inst output R M ∧ regs .x15 = regs .x12 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h10, h11, h12, h13, h14, h15, h16', hB⟩, hT⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT0 : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hgc' := gcW (ret := ret) hgc hC.tO hlim hT0 t (gbOf regs)
  have hR : R .x2 = top + 18446744073709549584#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 :=
    ⟨h2', h10, h11, h12, h13, h14, h15, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hT)
  have hwS := hC.wS
  have haS := hC.aS
  clear hB h2' h10 h11 h12 h13 h14 h15 h16' hT
  rv_introT hR
  rv_symT hp stop [130, 162] with [hL, hlim] using [hgb, hgc']
  · exact absurd (req_err hP hc) hsome
  · exact absurd hc (d13 hP)
  · exact absurd hc_2 (d13 hP)
  · exact absurd hc_2 (d13 hP)
  · gpreW hret3_14 hret3_17 hret3_15 keep3_1 (by rw [seg2 hP hc]; rfl)
  · gokW hret3_14 hret3_17 hret3_15 keep3_1 hret4_16 m4 (by rw [seg2 hP hc_3]; rfl)
  · gerrW hret4_16
  · gpreW hret5_14 hret5_17 hret5_15 keep5_1 (by rw [seg3 hP hc_3 hc]; rfl)
  · gokW hret5_14 hret5_17 hret5_15 keep5_1 hret6_16 m6 (by rw [seg3 hP hc_3 hc_4]; rfl)
  · gerrW hret6_16
  · gpreW hret7_14 hret7_17 hret7_15 keep7_1 (by rw [seg4 hP hc_4 hc]; rfl)
  · gokW hret7_14 hret7_17 hret7_15 keep7_1 hret8_16 m8 (by rw [seg4 hP hc_4 hc_5]; rfl)
  · gerrW hret8_16
  · gpreW hret9_14 hret9_17 hret9_15 keep9_1 (seg5 hc).2
  · gokW hret9_14 hret9_17 hret9_15 keep9_1 hret10_16 m10 (seg5 hc_5).1
  · gerrW hret10_16

/-- **From the prologue's stores to the lanes' kernel, with values** (labels 14 to 114): from `EInv` and the
    transcript `t` at `a1`, to `I114W` with the entry's check `instance.len == log_steps` (`hk`), every `Err` refuted,
    the run returning openings (`hsome`). -/
theorem entS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needG needS needC needK : Nat} (hnB : 2544 + needB ≤ need)
    (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need) (hnC : 2544 + needC ≤ need)
    (hnK : 2544 + needK ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hsome : RunSome regs t inst output)
    (hk : ∀ R M, I114W env ret top regs m t inst output R M ∧ regs .x15 = regs .x12 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv env ret top regs m R M ∧ TranscriptAt env M (regs .x11) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ :=
  entAS env p i L hp hL hnB hnG hgb hgc hstop hstk hal hW hC hP h2 hsome fun R M ⟨h, he⟩ =>
    Ent.p81W env p i L hp hL hnS hnC hsa hsP hcc hstop hstk hal hW hC hP h2
      (Ent.p103W env p i L hp hL hnS hnK hsa hsP hek hstop hstk hal hW hC hP h2 fun R M h' => hk R M ⟨h', he⟩) R M h

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.entAS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.entAS

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.entS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.entS
