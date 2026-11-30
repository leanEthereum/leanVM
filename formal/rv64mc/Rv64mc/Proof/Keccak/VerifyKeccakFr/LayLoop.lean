/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.LayLoop

  `VerifyKeccakW.p264W` and `VerifyKeccakW.ly_loopW` (labels 264 to 326) where the mirror's run returns openings
  (`RunSome`): each `verify_layer`'s `Err` refuted by its failing run instead of handed to the epilogue (`p264S`,
  `ly_loopS`).

  ## Main results

  * `p264S`, `ly_loopS`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakW.LayLoop

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- A register of the executor's register file read. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option hygiene false in
/-- `BaseM` across a chain of stores into the frame below the slots. -/
local macro "bmf" : tactic => `(tactic| repeat (refine bs_slot hC.tO hlim (by decide) (by decide) ?_))

set_option hygiene false in
/-- `FO` across a chain of stores into the frame. -/
local macro "foK" : tactic => `(tactic| ((repeat (refine fo_set ?_ hlim (by decide))); exact fo_refl))

set_option hygiene false in
/-- The claim copied from `sp + 0x560` to `sp + 0xf0` `ClaimT` (`hc1`: the source's at the copy's memory). -/
local macro "claimC" : tactic => `(tactic| (
  have hA := vecOk_of hc1.2.2.1
  have hB' := vecOk_of hc1.2.2.2.1
  have hC' := vecOk_of hc1.2.2.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hA hB' hC'
  simp only [VerifyLayerT.ClaimT, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨(ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).1,
    (ly_win (n := 88) hlim htop h16 (by decide) (by decide) (by decide)).2,
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hA.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hB'.mono (by nxf; exact le_refl _)),
    vecT_of (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).1
      (ly_win (n := 24) hlim htop h16 (by decide) (by decide) (by decide)).2 (by rdf) (by rdf) (by rdf)
      (hC'.mono (by nxf; exact le_refl _))⟩))

set_option hygiene false in
/-- The first claim kept through the eleven stores of a claim's copy into `sp + 0xf0`. -/
local macro "claimK" : tactic => `(tactic| (
  iterate 11 (refine ly_claim_slot ?_ hlim (by decide) (by decide) (by decide) (by decide))))

set_option hygiene false in
/-- A claim with values kept through the eleven stores of a claim's copy into `sp + 0xf0`. -/
local macro "claimKW" : tactic => `(tactic| (
  iterate 11 (refine claimAt_slot ?_ (by (try nxf); exact hnx1) hlim (by decide) (by decide) (by decide) (by decide))))

set_option hygiene false in
/-- The claim with values at `sp + 0x560` (`hm1`) copied to `sp + 0xf0`. -/
local macro "claimCW" : tactic => `(tactic| (
  refine claimAt_copy (a := top + 18446744073709550448#64) (by claimKW; exact hm1) (by rdf) (by rdf) (by rdf)
    (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf) (by rdf)))

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on. -/
local macro "f2K" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; exact g1, by rdf; exact g2, by rdf; exact g3, by rdf; exact g4⟩))

set_option hygiene false in
/-- `F2` read through stores into the frame from `sp + 0xf0` on and through a call's `FK` (`f1`) at `sp + 0x560`. -/
local macro "f2KF" : tactic => `(tactic| (
  obtain ⟨g1, g2, g3, g4⟩ := hF
  exact ⟨by rdf; rw [fk_rd (c := 18446744073709549136#64) f1 hlim (by decide) (by decide) (by decide)]; exact g1,
    by rdf; rw [fk_rd (c := 18446744073709549128#64) f1 hlim (by decide) (by decide) (by decide)]; exact g2,
    by rdf; rw [fk_rd (c := 18446744073709549104#64) f1 hlim (by decide) (by decide) (by decide)]; exact g3,
    by rdf; rw [fk_rd (c := 18446744073709549088#64) f1 hlim (by decide) (by decide) (by decide)]; exact g4⟩))

set_option rv_sym.heap true in
/-- **The first layer's result with values** (label 264): its `Err` refuted (`hsome`), else its
    claim copied into `sp + 0xf0`, then the layers' loop head with step `1`, or at depth at most `1` label 370 with
    the rest `afterLayers`. -/
theorem p264S (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstk : env.stackLimit.toNat + 2544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hsome : RunSome regs t inst output)
    (hloop : ∀ R M, L293W env ret top regs m t inst output 1#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩)
    (hone : ∀ R M, I326W env ret top regs m t inst output R M ∧ (regs .x13).toNat ≤ 1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 740, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hc0, hcl, hB⟩, first, committed, tk, hrun, h25, h24, hfa, hsz, hmt⟩
  have hlim := hstk
  have htop := hW.top_le
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x25 = (Model.limbs committed).1 ∧ R .x24 = (Model.limbs committed).2 :=
    ⟨h2, h19, h20, h27, h25, h24⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 hcl)))
  have hV := fun (_ : True) => And.intro hrun (And.intro hfa (And.intro hsz hmt))
  clear hB hF hc0 hcl h2 h19 h20 h27 h25 h24 hrun hfa hsz hmt
  rv_introT hR
  rv_symT hp stop [676, 586, 740] with [hlim]
  · obtain ⟨hrun, -, -, hmt⟩ := hV trivial
    refine absurd ?_ hsome
    rcases hr : (Model.verifyLayerRust (shOf regs) 0 first).run tk with _ | ⟨c', t'⟩
    · rw [hrun, afterFirst_eq]; exact run_bind_none hr
    · rw [hr] at hmt; exact absurd hc (claimAt_tag hmt.1)
  all_goals
    obtain ⟨hB, hF, hc0, hcl⟩ := hX.down
    obtain ⟨hrun, hfa, hsz, hmt⟩ := hV trivial
    have hc1 := hcl hc_1
    have hnx1 := hnM
    rcases hr : (Model.verifyLayerRust (shOf regs) 0 first).run tk with _ | ⟨c', t'⟩ <;> rw [hr] at hmt
    on_goal 1 => exact absurd hmt hc_1
    obtain ⟨hm1, hT1⟩ := hmt
    have hrun' := hrun.trans ((congrArg (fun x => StateT.run x tk) (afterFirst_eq _ _ _ _)).trans
      (run_bind_some hr))
    have hsz' := sized_vl (shOf regs) 0 first hsz tk c' t' hr
  · have hd1 : (regs .x13).toNat ≤ 1 := by
      have := BitVec.le_def.1 hc
      simp only [BitVec.toNat_ofNat] at this
      exact this
    refine hone _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, h4, by f2K, by claimK; exact hc0, by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact hB⟩, first, committed, c', t', ?_, tr_fo hT1 hB hlim hT (by foK), rfl, rfl,
      by claimKW; exact hfa, by claimCW⟩, hd1⟩
    rw [hrun', layersFrom_end]
    exact hd1
  · refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, BitVec.lt_def.mp hc, h4, by f2K,
      by claimK; exact hc0, by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact hB⟩,
      first, committed, c', t', hrun', tr_fo hT1 hB hlim hT (by foK), rfl, rfl, by claimKW; exact hfa, by claimCW,
      hsz'⟩

set_option rv_sym.heap true in
/-- **The layers' loop with values** (label 293), measure `depth - k`: `verify_layer(step k)` through
    `VerifyLayerW.FnTP` on the claim at `sp + 0xf0` into `sp + 0x560`, its `Err` refuted (`hsome`),
    else its claim copied into `sp + 0xf0`, then the head with `k + 1` or, at `depth`, label 326 with the rest
    `afterLayers`. -/
theorem ly_loopS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 2544 + needV ≤ need)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) (hls : regs .x15 = regs .x12)
    (hd : (regs .x13).toNat ≤ 12)
    (hsome : RunSome regs t inst output)
    (hout : ∀ R M, I326W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 652, ret, top⟩ :: rest, R, M⟩) :
    ∀ n R M, (∃ k, (regs .x13).toNat - k.toNat = n ∧ L293W env ret top regs m t inst output k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 586, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  refine Total.loop (I := rvIsa) _ fun n R M ⟨k, hkn, hI, first, committed, c, tk, hrun, hTt, h25, h24, hfa, hca,
    hsz⟩ ih => ?_
  obtain ⟨h2, h19, h20, h27, h8, h18, h21, h26, hk, h4, hF, hc0, hcf, h23, h22, hB⟩ := hI
  have hvl' := vlW_sealed (ret := ret) (s := 18446744073709550448#64) (c := 18446744073709549312#64) hvl hC.tO
    hlim htop h16 hT (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (shOf regs) k.toNat c
    tk
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x8 = top + 18446744073709549336#64 ∧ R .x18 = top + 18446744073709550472#64 ∧
    R .x21 = 18446744073709551615#64 ∧ R .x26 = k ∧ R .x25 = (Model.limbs committed).1 ∧
    R .x24 = (Model.limbs committed).2 := ⟨h2, h19, h20, h27, h8, h18, h21, h26, h25, h24⟩
  have hc00 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hrun' : (Model.verifyKeccakRust (shOf regs) inst output).run t =
      (Model.verifyLayerRust (shOf regs) k.toNat c >>= layersFrom (shOf regs) inst first committed
        (k.toNat + 1)).run tk := hrun.trans (by rw [layersFrom_step c hk])
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hc0 hcf)))
  have hV := fun (_ : True) => And.intro hrun' (And.intro hTt (And.intro hfa (And.intro hca hsz)))
  clear hB hF hc0 hcf h2 h19 h20 h27 h8 h18 h21 h26 h23 h22 h25 h24 hrun hrun' hTt hfa hca hsz
  rv_introT hR
  rv_symT hp stop [692, 652] with [hL, hlim] using [hvl']
  · obtain ⟨hB, -, -, hcf⟩ := hX.down
    obtain ⟨-, hTt, -, hca, hsz⟩ := hV trivial
    unfold VlPreW
    refine ⟨by unfold VlPre; exact ⟨rfl, rfl, rfl, rfl, hcf, hB⟩, by rg; rw [hls], by rg, by omega, hTt, hca,
      hsz⟩
  all_goals
    unfold VlQW at hret1_16
    obtain ⟨hvp, hh1, hm⟩ := hret1_16
    unfold VlPost at hvp
    obtain ⟨b1, f1, hcl⟩ := hvp
    obtain ⟨-, hF, hc0, -⟩ := hX.down
    obtain ⟨hrun, -, hfa, -, hsz⟩ := hV trivial
    have hn1 := hret1_14.1
    have hfa1 := claim_fkW hfa f1 hh1 hlim (by decide) (by decide) (by decide) (by decide)
    have hnx1 := b1.1.1.2.1
  · refine absurd ?_ hsome
    rcases hr : (Model.verifyLayerRust (shOf regs) k.toNat c).run tk with _ | ⟨c', t'⟩
    · exact hrun.trans (run_bind_none hr)
    · rw [hr] at hm; exact absurd hc (claimAt_tag hm.1)
  all_goals
    have hc1 := hcl hc_1
    have hc0' := ly_claim_fk hc0 f1 hn1 hlim (by decide) (by decide) (by decide) (by decide)
    clear hc0
    rcases hr : (Model.verifyLayerRust (shOf regs) k.toNat c).run tk with _ | ⟨c', t'⟩ <;> rw [hr] at hm
    on_goal 1 => exact absurd hm hc_1
    obtain ⟨hm1, hT1⟩ := hm
    have hrun1 := hrun.trans (run_bind_some hr)
    have hsz' := sized_vl (shOf regs) k.toNat c hsz tk c' t' hr
  · obtain ⟨e1, e2⟩ := ly_step hk hc
    refine ih _ _ _ (by rw [e1]; omega) ⟨k + 1#64, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, e2, h4, by f2KF,
      by claimK; exact hc0', by claimC, by rdf; exact rfl, by rdf; exact rfl, by bmf; exact b1⟩,
      first, committed, c', t', by rw [e1]; exact hrun1, tr_fo hT1 b1 hlim hT (by foK), rfl, rfl,
      by claimKW; exact hfa1, by claimCW, hsz'⟩
  · have e1 : (k + 1#64).toNat = k.toNat + 1 := toNat_add_ofNat (by have := (regs .x13).isLt; omega)
    refine hout _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, by f2KF, by claimK; exact hc0', by claimC, by rdf; exact rfl,
      by rdf; exact rfl, by bmf; exact b1⟩, first, committed, c', t', ?_, tr_fo hT1 b1 hlim hT (by foK), rfl, rfl,
      by claimKW; exact hfa1, by claimCW⟩
    rw [hrun1, layersFrom_end]
    show (regs .x13).toNat ≤ k.toNat + 1
    rw [hc, e1]

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.p264S' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.p264S

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.ly_loopS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.ly_loopS
