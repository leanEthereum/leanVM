/-
  Rv64mc.Proof.Whir.VerifyWhirW.Entry

  The entry of `verify_whir::<verify_stacked_opening::{closure#1}>` with values (template steps 14 to 50), the twin
  of `VerifyWhirB.ent_okB`: `derive_config` with no abort, its answer and its `Err` payload (`DcF`); its `Err` to the
  exit with `XF` (the run fails there, `derive_config` failing first), the missing level impossible (the folds are
  never empty), else the level loop's head with `VInvF` at level `0` for the configuration `cfg` it returned: the run
  is `whirLevelsRust` from the locals `⟨target, [], [], root⟩` on the entry's transcript, which `derive_config` does
  not touch.

  ## Main definitions

  * `DcF`: `DcW` with the functional post and the `Err` payload not `Ok`'s niche (`Pay.dcF_ofE`)

  ## Main results

  * `cfg_none`, `cfg_rates`, `run_cfg_none`, `run_cfg_some`, `ent_mem`, `ent_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Entry
import Rv64mc.Proof.Whir.VerifyWhirW.Defs
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.TranscriptFrameW
import Rv64mc.Proof.Transcript.SpongeMem

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `derive_config` with no abort, its answer, its heap use and its `Err` payload. -/
def DcF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (DeriveConfigB.PreB env)
    (fun regs m r' m' => DeriveConfigW.PostW env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + DeriveConfigB.dcBudget ∧ ErrPay m' (regs .x10))
    (SretOut Layouts.ResultWhirConfig.byteSize)

/-- An `Ok` configuration's first word is a capacity, never the `Err` niche. -/
theorem cfg_none {env : Env} {M m1 : MachineState} {a : Word} {o : Option Model.WhirConfigRust}
    (hP : DeriveConfig.ConfigResultAt env M m1 a o) (h : m1.getMem a = 18446744073709551615#64) : o = none := by
  rcases o with _ | c
  · rfl
  · obtain ⟨⟨ptr, cap, hV, -⟩, -⟩ := hP
    have hc := hV.cap_eq
    have hl := hV.cap_lt
    simp only [vecCap, Layouts.ResultWhirConfig.Ok.f0, Layouts.WhirConfig.log_inv_rates, Layouts.Vec.cap,
      BitVec.add_zero] at hc
    rw [h] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem run_cfg_none {t : Model.TState} {target : E} {root : List (BitVec 8)}
    {cs : List (Model.StackWeightRust × E)} {scales : List E} {regs : Reg → Word}
    (h : Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat = none) :
    runOf t target root cs scales regs = none := by
  unfold runOf Model.verifyWhirRust; rw [h]; rfl

theorem run_cfg_some {t : Model.TState} {target : E} {root : List (BitVec 8)}
    {cs : List (Model.StackWeightRust × E)} {scales : List E} {regs : Reg → Word} {cfg : Model.WhirConfigRust}
    (h : Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat = some cfg) :
    runOf t target root cs scales regs = (Model.whirLevelsRust (VerifyWhirB.LOf regs) cfg
      (StackedOpening.basisRust cs scales) 0 ((pairsOf cfg).drop 0) ⟨target, [], [], root⟩).run t := by
  unfold runOf Model.verifyWhirRust; rw [h]; rfl

/-- **The transcript and the root across the entry**: a store into the frame (`M` to `M0`), `derive_config`'s
    frame writing below `top` (`M0` to `m1`), stores into the frame (`m1` to `Y`). -/
theorem ent_mem {env : Env} {M M0 m1 Y : MachineState} {top sp a x : Word} {out : Word → Prop}
    {t : Model.TState} {root : List (BitVec 8)}
    (hT : TranscriptAt env M a t) (hD : DigestAt M x root) (hq : ProofSafe env M top a)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hsp : sp.toNat = top.toNat - 704)
    (ha : top.toNat ≤ a.toNat) (ha' : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (hx : top.toNat ≤ x.toNat)
    (hx8 : x.toNat % 8 = 0) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (h0 : ∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat → M0.getMem b = M.getMem b)
    (hf : env.Frame sp out M0 m1) (hout : ∀ b, out b → sp.toNat ≤ b.toNat ∧ b.toNat < top.toNat)
    (h1 : ∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat → Y.getMem b = m1.getMem b) :
    TranscriptAt env Y a t ∧ DigestAt Y x root := by
  have hlay := env.layout
  have hsl : env.stackLimit.toNat ≤ sp.toNat := by omega
  have e328 : (a + BitVec.ofNat 64 Layouts.Transcript.proof).toNat = a.toNat + 328 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.byteSize] at ha'; show a.toNat + 328 < 2 ^ 64; omega)
  have hn0 : env.next M0 = env.next M := h0 _ (.inl (by omega))
  have hp0 : proofAddr M0 a = proofAddr M a := h0 _ (.inr (by rw [e328]; omega))
  have T0 := hT.stack ha' ha hq hnx h0
  have hq0 : ProofSafe env M0 sp a := by
    unfold ProofSafe Env.Live at hq ⊢; rw [hp0, hn0]; omega
  have T1 := T0.frameO hf (by rw [hn0]; exact hnx) hsl ⟨by omega, ha'⟩ hq0 fun b hb => by
    have := hout b hb
    refine ⟨by rw [hn0]; omega, fun h => by unfold InRange at h; omega, fun h => ?_⟩
    have hq' := hq
    unfold ProofSafe Env.Live at hq'
    unfold InRange at h
    rw [hp0] at h
    rcases hq' with h' | h'
    · omega
    · omega
  have hp1 : proofAddr m1 a = proofAddr M0 a := by
    refine hf.getMem_above hsl (by rw [e328]; omega) fun h => ?_
    have := hout _ h
    rw [e328] at this
    omega
  have hq1 : ProofSafe env m1 top a := by
    have := hf.1
    unfold ProofSafe Env.Live at hq ⊢
    rw [hp1, hp0]; rw [hn0] at this; omega
  refine ⟨T1.stack ha' ha hq1 hf.2.1 h1, Rv64mc.Proof.Transcript.digest_keep hD fun y hy1 hy2 => ?_⟩
  rw [toNat_alignToDword] at hy1
  have hy : top.toNat ≤ y.toNat := by omega
  rw [h1 y (.inr hy), hf.getMem_above hsl (by omega) fun h => by have := hout y h; omega, h0 y (.inr hy)]

theorem add_ne_lit {top a b : Word} (h : a ≠ b) : top + a ≠ top + b := fun e => h ((BitVec.add_right_inj top).mp e)

/-- The slot `[top - 384, top - 320)` lies in the frame `[top - 704, top)`. -/
theorem slot_in {T b : Nat} (hT : 704 ≤ T) (h1 : T - 384 ≤ b) (h2 : b < T - 384 + 64) : T - 704 ≤ b ∧ b < T :=
  ⟨(Nat.sub_le_sub_left (by decide) _).trans h1, Nat.lt_of_lt_of_le h2 (by omega)⟩

/-- **`derive_config`'s rates in its result's slot** `sp + 0x140`: their words at the pointer `sp + 0x148`, below
    `NEXT`. -/
theorem cfg_rates {env : Env} {M m1 : MachineState} {top : Word} {L r : Nat} {cfg : Model.WhirConfigRust}
    (hP : DeriveConfig.ConfigResultAt env M m1 (top + 18446744073709551232#64) (Model.deriveConfigRust L r))
    (hc : Model.deriveConfigRust L r = some cfg) :
    (∀ j (hj : j < cfg.logInvRates.length), m1.getMem (m1.getMem (top + 18446744073709551240#64) +
      BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 cfg.logInvRates[j]) ∧
      (m1.getMem (top + 18446744073709551240#64)).toNat + 8 * cfg.logInvRates.length ≤ (env.next m1).toNat := by
  rw [hc] at hP
  obtain ⟨⟨ptr, cap, hV, hfr⟩, -⟩ := hP
  simp only [Layouts.ResultWhirConfig.Ok.f0, Layouts.WhirConfig.log_inv_rates, BitVec.add_zero] at hV
  have hp : m1.getMem (top + 18446744073709551240#64) = ptr := by
    have := hV.ptr_eq
    rw [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc] at this
    exact this
  have h2 := DeriveConfigW.length_ratesOf L r
  have hr := (DeriveConfigW.shape hc).2.1
  have hle := hV.len_le
  have hW := hV.elems
  rw [hp]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [hW.2 j (by simpa using hj)]
    simp
  · simp only [List.length_map] at hle
    rcases hfr with h0 | ⟨-, h1⟩
    · rw [hr, h2] at hle; omega
    · simp only [Layouts.K.byteSize] at h1; omega

section Ent

open Rv64mc.Proof.Whir.VerifyWhirB
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM ERegs base_slot tr_frame base_call hdrs_ok hdrs6_ok buf_of_vecT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The entry with values** (step 14): `derive_config` with no abort, its `Err` to the exit with `XF` (the run
    fails), the missing level impossible, else the level loop's head with `VInvF` at level `0` for the configuration
    `derive_config` returned. -/
theorem ent_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD : Nat} (hnD : 704 + needD ≤ need) (hdcF : DcF env p L.deriveConfig.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {target : E} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {scales : List E} {G : Option (Unit × Model.TState)} {basis : List E → Option E}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m)
    (hGr : G = runOf t target root cs scales regs) (hbas : basis = StackedOpening.basisRust cs scales)
    (h13 : regs .x13 = (Model.limbs target).1) (h14 : regs .x14 = (Model.limbs target).2)
    (hps : ProofSafe env m top (regs .x10))
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ cfg, Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg → ∀ fp N0 R M,
      VInvF env ret top regs m fp N0 0 G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EntB env ret top regs m R M → TranscriptAt env M (regs .x10) t → DigestAt M (regs .x15) root →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hfit⟩ hT hD
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hpsM : ProofSafe env M top (regs .x10) := by
    have hP := hB.2.2.2
    unfold ProofSafe Env.Live proofAddr at hps ⊢
    rw [show BitVec.ofNat 64 Layouts.Transcript.proof = 328#64 from rfl] at hps ⊢
    rw [hP]; omega
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hg hfit))
  have hY := PLift.up (And.intro hT (And.intro hD hpsM))
  clear hB hg hfit hT hD hpsM
  rv_symT hp stop [1250, 102] with [hL, hlim] using [hdcF]
  · have hfit := hX.down.2.2
    unfold vwBudget at hfit
    rw [vwN_eq] at hfit
    omega
  all_goals
    obtain ⟨hB, hg, hfit⟩ := hX.down
    obtain ⟨hT, hD, hpsM⟩ := hY.down
    have hlay := env.layout
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have htop := hW.top_le
    obtain ⟨b0, -⟩ :=
      base_slot (a := top + 18446744073709551208#64) (v := regs .x13) hB hO0 hlim hnx (by tn) (by tn)
    have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
    have hT1 := tr_frame b0 hO0 (by tn) (by omega) hret1_14 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultWhirConfig.byteSize] at ha
      rw [e384] at ha; exact ⟨by omega, by omega⟩)
    obtain ⟨b1, -⟩ := base_call b0 hlim htr hro hret1_14 hret1_20 hret1_15 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultWhirConfig.byteSize] at ha
      rw [e384] at ha; exact .inl ⟨by omega, by omega⟩) keep1_1 hT1.1 hT1.2
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
    have e240 : top + 18446744073709551232#64 + 8#64 = top + 18446744073709551240#64 := by
      rw [BitVec.add_assoc]; rfl
    try exact hexit _ _ ⟨rfl, b1, by
      rw [hGr, run_cfg_none (cfg_none hret1_17 hc)]
      have hpy := hret1_19 hc
      rw [e240] at hpy
      exact hpy⟩
  all_goals
    have okc := hret1_16 hc_1
    simp only [DeriveConfigT.OkCfg, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc,
      BitVec.reduceAdd] at okc
    obtain ⟨vR, vF, -, -, lR, lF, qOk⟩ := okc
    obtain ⟨-, -, -, pRe, lRe⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m1
    obtain ⟨-, -, -, pFe, lFe⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m1
    simp only [BitVec.reduceAdd] at pRe lRe pFe lFe
    have q1 : m1.getMem (top + 18446744073709551248#64) = m1.getMem (top + 18446744073709551288#64) :=
      lRe.symm.trans lR
    have q2 : m1.getMem (top + 18446744073709551272#64) = m1.getMem (top + 18446744073709551288#64) :=
      lFe.symm.trans lF
    have hcfg := hret1_17
    obtain ⟨fA, fN, fQ, -⟩ := cfg_folds hcfg hc_1
    have hq0 : (m1.getMem (top + 18446744073709551288#64)).toNat ≠ 0 := by
      rw [fQ, DeriveConfigW.length_foldsOf]; omega
    try (exfalso; apply hq0; first | (rw [← q1, hc]; rfl) | (rw [← q2, hc]; rfl))
  all_goals
    obtain ⟨b8, e8, vA, lA, pA, gA, cA, cG⟩ := hdrs_ok (v := regs .x10) b1 hO0 hlim hnx htop h16 rfl
    have hz : (m1.getMem (top + 18446744073709551288#64)).toNat ≠ 0 := hq0
    have kF := buf_of_vecT vF hnx1 (by rw [lF]; exact hz)
    have kR := buf_of_vecT vR hnx1 (by rw [lR]; exact hz)
    rw [pFe, lF] at kF
    rw [pRe, lR] at kR
    obtain ⟨cfg, hcf⟩ : ∃ cfg, Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat = some cfg := by
      rcases h : Model.deriveConfigRust (regs .x11).toNat (regs .x12).toNat with _ | c
      · rw [h] at hcfg
        simp only [Layouts.ResultWhirConfig.tagOffset, Layouts.ResultWhirConfig.Err.tag, BitVec.add_zero] at hcfg
        exact absurd hcfg hc_1
      · exact ⟨c, rfl⟩
    have hsk : ∀ (X : MachineState) (c v b : Word), 18446744073709550912 ≤ c.toNat →
        b.toNat < env.stackLimit.toNat → (X.setMem (top + c) v).getMem b = X.getMem b := fun X c v b hc hb =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; have := c.isLt; omega))
    have hx8 : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
    have ha' : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hpre.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt; omega
    have esp : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    refine hok cfg hcf (m1.getMem (top + 18446744073709551264#64)) (env.next m1).toNat _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, kF.2, ?_, kR.2, qOk, b8, e8, vA, lA, pA, gA, .inl cA, .inl cG,
        .inl cA⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals (try simp only [Tactic.rf, q1, q2])
    · omega
    · exact kF.1
    · exact kR.1
    · exact fQ
    · have htr' : (regs .x10).toNat < 2 ^ 64 := (regs .x10).isLt
      unfold Ground
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
      rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) (fun h => by
        simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.ResultWhirConfig.byteSize] at h
        rw [e384] at h; omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
      exact hg
    · simp [aOf]
    · rw [show (0#64 : Word).toNat = 0 from rfl]
      have hnX : ∀ v : Word, env.next ((((((((m1.setMem (top + 18446744073709551296#64) 0#64).setMem
          (top + 18446744073709551304#64) 8#64).setMem (top + 18446744073709551312#64) 0#64).setMem
          (top + 18446744073709551320#64) 0#64).setMem (top + 18446744073709551328#64) 8#64).setMem
          (top + 18446744073709551336#64) 0#64).setMem (top + 18446744073709551168#64) 8#64).setMem
          (top + 18446744073709551160#64) v) = env.next m1 := fun v => by
        repeat rw [Env.next_setMem_stack (by tn)]
      have hl0 := gA.1.2.2
      rw [cG] at hl0
      unfold vwBudget at hfit
      rw [vwN_eq] at hfit
      refine xb_of (by
          rw [show (vecLen _ (top + 18446744073709551320#64)).toNat = 0 by simp at hl0; omega, hnX]
          simp only [gSum, Nat.add_zero]; have := hret1_18; omega)
        (fun j hj => absurd hl0 (by simp; omega))
        (fun j hj => ?_) fN (by rw [hnX]) (.inl cA) (.inl cG)
      change j < (foldsOf (regs .x11).toNat).length at hj
      have e : (m1.getMem (top + 18446744073709551264#64) + BitVec.ofNat 64 (8 * j)).toNat =
          (m1.getMem (top + 18446744073709551264#64)).toNat + 8 * j := toNat_add_ofNat (by omega)
      have hb : (m1.getMem (top + 18446744073709551264#64) + BitVec.ofNat 64 (8 * j)).toNat <
          env.stackLimit.toNat := by rw [e]; omega
      simp (disch := first | decide | assumption) only [hsk]
      exact fA j hj
    · refine ⟨?_, ?_⟩
      · change _ = BitVec.ofNat 64 ((foldsOf (regs .x11).toNat).length - 1)
        have h2 := DeriveConfigW.length_foldsOf (regs .x11).toNat
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, fQ, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · have hl0 := gA.1.2.2
        rw [cG] at hl0
        unfold GLen
        simp at hl0 ⊢
        omega
    · have hE : ∀ Y : MachineState, (∀ b : Word, b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat →
          Y.getMem b = m1.getMem b) → TranscriptAt env Y (regs .x10) t ∧ DigestAt Y (regs .x15) root :=
        fun Y h1 => ent_mem hT hD hpsM hlim esp htr ha' hro hx8 hnM (fun b hb => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]) hret1_14 (fun b hb => by
          simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.ResultWhirConfig.byteSize] at hb
          rw [e384] at hb; rw [esp]; exact slot_in (le_trans (Nat.le_add_left _ _) hlim) hb.1 hb.2) h1
      have hl0 := gA.1.2.2
      rw [cG] at hl0
      subst hbas
      refine ⟨⟨target, [], [], root⟩, ⟨t, by rw [hGr]; exact run_cfg_some hcf, (hE _ fun b hb => by
        repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]).1⟩, ?_, h14, ?_, ?_, ?_⟩
      · have e1208 : (top + 18446744073709551208#64).toNat = top.toNat - 408 := by tn
        repeat rw [MachineState.getMem_setMem_ne (add_ne_lit (by decide))]
        rw [keep1_1 _ (Tactic.le_of_toNat (by rw [esp, e1208]; exact Nat.sub_le_sub_left (by decide) _)) (fun h => by
          simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.ResultWhirConfig.byteSize] at h
          rw [e384, e1208] at h
          exact absurd h.1 (Nat.not_le.mpr (Nat.sub_lt_sub_left (by omega) (by decide)))),
          MachineState.getMem_setMem_eq]
        exact h13
      · exact ⟨by rw [lA]; rfl,
          by rw [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _,
          fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      · refine wg_of ⟨Nat.le_zero.mp hl0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
          (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j hj => absurd hj (Nat.not_lt_zero _))
          (hE _ fun b hb => by repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]).2
          (fun j hj => absurd hj (Nat.not_lt_zero _)) fun g hg => absurd hg (List.not_mem_nil)
      · obtain ⟨hw, hl⟩ := cfg_rates hret1_17 hcf
        have hnS : (env.next m1).toNat + 8 ≤ env.stackLimit.toNat := by
          have := hlay.2.2.2; have := hlay.2.2.1; have := hlay.2.1; have := hlay.1; omega
        unfold RtAt
        refine ⟨(env.next m1).toNat, fun j hj => ?_, hl, ?_, .inl cA, .inl cG, fun h => absurd h Bool.false_ne_true⟩
        · have e : (m1.getMem (top + 18446744073709551240#64) + BitVec.ofNat 64 (8 * j)).toNat =
              (m1.getMem (top + 18446744073709551240#64)).toNat + 8 * j :=
            toNat_add_ofNat (by have := env.heapEnd.isLt; omega)
          have hb : (m1.getMem (top + 18446744073709551240#64) + BitVec.ofNat 64 (8 * j)).toNat <
              env.stackLimit.toNat := by rw [e]; omega
          simp (disch := first | decide | assumption) only [hsk]
          exact hw j hj
        · repeat rw [Env.next_setMem_stack (by tn)]

end Ent

end Rv64mc.Proof.Whir.VerifyWhirW
