/-
  Rv64mc.Proof.Whir.VerifyWhirB.Entry

  The entry of `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template steps 14 to 50,
  `VerifyWhirT.ent_ok`'s): `derive_config` with no abort and its answer (`DcW`), its `Err` and the missing level to
  the exit, else the level loop's head with `VInvB` at level `0`: the folds `foldsOf log_n` at the pointer
  `derive_config` returned (`cfg_folds`), below the mark `N0` (`NEXT` after it), the budget left `remN` at level `0`
  (`vwN` less `derive_config`'s), no glued claim, both vectors empty.

  ## Main definitions

  * `DcW`, `EntB`

  ## Main results

  * `queries_of_cfg`, `cfg_folds`, `ent_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Inv

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM ERegs VInv base_slot tr_frame base_call hdrs_ok hdrs6_ok buf_of_vecT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `derive_config` with no abort, its answer and its heap use (`BoolB2a.deriveConfigBFW`'s form). -/
def DcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (DeriveConfigB.PreB env)
    (fun regs m r' m' => DeriveConfigW.PostW env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + DeriveConfigB.dcBudget)
    (SretOut Layouts.ResultWhirConfig.byteSize)

/-- `derive_config`'s answer: the queries' counts `qsOf`, the folds `foldsOf`, as many of each. -/
theorem queries_of_cfg {L r : Nat} {c : Model.WhirConfigRust} (h : Model.deriveConfigRust L r = some c) :
    qsOf L r = c.queries ∧ c.folds = foldsOf L ∧ c.queries.length = (foldsOf L).length := by
  cases hq : Model.whirQueriesRust L r with
  | none => simp [Model.deriveConfigRust, hq] at h
  | some qs =>
    obtain ⟨h1, h2, -⟩ := DeriveConfigW.of_queries hq
    rw [h1] at h
    obtain rfl := Option.some.inj h
    exact ⟨by simp [qsOf, hq], rfl, h2⟩

/-- **The folds `derive_config` returned** into the slot `top - 384` on `Ok`: `foldsOf log_n` at its pointer
    (`top - 312`), allocated below `NEXT`; the queries' count (`top - 328`) the folds', as is `qsOf`'s. -/
theorem cfg_folds {env : Env} {M m1 : MachineState} {top : Word} {L r : Nat}
    (hP : DeriveConfig.ConfigResultAt env M m1 (top + 18446744073709551232#64) (Model.deriveConfigRust L r))
    (hok : m1.getMem (top + 18446744073709551232#64) ≠ 18446744073709551615#64) :
    FoldsAt m1 (m1.getMem (top + 18446744073709551264#64)) L ∧
      (m1.getMem (top + 18446744073709551264#64)).toNat + 8 * (foldsOf L).length ≤ (env.next m1).toNat ∧
      (m1.getMem (top + 18446744073709551288#64)).toNat = (foldsOf L).length ∧
      (qsOf L r).length = (foldsOf L).length := by
  rcases hc : Model.deriveConfigRust L r with _ | c
  · rw [hc] at hP
    simp only [DeriveConfig.ConfigResultAt, Layouts.ResultWhirConfig.tagOffset, Layouts.ResultWhirConfig.Err.tag,
      BitVec.add_zero] at hP
    exact absurd hP hok
  rw [hc] at hP
  obtain ⟨hq, hf, hl⟩ := queries_of_cfg hc
  obtain ⟨-, ⟨ptr, cap, hV, hfr⟩, hql, -⟩ := hP
  simp only [Layouts.ResultWhirConfig.Ok.f0, Layouts.WhirConfig.folds, Layouts.WhirConfig.queries,
    Layouts.SliceE.len, BitVec.add_zero, hf] at hV hql
  have e24 : top + 18446744073709551232#64 + BitVec.ofNat 64 24 = top + 18446744073709551256#64 := by
    rw [BitVec.add_assoc]; rfl
  have e56 : top + 18446744073709551232#64 + BitVec.ofNat 64 56 = top + 18446744073709551288#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e24] at hV
  rw [e56] at hql
  have hp : m1.getMem (top + 18446744073709551264#64) = ptr := by
    have := hV.ptr_eq
    rw [vecPtr, Layouts.Vec.ptr, BitVec.add_assoc] at this
    exact this
  have hlen : (foldsOf L).length = ((foldsOf L).map (BitVec.ofNat 64)).length := by simp
  have h2 := DeriveConfigW.length_foldsOf L
  have hle := hV.len_le
  have hW := hV.elems
  rw [← hlen] at hle
  rw [hp]
  refine ⟨fun j hj => ?_, ?_, ?_, by rw [hq, hl]⟩
  · have := hW.2 j (by simpa using hj)
    rw [this]
    simp [FOf, hj]
  · rcases hfr with h0 | ⟨-, h1⟩
    · omega
    · simp only [Layouts.K.byteSize] at h1; omega
  · obtain ⟨-, -, -, -, -, -, h30, -⟩ := DeriveConfigW.shape hc
    rw [hql, ← hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [hl]; omega)]

/-- At the entry part's start (step 28): the registers, `BaseM`, no ground challenge waiting, the heap holding
    `vwBudget`. -/
def EntB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ERegs top regs R ∧ BaseM env ret top regs m M ∧ Ground M (regs .x10) false ∧
    (env.next M).toNat + vwBudget regs m ≤ env.heapEnd.toNat

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The entry with no abort** (step 14): `derive_config` with no abort, its `Err` to the exit, the empty headers,
    no level to the exit, else the level loop's head with `VInvB` at level `0`. -/
theorem ent_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD : Nat} (hnD : 704 + needD ≤ need) (hdc : DcW env p L.deriveConfig.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ fp N0 R M, VInvB env ret top regs m fp N0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EntB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hg, hfit⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro hg hfit))
  clear hB hg hfit
  rv_symT hp stop [1250, 102] with [hL, hlim] using [hdc]
  · have hfit := hX.down.2.2
    unfold vwBudget at hfit
    rw [vwN_eq] at hfit
    omega
  all_goals
    obtain ⟨hB, hg, hfit⟩ := hX.down
    have hlay := env.layout
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have htop := hW.top_le
    obtain ⟨b0, -⟩ := base_slot (a := top + 18446744073709551208#64) (v := regs .x13) hB hO0 hlim hnx (by tn) (by tn)
    have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
    have hT1 := tr_frame b0 hO0 (by tn) (by omega) hret1_14 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultWhirConfig.byteSize] at ha
      rw [e384] at ha; exact ⟨by omega, by omega⟩)
    obtain ⟨b1, -⟩ := base_call b0 hlim htr hro hret1_14 hret1_19 hret1_15 (fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultWhirConfig.byteSize] at ha
      rw [e384] at ha; exact .inl ⟨by omega, by omega⟩) keep1_1 hT1.1 hT1.2
    have hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
    try first
      | exact hexit _ _ ⟨rfl, b1⟩
      | exact hexit _ _ ⟨rfl, hdrs6_ok b1 hO0 hlim hnx⟩
  all_goals
    obtain ⟨b8, e8, vA, lA, pA, gA, cA, cG⟩ := hdrs_ok (v := regs .x10) b1 hO0 hlim hnx htop h16 rfl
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
    have hz : (m1.getMem (top + 18446744073709551288#64)).toNat ≠ 0 := by
      first
        | (rw [← q1]; exact fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
        | (rw [← q2]; exact fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl)))
    have kF := buf_of_vecT vF hnx1 (by rw [lF]; exact hz)
    have kR := buf_of_vecT vR hnx1 (by rw [lR]; exact hz)
    rw [pFe, lF] at kF
    rw [pRe, lR] at kR
    have hcfg := hret1_17
    obtain ⟨fA, fN, fQ, -⟩ := cfg_folds hcfg hc_1
    have hsk : ∀ (X : MachineState) (c v b : Word), 18446744073709550912 ≤ c.toNat →
        b.toNat < env.stackLimit.toNat → (X.setMem (top + c) v).getMem b = X.getMem b := fun X c v b hc hb =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; have := c.isLt; omega))
    refine hlv (m1.getMem (top + 18446744073709551264#64)) (env.next m1).toNat _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, kF.2, ?_, kR.2, qOk, b8, e8, vA, lA, pA, gA, .inl cA, .inl cG,
        .inl cA⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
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

end Rv64mc.Proof.Whir.VerifyWhirB
