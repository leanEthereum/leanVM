/-
  Rv64mc.Proof.Whir.RingSwitchW.Parts

  `ring_switch`'s functional parts up to `ring_coefficients`: `RingSwitchT`'s `mid_ok`, `err_ok`, `sam_ok` and
  `len_ok` re-run with values. `grind_check(13)` at the entry's transcript state passes (to `samples`, the
  transcript at its next state) or fails (the run fails, the slot gets `Err`, `err_okW`); `samples(16)` gives the
  sixteen challenges and the transcript's next state, the run reduced to `Run2` (`sam_okW`); the length check
  (`len_okW`).

  ## Main results

  * `mid_okW`, `err_post`, `err_okW`, `ss_pre`, `sam_okW`, `len_okW`
-/

import Rv64mc.Proof.Whir.RingSwitchW.Inv

namespace Rv64mc.Proof.Whir.RingSwitchW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyW (GcF gcW gcQ)
open Rv64mc.Spec.Whir.RingSwitch (SwitchPreR SwitchPost ResultAt)
open Rv64mc.Proof.Whir.RingSwitchT (Out Ctx BaseM ARegs BRegs CRegs SBlk base_call)
open Rv64mc.Gen.Verifier.RingSwitch.RingSwitch (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rf_simp" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

set_option rv_sym.heap true in
/-- `grind_check(13)` (instruction 32) at the entry's transcript state, then the branch on its result: the error
    (40) where the run fails, `samples`' call (48) with the transcript at `grind_check`'s next state. -/
theorem mid_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 144 + needG ≤ need) (hgc : GcF env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {point s : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (herr : ∀ R M, (BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M) ∧
      (Model.ringSwitchRust point s).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M) ∧ (∃ t1, (Model.TM.grindCheck 13).run t =
      some ((), t1) ∧ TranscriptAt env M (regs .x14) t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (ARegs top regs R ∧ BaseM env ret top regs m M) ∧ TranscriptAt env M (regs .x14) t →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hinv, hBM⟩, hT⟩
  have hc0 := hBM.1.2.1
  have hn0 := hBM.1.1.1
  have hs0 := hBM.1.2.2.1
  have hgcW := gcW hgc t
  have hY : True → _ := fun _ => gc_pre hS h2 hBM hT
  clear hT
  rv_introT hinv
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [36] with [hL, hlim] using [hgcW]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hBM; assumption)
  · exact hY trivial _ (by rf_simp) (by rf_simp) (by rf_simp) (by omega)
  have hT1 : TranscriptAtT env m1 (regs .x14) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have hcode : m1.code = M.code := by assumption
  obtain ⟨hB1, rd1⟩ := base_call hBM hlim hret1_14 hcode hret1_15 (fun a ha => by
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
    exact Or.inr ha) keep1_1 hT1.1
  have hq := hret1_30
  rw [gcQ] at hq
  simp only [GrindCheck.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    Layouts.ResultUnit.Ok.tag] at hq
  have hc1 := hcode.trans hc0
  have hn1 := hret1_14.1
  have hs1 := hret1_15
  clear hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24 hret1_25 hret1_26
    hret1_27 hret1_28 hret1_29 keep1_1 keep1_2 hT1 hBM hcode
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  rv_symT hp stop [40, 48] with [hL, hlim]
  · cases hr : (Model.TM.grindCheck 13).run t with
    | none => rw [show (13#64 : Word).toNat = 13 from rfl, hr] at hq; exact absurd hc hq
    | some r =>
      rw [show (13#64 : Word).toNat = 13 from rfl, hr] at hq
      exact hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1⟩, r.2, by rw [hr], hq.2⟩
  · cases hr : (Model.TM.grindCheck 13).run t with
    | none => exact herr _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hB1⟩, rs_err hr⟩
    | some r =>
      rw [show (13#64 : Word).toNat = 13 from rfl, hr] at hq
      exact absurd hq.1 hc

/-- The slot's word at `16` the niche `-1` after the three stores of an `Err` return: `SwitchPost`'s `none`
    branch. -/
theorem err_post {env : Env} {t : Model.TState} {point s : List E} {regs r' : Reg → Word} {m M : MachineState}
    {v0 v1 v2 : Word} (hrun : (Model.ringSwitchRust point s).run t = none) (h2 : v2 = 18446744073709551615#64) :
    PostS env t point s regs m r' (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem
      (regs .x10 + 16#64) v2) := by
  rw [postS, SwitchPost, hrun]
  simp only [ResultAt, Layouts.ResultERingWeight.tagOffset, Layouts.ResultERingWeight.Err.tag]
  rw [show regs .x10 + BitVec.ofNat 64 16 = regs .x10 + 16#64 from rfl, MachineState.getMem_setMem_eq, h2]

set_option rv_sym.heap true in
/-- On `grind_check`'s error (instruction 20): the error into the slot, `-1` at its offset `16`, the return, where
    the run fails. -/
theorem err_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {point s : List E}
    (hk : ∀ r' m', HoldsT.post env (PostKW env t point s) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 144 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) :
    ∀ R M, (BRegs top regs R ∧ R .x12 = 18446744073709551615#64 ∧ BaseM env ret top regs m M) ∧
      (Model.ringSwitchRust point s).run t = none →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 40, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h12, hB⟩, hrun⟩
  have hX : True → ∀ r' v0 v1 v2, v2 = 18446744073709551615#64 → PostS env t point s regs m r'
      (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) :=
    fun _ _ _ _ _ h => err_post hrun h
  clear hrun
  have hM := hB.1
  have hsT := hB.2.1.1
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hwS := hC.wS
  have haS := hC.aS
  have hoS := hC.oS
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    have hlS := hwS.lt
    have hlT := hC.tT.2.1.lt
    have hw24 : InWin env (regs .x10) 24 := hwS.sub (Nat.le_refl _) (by omega)
    have hap24 : Apart (regs .x10) 24 (regs .x14) Layouts.Transcript.byteSize := by
      have := hC.apST; unfold Apart at this ⊢; omega
    have o : ∀ k : Nat, k < 64 → Out regs m (regs .x10 + BitVec.ofNat 64 k) := fun k hk =>
      Or.inl ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
    have n : ∀ k : Nat, k < 64 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk => hwS.ne_next_add hk
    have o0 : Out regs m (regs .x10) := Or.inl ⟨Nat.le_refl _, by omega⟩
    have n0 : regs .x10 ≠ env.nextAddr := hwS.ne_next (Nat.le_refl _) (by omega)
  · exact Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hM_1 o0 n0) (o 8 (by omega)) (n 8 (by omega)))
      (o 16 (by omega)) (n 16 (by omega))
  · exact (Transcript.NextScalarsT.sret_spongeT hw24 hsT hap24 hlT).2.2.1
  · exact (Transcript.NextScalarsT.sret_spongeT hw24 hsT hap24 hlT).2.2.2
  · exact fun h => absurd h12 h
  · exact hX trivial _ _ _ _ h12

/-- `samples(16)`'s functional precondition at `grind_check`'s next state, the slot at `sp + 8`. -/
theorem ss_pre {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {t t1 : Model.TState}
    {point s : List E} (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hB : BaseM env ret top regs m M) (hT : TranscriptAt env M (regs .x14) t1) (hlim : env.stackLimit.toNat + 144 ≤
      top.toNat) (r : Reg → Word) (r2 : r .x2 = top + 18446744073709551472#64)
    (r10 : r .x10 = top + 18446744073709551480#64) (r11 : r .x11 = regs .x14) : SsS env t1 r M := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
  have hs : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
  obtain ⟨⟨-, ⟨hT1, hT2⟩, -⟩, hq, -⟩ := hS
  rw [h2] at hT1 hq
  have hpa : proofAddr M (regs .x14) = proofAddr m (regs .x14) := hB.2.2.2
  rw [ssS]
  unfold Samples.Pre NextScalar.SlotArgs InFrame ProofSafe Apart
  rw [r2, r10, r11, hpa]
  simp only [Layouts.Vec.byteSize, Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hT2 ⊢
  unfold ProofSafe at hq
  simp only [Layouts.Proof.byteSize] at hq
  have hf := hB.1.1
  have := top.isLt
  refine ⟨hT, ⟨by omega, hT2⟩, ⟨by omega, by omega⟩, ?_, .inl (by omega), ?_⟩
  · rcases hq with hq | hq
    · exact .inl (by unfold Env.Live at hq ⊢; have := hf.1; omega)
    · exact .inr (by omega)
  · rcases hq with hq | hq
    · unfold Env.Live at hq; have := hf.1; have := hf.2.1; exact .inr (by omega)
    · exact .inl (by omega)

set_option rv_sym.heap true in
/-- `samples(16)` into the frame (instruction 48) at `grind_check`'s next state: the challenges `xs` and the
    transcript's next state, the run reduced to `Run2`. -/
theorem sam_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 144 + needS ≤ need) (hsa : SsF env p L.samples.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {point s : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hS : SwitchPreR env t point s regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
        M.getMem (top + 18446744073709551496#64) = 16#64 ∧ SBlk env (M.getMem (top + 18446744073709551488#64)) M) ∧
      (∃ xs t2, (Model.ringSwitchRust point s).run t = Run2 point s xs t2 ∧ TranscriptAt env M (regs .x14) t2 ∧
        xs.length = 16 ∧ EListAt M (M.getMem (top + 18446744073709551488#64)) (xs.map Model.limbs)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M) ∧ (∃ t1, (Model.TM.grindCheck 13).run t =
      some ((), t1) ∧ TranscriptAt env M (regs .x14) t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, t1, h1, hT⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hssW := ssW hsa t1
  have hlim0 : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hY : True → _ := fun _ => And.intro (ss_pre hS h2 hB hT hlim0) h1
  clear hT h1
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [58] with [hL, hlim] using [hssW]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -⟩ := hB; assumption)
  · exact (hY trivial).1 _ (by rf_simp) (by rf_simp) (by rf_simp)
  have hlay := env.layout
  obtain ⟨hB1, -⟩ := base_call hB hlim hret1_14 (by assumption) hret1_15 (fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    have e : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
    rcases ha with h | h | h
    · rw [e] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)) keep1_1 ⟨hret1_23, hret1_24, hret1_25, hret1_26⟩
  obtain ⟨-, -, -, bP, bL⟩ := Runtime.SavedT.hdr_at top 18446744073709551480#64 m1
  obtain ⟨bc, bp, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551480#64 m1
  simp only [BitVec.reduceAdd] at bP bL bp
  have h16 : m1.getMem (top + 18446744073709551496#64) = 16#64 := bL ▸ hret1_22
  rw [bc, bp] at hret1_19
  have hcl := hret1_21
  simp only [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_zero] at hcl
  rw [BitVec.add_assoc, show (18446744073709551480#64 : Word) + 16#64 = 18446744073709551496#64 from rfl,
    h16] at hcl
  obtain ⟨-, h1⟩ := hY trivial
  obtain ⟨xs, t2, hr, hl⟩ := samples_some 16 t1
  have hq := hret1_27
  rw [ssQ] at hq
  simp only [Samples.Post, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  obtain ⟨hF, hT2⟩ := hq xs t2 hr
  obtain ⟨ptr, cap, hv, -⟩ := hF
  have e8 : vecPtr m1 (top + 18446744073709551480#64) = m1.getMem (top + 18446744073709551488#64) := by
    rw [vecPtr, BitVec.add_assoc]; rfl
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, h16, ?_⟩, xs, t2, rs_ok h1 hr,
    hT2, hl, by rw [← e8, hv.ptr_eq]; exact hv.elems⟩
  obtain ⟨h1, h2, h3⟩ := hret1_19.resolve_left (by simp only [BitVec.toNat_ofNat] at hcl; omega)
  unfold Env.Live at h2
  exact ⟨h1, by simp only [BitVec.toNat_ofNat] at hcl; nlinarith, h3⟩

set_option rv_sym.heap true in
/-- The samples' length checked against `8` (the panic refuted), the arguments of `ring_coefficients`
    (instructions 58 to 78), the run's facts carried. -/
theorem len_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {point s : List E} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hn : 144 ≤ need) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnext : ∀ R M, (CRegs top regs (M.getMem (top + 18446744073709551488#64)) R ∧ BaseM env ret top regs m M ∧
        SBlk env (M.getMem (top + 18446744073709551488#64)) M) ∧
      (∃ xs t2, (Model.ringSwitchRust point s).run t = Run2 point s xs t2 ∧ TranscriptAt env M (regs .x14) t2 ∧
        xs.length = 16 ∧ EListAt M (M.getMem (top + 18446744073709551488#64)) (xs.map Model.limbs)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (BRegs top regs R ∧ BaseM env ret top regs m M ∧
        M.getMem (top + 18446744073709551496#64) = 16#64 ∧ SBlk env (M.getMem (top + 18446744073709551488#64)) M) ∧
      (∃ xs t2, (Model.ringSwitchRust point s).run t = Run2 point s xs t2 ∧ TranscriptAt env M (regs .x14) t2 ∧
        xs.length = 16 ∧ EListAt M (M.getMem (top + 18446744073709551488#64)) (xs.map Model.limbs)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, h16, hS⟩, hW2⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hY : True → _ := fun _ => hW2
  clear hW2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  rv_symT hp stop [78] with [hlim]
  · exact absurd hc (by rw [h16]; decide)
  · refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩, hB, hS⟩,
      hY trivial⟩
    all_goals simp only [Tactic.rf]; rw [h16]; rfl

end Rv64mc.Proof.Whir.RingSwitchW
