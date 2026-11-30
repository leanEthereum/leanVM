/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinA2

  The final level's opening in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template
  steps 694 to 710), the twin of `VerifyWhirB.f4_okB`: from `FinA.Fi3F` to `FinDefs.Fi4F`, `sample_queries`' `Err`
  exit to `XF` with its payload. The claim's first limb is spilled to `sp + 0x128` (step 699, `FinV`'s `c1Slot`);
  `Transcript::merkle` (`MkF`: `MkW` with `Merkle.specAlN` and `MkPay`) opens the queries against the level's root
  (`WG`'s digest at `x15`) at the block length `x8` holds and `leafN lv F` words, the run past it `fC`'s. The two
  spills write frame words below `top - 392`, so the level's values, the folded scalars and the queries (on the heap)
  are kept by them and by the call.

  ## Main results

  * `fa_run_fM`, `fa_run_fM_none`, `f4_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinA
import Rv64mc.Proof.Whir.VerifyWhirW.MidG

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB Fi3B Fi4B RB MkW muOf qOf leafN LOf FOf aOf cN rb_frame sp_base xb_fit
  live_of_vecT spill_ne_scr mkN_eq len_keep get_slot_hi)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM fin_call fin_slot hdrs_keep)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

section Run

variable (d : LvD) (folded : List E) (qs : List (BitVec 64)) (t : Model.TState)

theorem fa_run_fM_none (h : (Model.TM.merkle d.s.currentRoot d.blockLength qs d.leafWords).run t = none) :
    (fM d folded qs).run t = none := by
  unfold fM; exact run_none h

theorem fa_run_fM {words : List (List (BitVec 64))} {t' : Model.TState}
    (h : (Model.TM.merkle d.s.currentRoot d.blockLength qs d.leafWords).run t = some (words, t')) :
    (fM d folded qs).run t = (fC d folded qs words).run t' := by
  unfold fM; rw [run_some h]

end Run

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

-- The run over the two spills and `merkle`, with the B facts and the values carried, exceeds the default budget.
set_option maxHeartbeats 435000 in
set_option rv_sym.heap true in
/-- **The final level's openings with values** (steps 694 to 710): `f4_okB` with the run: `sample_queries`' `Err`
    to the exit with its payload, the spills (the claim's first limb at `sp + 0x128`), `Transcript::merkle` (`MkF`)
    of the queries against the root at the block length in `x8`, the run past it (`fC`'s) or the `Err` tag and its
    payload. -/
theorem f4_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 704 + needM ≤ need) (hmk : MkF env p L.merkle.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fi4F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1422, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi3F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1388, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨⟨h2, h20, h27, h26, h22, hS, hF, hV⟩, hRB, hFV, h25, h18, hx9, hFd, hGq⟩, s, rate, rest', c, al, rs,
    sub, nb, folded, hC, hS', h21, hbl, hFo, hErr, hOk⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  by_cases hz : M.getMem (slTag top) = 18446744073709551615#64
  · -- `sample_queries`' `Err`: its payload to the exit
    obtain ⟨hGn, hPay⟩ := hErr hz
    subst hGn
    have hpay := hPay hz
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hpay hz
    clear hErr hOk hC hS' h21 hbl hFo hPay hpre hV hRB hFV h25 hx9 hFd hGq hS
    have hR := And.intro h2 (And.intro h20 h18)
    rv_introT hR
    clear h27 h26 h22
    rv_symT hp stop [1250, 1398] with [hL, hlim]
    all_goals first | exact absurd hz hc | exact hexit _ _ ⟨rfl, hB, hpay⟩
  obtain ⟨qs, hSV, tk, hGk, hTk⟩ := hOk hz
  clear hErr hOk
  have hrw : Runtime.MemsetT.InWin env (regs .x15) 32 := hpre.2.2.2.2.1
  have hx15 := hF.1.w.2.2.2.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hOp := VerifyWhirT.base_openings hB hpre hre hnx (by omega)
  have hmk' := hmk tk s.currentRoot qs
  -- `merkle`'s functional precondition at the memory after the two spills
  have hlay := env.layout
  have hs1 := fin_slot (a := top + 18446744073709551208#64) (v := R .x21) hF hO0 hlim (by tn) (by tn)
    (.inr (.inr (.inl ⟨by tn, by tn⟩)))
  have hs2 := fin_slot (a := top + 18446744073709551216#64) (v := R .x27) hs1.1 hO0 hlim (by tn) (by tn)
    (.inr (.inr (.inl ⟨by tn, by tn⟩)))
  have hn2 : env.next ((M.setMem (top + 18446744073709551208#64) (R .x21)).setMem
        (top + 18446744073709551216#64) (R .x27)) = env.next M :=
    hs2.2.trans hs1.2
  have e2 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 408 ∨ top.toNat - 392 ≤ x.toNat →
      ((M.setMem (top + 18446744073709551208#64) (R .x21)).setMem
        (top + 18446744073709551216#64) (R .x27)).getMem x = M.getMem x := fun x hx => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have hHs : HeapKept env M ((M.setMem (top + 18446744073709551208#64) (R .x21)).setMem
        (top + 18446744073709551216#64) (R .x27)) :=
    ⟨by rw [hn2], fun b hb => e2 b (.inl (by omega))⟩
  have hpreM : ∀ r : Reg → Word, r .x2 = top + 18446744073709550912#64 → r .x10 = top + 18446744073709551400#64 →
      r .x11 = regs .x10 → r .x12 = M.getMem (top + 18446744073709551096#64) → r .x13 = R .x8 →
      r .x14 = M.getMem (top + 18446744073709551408#64) → r .x15 = M.getMem (top + 18446744073709551416#64) →
      Merkle.PreAlN env tk s.currentRoot qs r ((M.setMem (top + 18446744073709551208#64) (R .x21)).setMem
        (top + 18446744073709551216#64) (R .x27)) := by
    intro r r2 r10 r11 r12 r13 r14 r15
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hpre.2.2.2.2.2.2.2.1
    have ha360 : (regs .x10).toNat + Layouts.Transcript.byteSize < 2 ^ 64 := by
      have := hpre.1.2.1; unfold Runtime.MemsetT.InWin at this; have := env.heapEnd.isLt
      simp only [Layouts.Transcript.byteSize] at *; omega
    have trM := tr_keep hTk ha360 htr hB.2.2.1.2.1 (by rw [hn2])
      fun b hb => e2 b (hb.imp (fun h => by omega) fun h => by omega)
    have hd := (wg_get hC.1.2.2.2.2.2.1).2.2.2
    have hz64 : qs.length < 2 ^ 64 := by have := hSV.2.2.1; have := hSV.2.1; omega
    refine ⟨⟨⟨⟨by rw [r11]; exact trM,
      md_slot_1e8 _ (n := 24) (by decide) hs2.1.1.base.2.2.1 hlim htr (by rw [hn2]; exact hnM) r2 r10 r11,
      by rw [r12, hx15]; exact Transcript.digest_keep hd fun y h1 h2 => e2 y (.inr (by
        rw [toNat_alignToDword] at h1; omega)),
      by rw [r2, r12, hx15]; exact .inr (by rw [e704]; omega),
      ⟨by rw [r15]; exact BitVec.eq_of_toNat_eq (by rw [hSV.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz64]),
        by rw [r14]; exact keepWords hHs hSV.2.2.2.1 hSV.2.2.2.2.1⟩,
      by rw [r14]; exact hHs.live hSV.2.2.2.2.1⟩, by rw [r12, hx15, r11]; exact hrT⟩,
      by rw [r11]; exact md_tal_of trM (VerifyWhirT.base_openings hs2.1.1.base hpre hre hnx (by omega))⟩,
      by rw [r13, hbl]; exact md_shl_ne _⟩
  have hPM := PLift.up hpreM
  clear hpreM hs1 hs2 e2 hHs hn2
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h20 h18)
  rv_introT hR
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h27 (And.intro h26 (And.intro h22 (And.intro hV
    (And.intro hRB (And.intro hFV (And.intro h25 (And.intro hx9 (And.intro hFd hGq)))))))))))
  have hZ := PLift.up (And.intro hC (And.intro hS' (And.intro h21 (And.intro hbl (And.intro hFo (And.intro hSV
    (And.intro hGk hTk)))))))
  clear hF hS h27 h26 h22 hV hRB hFV h25 hx9 hFd hGq hC hS' h21 hbl hFo hSV hGk hTk
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have hro' := hro
  rw [← hx15] at hrw hro'
  rv_symT hp stop [1250, 1422] with [hL, hlim] using [hmk']
  all_goals
    obtain ⟨hF, hS, h27, h26, h22, hV, hRB, hFV, h25, hx9, hFd, hGq⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · exact absurd hc hz
  all_goals
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hs1 := fin_slot (a := top + 18446744073709551208#64) (v := R Reg.x21) hF hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inl ⟨by tn, by tn⟩)))
    have hs2 := fin_slot (a := top + 18446744073709551216#64) (v := R Reg.x27) hs1.1 hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inl ⟨by tn, by tn⟩)))
    obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    simp only [BitVec.reduceAdd] at pS lS
    have hq : (M.getMem (top + 18446744073709551416#64)).toNat = 0 ∨
        (Runtime.MemsetT.InWin env (M.getMem (top + 18446744073709551408#64))
          (8 * (M.getMem (top + 18446744073709551416#64)).toNat) ∧
          (M.getMem (top + 18446744073709551408#64)).toNat % 8 = 0) := by
      have := VerifyWhirT.sliceU_of_vecT (hV hc) hnM
      rwa [pS, lS] at this
    have hq' : (M.getMem (top + 18446744073709551416#64)).toNat = qOf regs lv := (hGq hc).2
  · exact hs2.1.1.base.2.1.2.2.2.2.2
  · exact VerifyWhirT.base_openings hs2.1.1.base hP.down hre hnx (by omega)
  · exact hq
  · have hfit := xb_fit hRB.2.2
    rw [mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv)) (by rg; exact hq') (by rg; exact hx9)]
    change _ + (VerifyWhirB.mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) + VerifyWhirB.fM regs m lv) ≤ _ at hfit
    generalize VerifyWhirB.fM regs m lv = K at hfit
    generalize VerifyWhirB.mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hfit ⊢
    omega
  · exact sp_base hs2.1.1.base hP.down hre hnx (by omega) hCB.sp
  · rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709551416#64)).toNat with h0 | h0
    · exact .inl h0
    · refine .inr (.inl ?_)
      have := live_of_vecT (hV hc) (by rw [lS]; omega)
      rw [pS, lS] at this
      rw [hs2.2, hs1.2]
      exact this
  all_goals try exact md_mkS_of (hPM.down _ (by rg) (by rg) (by rg) (by rg) (by rg) (by rg) (by rg))
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hF1, rdo, rd⟩ := fin_call hs2.1 hO0 hlim htr hro hret1_14 hret1_35 hret1_15
    (fun a ha => VerifyWhirT.merkle_out (top := top) (by omega) rfl rfl hret1_26 ha) keep1_1 hT1 hret1_29
  have h704 : 704 ≤ top.toNat := by omega
  have e1208 : (top + 18446744073709551208#64).toNat + 408 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a :=
    fun a h1 h2 _ h4 => by
      rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (VerifyWhirT.spill_ne e1216 (by decide) (by decide) h4)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (VerifyWhirT.spill_ne e1208 (by decide) (by decide) h4))]
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inr (.inr rfl))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      c ≠ 18446744073709551208#64 → c ≠ 18446744073709551216#64 → m1.getMem (top + c) = M.getMem (top + c) :=
    fun c h1 h2 h3 h4 => by
      have e := VerifyWhirT.fr_toNat_f (c := c) h704 h1
      rw [rd (top + c) (by omega) (by omega), Transcript.getMem_setMem_off h4, Transcript.getMem_setMem_off h3]
  have k1192 := kF 18446744073709551192#64 (by decide) (by decide) (by decide) (by decide)
  have k1216 : m1.getMem (top + 18446744073709551216#64) = R .x27 := by
    rw [rd (top + 18446744073709551216#64) (by omega) (by omega)]
    simp (disch := decide) only [MachineState.getMem_setMem_eq]
  have k1208 : m1.getMem (top + 18446744073709551208#64) = R .x21 := by
    rw [rd (top + 18446744073709551208#64) (by omega) (by omega), Transcript.getMem_setMem_off (by decide),
      MachineState.getMem_setMem_eq]
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1; rwa [hs2.2, hs1.2] at this
  have hFs : env.Frame top Tactic.F M
      ((M.setMem (top + 18446744073709551208#64) (R Reg.x21)).setMem (top + 18446744073709551216#64) (R Reg.x27)) :=
    VerifyWhirT.fr_store (VerifyWhirT.fr_store (Env.Frame.refl hnM) (by tn) (by tn)) (by tn) (by tn)
  have hRBs := rb_frame (k' := VerifyWhirB.fS regs m lv) hRB hF.1.g.1 hFs (fun _ h => h.elim)
    (Nat.le_of_eq (by rw [hs2.2, hs1.2])) h704 fun a _ _ h3 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (spill_ne_scr e1216 (by decide) (by decide) h3)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (spill_ne_scr e1208 (by decide) (by decide) h3))]
  have hb1 := hret1_32
  rw [mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv)) (by rg; exact hq') (by rg; exact hx9)] at hb1
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have gr : Ground m1 (regs .x10) false := by
    have hg := (hGq hc).1
    unfold Ground at hg ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => ?_, get_slot_hi (by decide) h704 htr,
      get_slot_hi (by decide) h704 htr]
    · exact hg
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.opening_offset, e400] at ho
    rcases ho with h | h
    · omega
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega)] at this
      omega
  have e16 : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
    rw [BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
    rw [BitVec.add_assoc]; rfl
  -- the values: kept by the spills and the call; the rows from `merkle`'s contract
  obtain ⟨hC, hS', h21, hbl, hFo, hSV, hGk, -⟩ := hZ.down
  have hrT : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize := hP.down.2.2.2.2.2.2.2.1
  have e2 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 408 ∨ top.toNat - 392 ≤ x.toNat →
      ((M.setMem (top + 18446744073709551208#64) (R Reg.x21)).setMem (top + 18446744073709551216#64)
        (R Reg.x27)).getMem x = M.getMem x := fun x hx => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have hH2 := HeapKept.of_frame hret1_14 (by rw [hs2.2, hs1.2]; exact hnM) fun a ha => by
    rcases VerifyWhirT.merkle_out (top := top) (tr := regs .x10) (by omega) rfl rfl hret1_26 ha with h | h
    · rw [hs2.2, hs1.2]; omega
    · unfold InRange at h; rw [hs2.2, hs1.2]; omega
  have hHk : HeapKept env M m1 := ⟨hn1, fun b hb =>
    (hH2.2 b (by rw [hs2.2, hs1.2]; exact hb)).trans (e2 b (.inl (by omega)))⟩
  have hVk := fa_vals_keepN hC hS' hF.1.aV hF.1.rV hF.1.g.1 hHk h704
    (fun a h1 h2 => (rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2).trans (e2 a (.inr h1)))
    (fun y h1 h2 => (rdo y ((Nat.sub_le _ _).trans (hro.trans h1)) fun ho => by
      rcases VerifyWhirT.merkle_out (top := top) (tr := regs .x10) (by omega) rfl rfl hret1_26 ho with h | h
      · omega
      · unfold InRange at h; unfold Apart at hrT; simp only [Layouts.Transcript.byteSize] at h hrT; omega).trans
      (e2 y (.inr (by omega))))
    hP.down.2.2.2.2.2.1 ((rd (top + 18446744073709551024#64) (by tn) (by tn)).trans (e2 _ (.inl (by tn))))
  have hF64 : FOf (LOf regs) lv < 64 := by
    have := (VerifyWhirB.folds_le (LOf regs) lv (VerifyWhirB.xl_get hRB.1).2.2.1).2; omega
  have hQ := md_mkQ_read (a := top + 18446744073709551400#64) (T := regs .x10)
    (bl := (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength)
    (W := (lvd regs cfg basis lv rate rest' s c al rs sub).leafWords) hret1_33 (by rg) (by rg)
    (by rg; exact hbl) (by rg; rw [hx9, md_leafN_eq hF64])
  have hF4 : (m1.getMem (slTag top) = 18446744073709551615#64 → G = none ∧ ErrPay m1 (slTag top)) ∧
      (m1.getMem (slTag top) ≠ 18446744073709551615#64 → ∃ words : List (List (BitVec 64)),
        (m1.getMem (slLen top)).toNat = words.length ∧
        ArrayAt 16 Merkle.SliceWordsAt m1 (m1.getMem (slPtr top)) words ∧
        RunAt env m1 (regs .x10) G (fC (lvd regs cfg basis lv rate rest' s c al rs sub) folded qs words)) := by
    rcases hrun : (Model.TM.merkle s.currentRoot (lvd regs cfg basis lv rate rest' s c al rs sub).blockLength qs
      (lvd regs cfg basis lv rate rest' s c al rs sub).leafWords).run tk with _ | ⟨words, t'⟩
    · exact ⟨fun _ => ⟨hGk.trans (fa_run_fM_none _ _ _ _ hrun), hret1_34⟩, fun h => absurd (hQ.1 hrun) h⟩
    obtain ⟨⟨ptr, cap, hv⟩, hT'⟩ := hQ.2 words t' hrun
    refine ⟨fun h => absurd h (md_vecAt_tag hv), fun _ => ⟨words, ?_, ?_, t',
      hGk.trans (fa_run_fM _ _ _ _ hrun), hT'⟩⟩
    · rw [← md_vecAt_len hv, e16]
    · have hp := hv.ptr_eq
      rw [Runtime.VecHdrT.vecPtr_eq, e8] at hp
      rw [hp]; exact hv.elems
  have hfb : (R .x23).toNat + 16 * (folded.map Model.limbs).length ≤ (env.next M).toNat := by
    rw [List.length_map, ← hFo.1, hFd.1]; exact hFd.2
  refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, h26.trans pR.symm, h22.trans lR.symm, by rw [k1192]; exact hS, hq,
      by rw [k1216, h27, lA], hF1, hret1_30⟩,
    rb_frame hRBs hs2.1.1.g.1 hret1_14 (fun b hb => ?_) ?_ h704 (fun a h1 h2 _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2), gr,
    ⟨by rw [kF _ (by decide) (by decide) (by decide) (by decide)]; exact hFV.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide) (by decide) (by decide))]
         exact hFV.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide) (by decide) (by decide))]
         exact hFV.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide) (by decide) (by decide))]
         exact hFV.2.2.2⟩,
    h25, rfl, ⟨by rw [k1192]; exact hFd.1, le_trans hFd.2 hn1⟩, hq', fun h => ?_⟩,
    s, rate, rest', c, al, rs, sub, folded, qs, ⟨hVk.1.1, by rw [k1208]; exact h21, hVk.1.2.1⟩, hVk.2,
    ⟨by rw [k1192]; exact hFo.1, md_elist_below hFo.2 (.inr hfb) hHk⟩,
    keepWords hHk hSV.2.2.2.1 hSV.2.2.2.2.1, hHk.live hSV.2.2.2.2.1, hSV.1, hF4.1, hF4.2⟩
  · rcases VerifyWhirT.merkle_out (top := top) (tr := regs .x10) (by omega) rfl rfl hret1_26 hb with h | h
    · omega
    · unfold InRange at h; omega
  · rw [hs2.2, hs1.2]
    change _ ≤ _ + (VerifyWhirB.mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) + VerifyWhirB.fM regs m lv)
    generalize VerifyWhirB.fM regs m lv = K
    generalize VerifyWhirB.mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hb1 ⊢
    omega
  · obtain ⟨hl, hr⟩ := hret1_31 h
    simp only [e16, e8] at hl hr
    refine ⟨hl.trans hq', fun j hj => ?_⟩
    rw [hr j (by rw [hq']; exact hj)]
    exact hx9

end Rv64mc.Proof.Whir.VerifyWhirW
