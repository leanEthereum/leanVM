/-
  Rv64mc.Proof.Whir.VerifyWhirB.FinEB

  The final level's checked query loop in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (template steps 711 to 756, `VerifyWhirT.f5_ok` to `f9_ok` and `fqloop`): from `merkle`'s result (`Fi4B`) to the
  loop's head (`FQB`), each query's `lanes_of` (`LoW`, `loN` of the row's `leafN lv F` words, `2^F` lanes),
  `fold_row` (`FrW`), `Subspace::at` (`AtW`, `saN mu`) and `novel_eval` (`NeW`, `neN c (mu + 1)`, `c ≤ 2^(mu + 1)`
  by `cN_le`), back to the head with one query fewer (`fQ_succ`) or past the loop (`FCB`). The spill at `sp + 0x110`
  lies in the scratch `RB` does not read (`rb_scr`); the rows' length words lie on the heap (`rowsF_call`).

  ## Main results

  * `rb_scr`, `fvb_keep`, `rowsF_call`, `f5_okB`, `f6_okB`, `f7_okB`, `f8_okB`, `f9_okB`, `fqloopB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirB.MidI
import Rv64mc.Proof.Whir.VerifyWhirB.MidO

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM FinM SlicesT F4Inv FQInv CInv L1Inv L2Inv L3Inv fr_store fin_slot
  hdrs_keep slices_keep slicesT_of spill_at shl_w row_ld q_word fin_call tr_frame slices_call fin_call_f
  sliceR_of_vecT sret_slot sliceU_of_vecT cur_tail dec_w slices_tail)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`RB` across one store into the round loop's scratch** `[top - 440, top - 320)`, which it does not read. -/
theorem rb_scr {env : Env} {top fp b v : Word} {regs : Reg → Word} {N0 lv a k : Nat} {M : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (h1 : top.toNat - 440 ≤ b.toNat) (h2 : b.toNat < top.toNat - 320) :
    RB env top regs fp N0 lv a k (M.setMem b v) := by
  have hs : env.stackLimit.toNat ≤ b.toNat := by omega
  have hbt : b.toNat < top.toNat := by omega
  have h704 : 704 ≤ top.toNat := by omega
  have hk : ∀ c : Word, top.toNat - 600 ≤ c.toNat → c.toNat < top.toNat - 248 →
      ¬ (top.toNat - 440 ≤ c.toNat ∧ c.toNat < top.toNat - 320) → (M.setMem b v).getMem c = M.getMem c :=
    fun c _ _ h3 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (e ▸ ⟨h1, h2⟩))
  exact rb_frame h hG (fr_store (top := top) (Env.Frame.refl hnx) hs hbt) (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack hs]) h704 hk

/-- **The final level's values** at a memory agreeing on their four frame words. -/
theorem fvb_keep {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} (h : FVB top regs lv M)
    (k1 : X.getMem (top + 18446744073709551200#64) = M.getMem (top + 18446744073709551200#64))
    (k2 : X.getMem (top + 18446744073709551248#64) = M.getMem (top + 18446744073709551248#64))
    (k3 : X.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64))
    (k4 : X.getMem (top + 18446744073709551360#64) = M.getMem (top + 18446744073709551360#64)) :
    FVB top regs lv X := by
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
  obtain ⟨-, -, -, -, l3M⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, -, l3X⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  simp only [BitVec.reduceAdd] at l1M l1X l2M l2X l3M l3X
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [l1M] at h2
  rw [l2M] at h3
  rw [l3M] at h4
  exact ⟨by rw [k1]; exact h1, by rw [l1X, k2]; exact h2, by rw [l2X, k3]; exact h3, by rw [l3X, k4]; exact h4⟩

/-- **The rows' length words kept by a frame** whose `out` misses the rows' headers. -/
theorem rowsF_call {env : Env} {M X : MachineState} {s sp : Word} {k W : Nat} {out' : Word → Prop}
    (h : RowsF M s k W) (hS : SlicesT env M s k) (hf : env.Frame sp out' M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out' a → ¬ (s.toNat ≤ a.toNat ∧ a.toNat < s.toNat + 16 * k)) : RowsF X s k W :=
  rowsF_keep h fun j hj => by
    rcases hS with h0 | ⟨hw, -, hl, -⟩
    · omega
    have hlt := hw
    unfold InWin at hlt
    have := env.layout
    have e : (s + BitVec.ofNat 64 (16 * j)).toNat = s.toNat + 16 * j := toNat_add_ofNat (by omega)
    have e8 : (s + BitVec.ofNat 64 (16 * j) + 8#64).toNat = s.toNat + 16 * j + 8 := by
      rw [toNat_add_ofNat (by omega)]; omega
    unfold Env.Live at hl
    exact hf.getMem_below_next hnx (by omega) fun ho => hout _ ho ⟨by omega, by omega⟩

set_option rv_sym.heap true in
/-- **The final level's rows with no abort** (steps 711 to 721): `merkle`'s `Err` to the exit, the folded scalars'
    pointer spilled (in the scratch `RB` does not read), past the loop (`FCB`, `finT ≤ fM`) or the loop's head
    (`FQB`) with the `q` queries and rows. -/
theorem f5_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R X n k, FQB env ret top regs m fp N0 lv n k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, FCB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi4B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1422, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h20, h26, h22, hS, hq, h130, hF, hV⟩, hRB, hgr, hFV, h25, h18, hFd, hx24, hrw⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hT5 := hB.2.1.2.1
  clear hpre
  have hR := And.intro h2 (And.intro h19 h20)
  rv_introT hR
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hq (And.intro h130 (And.intro h26
    (And.intro h22 (And.intro hV (And.intro hRB (And.intro hgr (And.intro hFV (And.intro h25 (And.intro h18
    (And.intro hFd (And.intro hx24 hrw))))))))))))))
  clear hF hS hq h130 h26 h22 hV hB hRB hgr hFV h25 h18 hFd hx24 hrw
  rv_symT hp stop [1250, 1444, 1514] with [hstk]
  all_goals
    obtain ⟨hF, hS, hq, h130, h26, h22, hV, hRB, hgr, hFV, h25, h18, hFd, hx24, hrw⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnM := hB.1.1.2.1
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals
    obtain ⟨hF1, n1⟩ := fin_slot (a := top + 18446744073709551184#64) (v := R Reg.x23) hF hO0 hstk (by tn) (by tn)
      (.inr (.inl ⟨by tn, by tn⟩))
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) →
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem a = M.getMem a := fun a _ _ h3 _ =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (spill_at (by rw [e]; exact e1184)
        (by decide) (by decide)))
    obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (by omega) hk _ (.inl rfl)
    obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (by omega) hk _ (.inr (.inr rfl))
    have k1192 : (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551192#64) =
        M.getMem (top + 18446744073709551192#64) := by simp (disch := decide) only [getMem_setMem_off]
    have k1216 : (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551216#64) =
        M.getMem (top + 18446744073709551216#64) := by simp (disch := decide) only [getMem_setMem_off]
    have RB1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fM regs m lv)
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) :=
      rb_scr hRB hF.1.g.1 hstk hnM (by omega) (by omega)
    have gr1 : Ground (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) (regs .x10) false := by
      unfold Ground at hgr ⊢
      rw [get_slot_hi (by decide) (by omega) htr]
      exact hgr
    have FV1 : FVB top regs lv (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) :=
      fvb_keep hFV (by simp (disch := decide) only [getMem_setMem_off])
        (by simp (disch := decide) only [getMem_setMem_off]) (by simp (disch := decide) only [getMem_setMem_off])
        (by simp (disch := decide) only [getMem_setMem_off])
    have Fd1 : FdB env top regs lv (M.setMem (top + 18446744073709551184#64) (R Reg.x23))
        ((M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551184#64)) :=
      ⟨by rw [k1192]; exact hFd.1, by rw [MachineState.getMem_setMem_eq, n1]; exact hFd.2⟩
  all_goals try
    apply hpast
    exact ⟨⟨rfl, by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩,
      rb_mono RB1 (Nat.le_add_left _ _), gr1, FV1, h25, Fd1⟩
  obtain ⟨hv, hsl⟩ := hV hc_1
  obtain ⟨hql, hrows⟩ := hrw hc_1
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  have e8 : (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 := by decide
  have e16 : (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 := by decide
  rw [BitVec.add_assoc, BitVec.add_assoc, ← pS, ← lS] at hsl
  rw [e8] at pS
  rw [e16] at lS
  have hSl := slicesT_of hv hsl hnM
  have hfS := fr_store (top := top) (a := top + 18446744073709551184#64) (v := R Reg.x23)
    (Env.Frame.refl hnM) (by omega) (by omega)
  have hRw : RowsF (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) (vecPtr M (top + 18446744073709551400#64))
      (vecLen M (top + 18446744073709551400#64)).toNat (leafN lv (FOf (LOf regs) lv)) := by
    refine rowsF_call ?_ hSl hfS hnM fun _ h => h.elim
    rw [pS, lS, hql]; exact hrows
  have hSl' := slices_keep (X := M.setMem (top + 18446744073709551184#64) (R Reg.x23)) hSl (by rw [n1])
    fun a h1 h2 => by
      rcases hSl with h0 | ⟨-, -, hl, -⟩
      · omega
      · unfold Env.Live at hl
        exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  rw [pS] at hSl' hRw
  have hcap := hv.2.1.2.2.2
  have hlc := hv.2.2
  have hn : (R Reg.x24).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have hq' := hq.resolve_left hn
  apply hloop _ _ (R Reg.x24).toNat (vecLen M (top + 18446744073709551400#64)).toNat
  refine ⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, Nat.pos_of_ne_zero hn, by rw [shl_w]; rfl, hq'.1, hq'.2,
    by rw [← lS, shl_w (vecLen M (top + 18446744073709551400#64)) 4]; rfl, ?_, hSl',
    by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩,
    by rw [hx24]; exact RB1, gr1, FV1, h25, h18, Fd1, hRw⟩
  have e1 : vecCap M (top + 18446744073709551400#64) =
      M.getMem (rvCapAt (top + 18446744073709551400#64)) := rfl
  rw [← e1] at hcap
  omega

set_option rv_sym.heap true in
/-- **The loop's head and `lanes_of` with no abort** (steps 722 to 730): past the loop when no row is left (`FCB`),
    else `lanes_of` of the row's `leafN lv F` words at the level `x18 = lv` (`loN`, `fQ_succ`), `2^F` lanes, to
    `FL1B` with `N` the heap's `NEXT` at the head. -/
theorem f6_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needL : Nat} (hnL : 704 + needL ≤ need) (hlo : LoW env p L.closure0.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat}
    (hpast : ∀ R X, FCB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩)
    (hok : ∀ R X N, FL1B env ret top regs m fp N0 lv n k N R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1462, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FQB env ret top regs m fp N0 lv (n + 1) k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h26, h22, hn, h24, hqw, hqa, h27, h16k, hSl, hS, h130, hF⟩, hRB, hgr, hFV, h25, h18, hFd, hRw⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlv64 : lv < 2 ^ 64 := by
    obtain ⟨-, hl1, hl2, -⟩ := xl_get hRB.1
    have := (M.getMem (top + 18446744073709551016#64)).isLt
    omega
  have hfit : (env.next M).toNat + loN (leafN lv (FOf (LOf regs) lv)) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    rw [fQ_succ] at hb
    generalize fL regs m lv n = P at hb
    generalize loN (leafN lv (FOf (LOf regs) lv)) = S at hb ⊢
    omega
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22
    (And.intro hSl (And.intro hqw (And.intro hqa (And.intro h24 (And.intro h27 (And.intro hRB (And.intro hgr
    (And.intro hFV (And.intro h25 (And.intro h18 (And.intro hFd hRw))))))))))))))))
  clear hF hS h130 h26 h22 hSl hqw hqa h24 h27 hB hRB hgr hFV h25 h18 hFd hRw
  rv_symT hp stop [1514, 1462] with [hL, hlim] using [hlo]
  all_goals
    obtain ⟨hF, hS, h130, h26, h22, hSl, hqw, hqa, h24, h27, hRB, hgr, hFV, h25, h18, hFd, hRw⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · exact hpast _ _ ⟨⟨rfl, hS, h130, hF⟩, rb_mono hRB (Nat.le_add_left _ _), hgr, hFV, h25, hFd⟩
  all_goals
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => hc (by rw [h27, h0])
    have H := row_ld hSl hk hW
    have Hq := q_word hqw hqa hn hW
    have hW0 : (M.getMem (R Reg.x9 + 8#64)).toNat = leafN lv (FOf (LOf regs) lv) := by
      have := hRw 0 hk
      rwa [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  all_goals try first
    | exact H.1 | exact H.2.1 | exact H.2.2.1 | exact H.2.2.2.1 | exact Hq.1 | exact Hq.2 | exact H.2.2.2.2
    | (rw [loN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hW0)]
       exact hfit)
  have V1 : VecT env m1 (top + 18446744073709551400#64) 16 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have e400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  have hout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R Reg.x0) L.s43.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551400#64) (R Reg.x18) (M.getMem (R Reg.x9)) (M.getMem (R Reg.x9 + 8#64)) (R Reg.x14)
      (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (M.getMem (R Reg.x11)) (R Reg.x20) (R Reg.x21) (R Reg.x22)
      (R Reg.x11) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
      Reg.x1 (L.base + 2924#64)) M a → top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    exact VerifyWhirT.slot_in e400 ha.1 (by omega)
  have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_25 hret1_15 (fun a ha => .inl (hout a ha))
    keep1_1 hT.1 hT.2
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  obtain ⟨cG, pG, -⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
  have hnM := hB.1.1.2.1
  have hSout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R Reg.x0) L.s43.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551400#64) (R Reg.x18) (M.getMem (R Reg.x9)) (M.getMem (R Reg.x9 + 8#64)) (R Reg.x14)
      (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (M.getMem (R Reg.x11)) (R Reg.x20) (R Reg.x21) (R Reg.x22)
      (R Reg.x11) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
      Reg.x1 (L.base + 2924#64)) M a → ¬ ((R Reg.x9).toNat ≤ a.toNat ∧ a.toNat < (R Reg.x9).toNat + 16 * k) :=
    fun a ha h => by
      have := hout a ha
      rcases hSl with h0 | ⟨-, -, hl, -⟩
      · omega
      · unfold Env.Live at hl; omega
  have hSl1 := slices_call hSl hret1_14 hnM hSout
  have hRw1 := rowsF_call hRw hSl hret1_14 hnM hSout
  have hsN : (R .x9).toNat + 16 * k ≤ (env.next M).toNat := by
    rcases hSl with h0 | ⟨-, -, hl, -⟩
    · omega
    · exact hl
  have hgN : vecCap m1 (top + 18446744073709551320#64) = 0#64 ∨ (vecPtr m1 (top + 18446744073709551320#64)).toNat +
      80 * (vecCap m1 (top + 18446744073709551320#64)).toNat ≤ (env.next M).toNat := by
    have hgl := hF.1.g.1.2.1.2.2.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hgl
    rw [cG, pG]
    rcases hgl with h | ⟨-, h, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · unfold Env.Live at h; exact .inr (by rw [Nat.mul_comm]; exact h)
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1200 : (top + 18446744073709551200#64).toNat + 416 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have e1248 : (top + 18446744073709551248#64).toNat + 368 = top.toNat := by tn
  have e1272 : (top + 18446744073709551272#64).toNat + 344 = top.toNat := by tn
  have e1360 : (top + 18446744073709551360#64).toNat + 256 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  have hb1 := hret1_24
  rw [loN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hW0)] at hb1
  have R1 := rb_frame (k' := fL regs m lv n) hRB hF.1.g.1 hret1_14 (fun b hb => by have := hout b hb; omega)
    (by
      rw [fQ_succ]
      generalize fL regs m lv n = P
      generalize loN (leafN lv (FOf (LOf regs) lv)) = S at hb1 ⊢
      omega) (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by have := hout _ ho; omega]
    exact hgr
  have FV1 : FVB top regs lv m1 := fvb_keep hFV (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
    (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
  have hlen : (vecLen m1 (top + 18446744073709551400#64)).toNat = 2 ^ FOf (LOf regs) lv := by
    rw [hret1_22, h18, hW0]
    by_cases h0 : lv = 0
    · subst h0; simp [leafN]
    · have hne : BitVec.ofNat 64 lv ≠ 0#64 := fun e => by
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlv64] at this
        exact h0 this
      unfold leafN
      simp only [hne, h0, ↓reduceIte]
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  apply hok _ _ (env.next M).toNat
  exact ⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1, hsN, hn0, hgN,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, V1, hret1_23⟩, (xb_n0 hRB.2.2).2, R1, gr1, FV1,
    h25, h18,
    ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩, hRw1, hlen⟩

set_option rv_sym.heap true in
/-- **`fold_row` with no abort** (steps 731 to 736) of the `2^F` lanes over the rounds' `F` (`FVB`, live by `LvM`),
    writing only the lanes' buffer at or above `N ≥ N0`, past the folds and `glued`'s buffer: `RB` kept. -/
theorem f7_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 704 + needF ≤ need) (hfr : FrW env p L.foldRow.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k N : Nat}
    (hok : ∀ R X, FL2B env ret top regs m fp N0 lv n k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1474, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FL1B env ret top regs m fp N0 lv n k N R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1462, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hsN, hmN, hgN, hS, h130, hF, hV, hfr'⟩, hN0,
    hRB, hgr, hFV, h25, h18, hFd, hRw, hlen⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hrw := sliceR_of_vecT hF.1.rV hnM
  rw [← h26, ← h22] at hrw
  have hlr : (vecLen M (top + 18446744073709551400#64)).toNat = 2 ^ (R .x22).toNat := by
    rw [h22, hFV.2.2.2]; exact hlen
  have hpl : (R .x22).toNat = 0 ∨ Runtime.WinB.Placed env M (R .x26) (32 * (R .x22).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hF.1.rV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rw [h22, h26]
    rcases hb with hb | ⟨-, hb, -⟩
    · left; omega
    · right; left; unfold Env.Live at hb; omega
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22
    (And.intro hSl (And.intro hsN (And.intro hmN (And.intro hgN (And.intro hfr' (And.intro hN0 (And.intro hRB
    (And.intro hgr (And.intro hFV (And.intro h25 (And.intro h18 (And.intro hFd hRw)))))))))))))))))
  clear hF hS h130 h26 h22 hSl hsN hmN hgN hfr' hB hN0 hRB hgr hFV h25 h18 hFd hRw
  rv_symT hp stop [1474] with [hL, hlim] using [hfr]
  all_goals try first | exact hV.2.2 | exact hlr
  obtain ⟨hF, hS, h130, h26, h22, hSl, hsN, hmN, hgN, hfr', hN0, hRB, hgr, hFV, h25, h18, hFd, hRw⟩ := hX.down
  have hB := hF.1.base
  have hlay := env.layout
  have hrow : ∀ a, Spec.Whir.FoldRow.Out (updReg (Tactic.rf (R Reg.x0) L.s44.hi (top + 18446744073709550912#64)
      (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (top + 18446744073709551400#64)
      (R Reg.x19) (R Reg.x26) (R Reg.x22) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (R Reg.x19)
      (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28)
      (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 2948#64)) M a →
      N ≤ a.toNat ∧ a.toNat < (env.next M).toNat := fun a ha => by
    simp only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.E.byteSize] at ha
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    · unfold Env.Live at hb
      rcases hfr' with h0 | h0
      · rw [h0] at hl; simp only [BitVec.toNat_ofNat] at hl; omega
      · exact ⟨by omega, by have := Nat.mul_le_mul_left 16 hl; omega⟩
  obtain ⟨hF1, rd⟩ := fin_call_f hF hO0 hlim hret1_14 hret1_17 hret1_15 hrow hmN hgN keep1_1
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 _ _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1)
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
  have hnM := hB.1.1.2.1
  have hSl1 := slices_call hSl hret1_14 hnM fun a ha h => by have := hrow a ha; omega
  have hRw1 := rowsF_call hRw hSl hret1_14 hnM fun a ha h => by have := hrow a ha; omega
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1200 : (top + 18446744073709551200#64).toNat + 416 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have e1248 : (top + 18446744073709551248#64).toNat + 368 = top.toNat := by tn
  have e1272 : (top + 18446744073709551272#64).toNat + 344 = top.toNat := by tn
  have e1360 : (top + 18446744073709551360#64).toNat + 256 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega)
  have hnx := (env.next M).isLt
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fL regs m lv n) m1 := by
    refine rb_keep hRB hF.1.g.1 hret1_14.1 ?_ (by omega) (fun j hj => ?_) (fun a h1 _ _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1)) fun b h1 h2 => ?_
    · have := hret1_16
      generalize fL regs m lv n = P
      omega
    · obtain ⟨h4, h5⟩ := xb_n0 hRB.2.2
      have e : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
      exact hret1_14.getMem_below_next hnM (by rw [e]; omega) fun ho => by
        have := hrow _ ho
        rw [e] at this
        omega
    · have hgl := hF.1.g.1.2.1.2.2.1
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hgl
      rcases hgl with h | ⟨-, h, -⟩
      · omega
      · unfold Env.Live at h
        refine hret1_14.getMem_below_next hnM (by omega) fun ho => ?_
        have := hrow b ho
        rcases hgN with h' | h'
        · rw [h'] at h2; simp only [BitVec.toNat_ofNat] at h2; omega
        · omega
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by have := hrow _ ho; omega]
    exact hgr
  have FV1 : FVB top regs lv m1 := fvb_keep hFV (rd _ (by omega)) (rd _ (by omega)) (rd _ (by omega))
    (rd _ (by omega))
  apply hok
  exact ⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, R1, gr1, FV1, h25, h18,
    ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩, hRw1⟩

set_option rv_sym.heap true in
/-- **`Subspace::at` with no abort** (steps 737 to 743) of the subspace at `sp + 0x140` (`mu + 1` roots, `FVB`)
    into `sp + 0x1e8`: `saN mu` of `fL`, its point the shorter of the roots and inverses, `mu + 1`. -/
theorem f8_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 704 + needA ≤ need) (hat : AtW env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat}
    (hok : ∀ R X, FL3B env ret top regs m fp N0 lv n k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1488, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FL2B env ret top regs m fp N0 lv n k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1474, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hS, h130, hF⟩, hRB, hgr, hFV, h25, h18, hFd,
    hRw⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have e24 : top + 18446744073709551232#64 + 24#64 = top + 18446744073709551256#64 := by
    rw [BitVec.add_assoc]; rfl
  have hV1 := hF.2.1
  have hV2 : VecT env M (top + 18446744073709551232#64 + 24#64) 8 := by rw [e24]; exact hF.2.2
  obtain ⟨-, -, -, -, l1⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l2⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  simp only [BitVec.reduceAdd] at l1 l2
  have hr1 : (M.getMem (top + 18446744073709551248#64)).toNat = muOf regs lv + 1 := by rw [← l1]; exact hFV.2.1
  have hr2 : (M.getMem (top + 18446744073709551272#64)).toNat = muOf regs lv + 1 := by rw [← l2]; exact hFV.2.2.1
  have hfit : (env.next M).toNat + saN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    unfold fL at hb
    generalize neN (cN regs lv) (muOf regs lv + 1) + fQ regs m lv n = P at hb
    generalize saN (muOf regs lv) = S at hb ⊢
    omega
  clear l1 l2
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22 (And.intro hSl
    (And.intro hRB (And.intro hgr (And.intro hFV (And.intro h25 (And.intro h18 (And.intro hFd (And.intro hRw
    (And.intro hr1 (And.intro hr2 hfit)))))))))))))))
  clear hF hS h130 h26 h22 hSl hB hRB hgr hFV h25 h18 hFd hRw hr1 hr2 hfit
  rv_symT hp stop [1488] with [hL, hlim] using [hat]
  all_goals
    obtain ⟨hF, hS, h130, h26, h22, hSl, hRB, hgr, hFV, h25, h18, hFd, hRw, hr1, hr2, hfit⟩ := hX.down
  · exact hV1.2.2
  · exact hV2.2.2
  · rw [saN_eq (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)]
    exact hfit
  have hB := hF.1.base
  have hlay := env.layout
  have V1 : VecT env m1 (top + 18446744073709551400#64) 8 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => by
    have := sret_slot (top := top) (by omega) rfl ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_25 hret1_15
    (fun a ha => .inl (sret_slot (top := top) (by omega) rfl ha)) keep1_1 hT.1 hT.2
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
  have hnM := hB.1.1.2.1
  have hSl1 := slices_call hSl hret1_14 hnM fun a ha h => by
    have := sret_slot (top := top) (by omega) rfl ha
    rcases hSl with h0 | ⟨-, -, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega
  have hRw1 := rowsF_call hRw hSl hret1_14 hnM fun a ha h => by
    have := sret_slot (top := top) (by omega) rfl ha
    rcases hSl with h0 | ⟨-, -, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1200 : (top + 18446744073709551200#64).toNat + 416 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have e1248 : (top + 18446744073709551248#64).toNat + 368 = top.toNat := by tn
  have e1272 : (top + 18446744073709551272#64).toNat + 344 = top.toNat := by tn
  have e1360 : (top + 18446744073709551360#64).toNat + 256 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  have hb1 := hret1_24
  rw [saN_eq (by
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)] at hb1
  have R1 := rb_frame (k' := fV regs m lv n) hRB hF.1.g.1 hret1_14
    (fun b hb => by have := sret_slot (top := top) (by omega) rfl hb; omega)
    (by
      unfold fL fV
      generalize neN (cN regs lv) (muOf regs lv + 1) + fQ regs m lv n = P
      generalize saN (muOf regs lv) = S at hb1 ⊢
      omega) (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by
      have := sret_slot (top := top) (by omega) rfl ho; omega]
    exact hgr
  have FV1 : FVB top regs lv m1 := fvb_keep hFV (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
    (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
  have hl1 : (vecLen m1 (top + 18446744073709551400#64)).toNat = muOf regs lv + 1 := by
    rw [hret1_22]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hr1, hr2, Nat.min_self]
  apply hok
  exact ⟨⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, V1⟩, R1, gr1, FV1, h25, h18,
    ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩, hRw1, hl1⟩

set_option rv_sym.heap true in
/-- **The query checked with no abort** (steps 744 to 756): `novel_eval` of the `c` folded scalars (`FdB`, live) at
    `Subspace::at`'s point (`mu + 1` words, live), `c ≤ 2^(mu + 1)` at the final level (`cN_le`), `neN c (mu + 1)`
    of `fV`; the comparison (`WhirFinalQuery` to the exit), the cursors advanced, back to the head (`FQB`) with one
    query and one row fewer, or past the loop (`FCB`). -/
theorem f9_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 704 + needV ≤ need) (hne : NeW env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hback : ∀ R X, FQB env ret top regs m fp N0 lv n (k - 1) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, FCB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FL3B env ret top regs m fp N0 lv n k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1488, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hS, h130, hF⟩, hV⟩, hRB, hgr, hFV, h25, h18,
    hFd, hRw, hlen⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pS lS
  have hwk : NovelBasisT.SliceK env (M.getMem (top + 18446744073709551408#64))
      (M.getMem (top + 18446744073709551416#64)) := by
    have := sliceU_of_vecT hV hnM
    rwa [pS, lS] at this
  have fc : (M.getMem (top + 18446744073709551192#64)).toNat = cN regs lv := hFd.1
  have fw : (M.getMem (top + 18446744073709551416#64)).toNat = muOf regs lv + 1 := by rw [← lS]; exact hlen
  have hpow : cN regs lv ≤ 2 ^ (muOf regs lv + 1) := cN_le hlast (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).1
  have hfitN : (env.next M).toNat + neN (cN regs lv) (muOf regs lv + 1) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    unfold fV at hb
    generalize fQ regs m lv n = P at hb
    generalize neN (cN regs lv) (muOf regs lv + 1) = S at hb ⊢
    omega
  have hwP : (M.getMem (top + 18446744073709551416#64)).toNat = 0 ∨ Runtime.WinB.Placed env M
      (M.getMem (top + 18446744073709551408#64)) (8 * (M.getMem (top + 18446744073709551416#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := id hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rw [← pS, ← lS]
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (by omega)
    · refine .inr (.inl ?_)
      unfold Env.Live at hb
      have := Nat.mul_le_mul_left 8 hl
      omega
  have hhP : (M.getMem (top + 18446744073709551192#64)).toNat = 0 ∨ Runtime.WinB.Placed env M
      (M.getMem (top + 18446744073709551184#64)) (16 * (M.getMem (top + 18446744073709551192#64)).toNat) :=
    .inr (.inl (by rw [fc]; exact hFd.2))
  clear pS lS
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro h130 (And.intro h26 (And.intro h22 (And.intro hSl
    (And.intro hqw (And.intro hqa (And.intro h24 (And.intro h27 (And.intro hRB (And.intro hgr (And.intro hFV
    (And.intro h25 (And.intro h18 (And.intro hFd hRw)))))))))))))))
  clear hF h130 h26 h22 hSl hqw hqa h24 h27 hB hV hRB hgr hFV h25 h18 hFd hRw
  rv_symT hp stop [1250, 1444, 1514] with [hL, hlim] using [hne]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [fc, fw]; exact hpow
  · rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fc)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fw)]
    exact hfitN
  all_goals
    obtain ⟨hF, h130, h26, h22, hSl, hqw, hqa, h24, h27, hRB, hgr, hFV, h25, h18, hFd, hRw⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => False.elim ha
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_17 hret1_15 (fun a ha => False.elim ha)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
  all_goals try (apply hexit; exact ⟨rfl, hF1.1.base⟩)
  all_goals
    have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
    obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
    have hSl1 := slices_call hSl hret1_14 hB.1.1.2.1 fun a ha => False.elim ha
    have hRw1 := rowsF_call hRw hSl hret1_14 hB.1.1.2.1 fun a ha => False.elim ha
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have e1200 : (top + 18446744073709551200#64).toNat + 416 = top.toNat := by tn
    have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
    have e1248 : (top + 18446744073709551248#64).toNat + 368 = top.toNat := by tn
    have e1272 : (top + 18446744073709551272#64).toNat + 344 = top.toNat := by tn
    have e1360 : (top + 18446744073709551360#64).toNat + 256 = top.toNat := by tn
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
    have hb1 := hret1_16
    rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fc)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fw)] at hb1
    have R1 := rb_frame (k' := fQ regs m lv n) hRB hF.1.g.1 hret1_14 (fun _ h => h.elim)
      (by
        unfold fV
        generalize fQ regs m lv n = P
        generalize neN (cN regs lv) (muOf regs lv + 1) = S at hb1 ⊢
        omega) (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    have gr1 : Ground m1 (regs .x10) false := by
      unfold Ground at hgr ⊢
      rw [keep1_1 _ (Tactic.le_of_toNat (by tn))]
      exact hgr
    have FV1 : FVB top regs lv m1 := fvb_keep hFV (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
      (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
    have Fd1 : FdB env top regs lv m1 (m1.getMem (top + 18446744073709551184#64)) :=
      ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩
  · obtain ⟨cw, ca, c8⟩ := cur_tail (w := 8) hqw hqa hn (by decide)
    simp only [Nat.add_sub_cancel] at cw
    have hs16 : (16 * k) - 16 = 16 * (k - 1) := by rw [Nat.mul_sub_one]
    have d24 : R .x24 + 18446744073709551608#64 = BitVec.ofNat 64 (8 * n) := by
      rw [h24, show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
        dec_w (by omega) (by decide), show 8 * (n + 1) - 8 = 8 * n by omega]
    have d27 : R .x27 + 18446744073709551600#64 = BitVec.ofNat 64 (16 * (k - 1)) := by
      rw [h27, show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        dec_w (by omega) (by decide), hs16]
    have hn1 : 0 < n := Nat.pos_of_ne_zero fun h0 => hc (by rw [d24, h0])
    have hRw2 : RowsF m1 (R .x9 + 16#64) (k - 1) (leafN lv (FOf (LOf regs) lv)) := by
      have h' := hRw1
      rw [show k = k - 1 + 1 by omega] at h'
      exact rowsF_tail h'
    apply hback
    exact ⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn1, d24, cw, ca, d27, by omega, slices_tail hSl1 hk,
      by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, R1, gr1, FV1, h25, h18, Fd1, hRw2⟩
  · apply hpast
    exact ⟨⟨rfl, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, rb_mono R1 (Nat.le_add_left _ _),
      gr1, FV1, h25, Fd1⟩

/-- **The checked query loop with no abort** (head pc 1444): `Total.loop` over the queries left. -/
theorem fqloopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needL needF needA needV : Nat} (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need)
    (hnA : 704 + needA ≤ need) (hnV : 704 + needV ≤ need)
    (hlo : LoW env p L.closure0.idx needL) (hfr : FrW env p L.foldRow.idx needF)
    (hat : AtW env p L.«at».idx needA) (hne : NeW env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R X, FCB env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X n k, FQB env ret top regs m fp N0 lv n k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun n R M => ∃ k, FQB env ret top regs m fp N0 lv n k R M)
    fun n R M ⟨k, hI⟩ ih => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hI.1.2.2.2.1; omega⟩
      exact f6_okB env p i L hp hL hnL hlo hstk h16 hW hre hpre (n := n') (k := k) hpast
        (fun R1 M1 N h1 => f7_okB (N := N) env p i L hp hL hnF hfr hstk h16 hW hre hpre
          (f8_okB env p i L hp hL hnA hat hstk h16 hW hre hpre
            (f9_okB env p i L hp hL hnV hne hstk h16 hW hre hpre hlast hexit
              (fun R' M' h' => ih n' R' M' (by omega) ⟨k - 1, h'⟩) hpast)) R1 M1 h1) R M hI
  exact fun R M n k h => key n R M ⟨k, h⟩

end Rv64mc.Proof.Whir.VerifyWhirB
