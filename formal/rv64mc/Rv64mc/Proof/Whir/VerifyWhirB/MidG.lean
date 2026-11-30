/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidG

  The query weights and the opening in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (template steps 325 to 351, `VerifyWhirT.pw_ok`'s and `VerifyWhirT.mk_ok`'s). `Sponge::sample` (`SaW`) leaves no
  ground challenge waiting and allocates nothing; `powers` (`PwW`) spends `pwN q`, its result `q` elements in a fresh
  block. `Transcript::merkle` (`MkW`, from `PreBP`: the root in a caller's frame, the stream `Placed` by `sp_base`, the
  queries live) spends `mkN q W` with `W` the leaf words `x9` holds, carried beside `N6B` and `N7B` (callee-saved
  across the calls). The spills lie below the level's frame words (`rb_st`).

  ## Main definitions

  * `PwW`, `RowsOkL`, `MkW`

  ## Main results

  * `rb_st`, `glen_word`, `pw_okB`, `mk_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirB.RoundM
import Rv64mc.Proof.Field.PowersB
import Rv64mc.Proof.Transcript.MerkleB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirT (N6 N7 N8 BaseM fr_store nm_st nm_call tr_sample_m tr_frame sl_of_vecT pc_keep
  cap_ne_m HS OP WS ownSlice_mono base_openings)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `powers` with no abort and its heap use (`BoolB1b3.powersW`'s form). -/
def PwW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Field.PowersB.PreB env)
    (fun r m r' m' => Field.PowersT.PostT env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Field.PowersB.powBudget r m)
    (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- Unless `Err`, the opened rows: the result's length `x15` and each row slice's length word `x16`. -/
def RowsOkL (r : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (r .x10) ≠ 18446744073709551615#64 →
    (m'.getMem (r .x10 + 16#64)).toNat = (r .x15).toNat ∧
      ∀ j < (r .x15).toNat, m'.getMem (m'.getMem (r .x10 + 8#64) + BitVec.ofNat 64 (16 * j) + 8#64) = r .x16

/-- `Transcript::merkle` with no abort from `PreBP`, its rows, and its heap use (`BoolB1c3.merkleW`'s form with the
    rows of `MerkleRowsB`). -/
def MkW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.MerkleB.PreBP env)
    (fun r m r' m' => (Transcript.MerkleT.PostT env r m r' m' ∧ RowsOkL r m') ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.MerkleB.merkleBudget r m)
    Merkle.Out

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`RB` across a store** into the frame below the level's words (`[top - 704, top - 600)`). -/
theorem rb_st {env : Env} {top fp b v : Word} {regs : Reg → Word} {N0 lv a k : Nat} {M : MachineState}
    (h : RB env top regs fp N0 lv a k M) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hs : env.stackLimit.toNat ≤ b.toNat) (hhi : b.toNat + 608 ≤ top.toNat) :
    RB env top regs fp N0 lv a k (M.setMem b v) := by
  have hbt : b.toNat < top.toNat := by omega
  refine rb_frame h hG (fr_store (top := top) (Env.Frame.refl hnx) hs hbt) (fun _ h => h.elim)
    (by rw [Env.next_setMem_stack hs]) (by omega) ?_
  intro c h1 _ _
  have hne : c.toNat ≠ b.toNat := by omega
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hne)

/-- **`GLen` across a memory agreeing on `glued`'s length word.** -/
theorem glen_word {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState} (h : GLen top regs lv M)
    (e : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551336#64)) :
    GLen top regs lv X := by
  obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
  simp only [BitVec.reduceAdd] at lX lM
  unfold GLen at h ⊢
  rw [lX, e, ← lM]
  exact h

set_option rv_sym.heap true in
/-- **The query weights with no abort** (steps 325 to 342): `sample_queries`' `Err` to the exit, the spill,
    `Sponge::sample` (`SaW`), its two spills, `powers` (`PwW`) within `pwN q`. -/
theorem pw_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needW : Nat} (hnS : 704 + needS ≤ need) (hnW : 704 + needW ≤ need)
    (hsa : SaW env p L.sample.idx needS) (hpw : PwW env p L.powers.idx needW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N7B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧ (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 686, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N6B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧ (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hOP, hV⟩, hRB, hF, hmu, hG, hsub, hlv, hGL⟩, hW4, hx9,
    hRl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hV (And.intro hRB (And.intro hF (And.intro hmu
    (And.intro hG (And.intro hsub (And.intro hlv (And.intro hGL (And.intro hW4 hRl))))))))))))))))
  clear hN hRd h26 h22 h27 hS hOP hV hRB hF hmu hG hsub hlv hGL hW4 hRl
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 686] with [hL, hlim] using [hsa, hpw]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hV, hRB, hF, hmu, hG, hsub, hlv, hGL, hW4, hRl⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  · have hfit := xb_fit hRB.2.2
    simp only [kP] at hfit
    rw [pwN_eq (q := qOf regs lv) (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact (hG hc).2)]
    generalize kM regs m lv = K at hfit
    generalize pwN (qOf regs lv) = P at hfit ⊢
    omega
  obtain ⟨n1, d1, x1⟩ := nm_st (c := 18446744073709550960#64) (v := M.getMem (top + 18446744073709551400#64)) hN
    hRd hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  have T1 := tr_sample_m n1.lv.base hlim htr (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_2
  obtain ⟨n2, d2, F2, -⟩ := nm_call n1 d1 hO0 hlim htr hrt hret1_14 hret1_22 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize] at ha
    simp only [InRange, Layouts.Transcript.byteSize]
    exact .inr ⟨by omega, by omega⟩) keep1_1 T1.1 T1.2
  obtain ⟨n3, d3, x3⟩ := nm_st (c := 18446744073709550952#64) (v := r1 Reg.x10) n2 d2 hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  obtain ⟨n4, d4, x4⟩ := nm_st (c := 18446744073709550944#64) (v := r1 Reg.x11) n3 d3 hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have hT2 := tr_frame n4.lv.base hO0 (by tn) (by omega) hret2_14 fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ha
    omega
  obtain ⟨n5, d5, F5, -⟩ := nm_call n4 d4 hO0 hlim htr hrt hret2_14 hret2_26 hret2_15 (fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ha
    exact .inl ⟨by omega, by omega⟩) keep2_1 hT2.1 hT2.2
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64 ∨ c = 18446744073709551200#64 ∨ c = 18446744073709551336#64) →
      m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        F2 _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have hv := hV hc
  obtain ⟨hgr, hq0⟩ := hG hc
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hq := sl_of_vecT (by omega) hv hnM
  rw [pe, le] at hq
  have V : VecT env m2 (top + 18446744073709551488#64) 16 :=
    ⟨hret2_17, ⟨hret2_18, hret2_19, hret2_20, hret2_21⟩, hret2_22⟩
  have hw := sl_of_vecT (by omega) V hret2_14.2.1
  obtain ⟨-, -, -, pw, lw⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m2
  simp only [BitVec.reduceAdd] at pw lw
  rw [pw, lw] at hw
  -- the B facts
  have htop : 704 ≤ top.toNat := by omega
  have hmono : (env.next M).toNat ≤ (env.next m2).toNat := by
    have a1 := hret1_14.1
    have a2 := hret2_14.1
    rw [x1] at a1
    rw [x4, x3] at a2
    omega
  have hn1 : env.next (M.setMem (top + 18446744073709550960#64) (M.getMem (top + 18446744073709551400#64))) =
      env.next M := x1
  have R0 := rb_st (b := top + 18446744073709550960#64) (v := M.getMem (top + 18446744073709551400#64)) hRB
    hN.lv.g.1 hlim hnM (by tn) (by tn)
  have R1 := rb_frame (k' := kP regs m lv) R0 n1.lv.g.1 hret1_14 (fun b hb => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at hb; omega)
    (by rw [hn1]; omega) htop fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange] at ho; omega
  have R2 := rb_st (b := top + 18446744073709550952#64) (v := r1 Reg.x10) R1 n2.lv.g.1 hlim n2.lv.base.1.1.2.1
    (by tn) (by tn)
  have R3 := rb_st (b := top + 18446744073709550944#64) (v := r1 Reg.x11) R2 n3.lv.g.1 hlim n3.lv.base.1.1.2.1
    (by tn) (by tn)
  have hb2 := hret2_25
  rw [pwN_eq (q := qOf regs lv) (by
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hq0)] at hb2
  have R4 := rb_frame (k' := kM regs m lv) R3 n4.lv.g.1 hret2_14 (fun b hb => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e488] at hb; omega)
    (by
      rw [x4, x3]; simp only [kP]; generalize kM regs m lv = K
      generalize pwN (qOf regs lv) = P at hb2 ⊢; omega) htop
    fun a h1 h2 _ => keep2_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e488] at ho; omega
  have gr : Ground m2 (regs .x10) false := by
    unfold Ground
    have n952 : (regs .x10).toNat ≠ (top + 18446744073709550952#64).toNat := by tn
    have n944 : (regs .x10).toNat ≠ (top + 18446744073709550944#64).toNat := by tn
    rw [keep2_1 _ (Tactic.le_of_toNat (by tn)) (fun ho => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e488] at ho; omega),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat n944),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat n952)]
    exact hret1_20
  have qlive : (M.getMem (top + 18446744073709551416#64)).toNat = 0 ∨
      (M.getMem (top + 18446744073709551408#64)).toNat + 8 * (M.getMem (top + 18446744073709551416#64)).toNat ≤
        (env.next m2).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hv
    obtain ⟨-, -, cc, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq, pe] at hb
    rw [le] at hl
    rcases hb with h0 | ⟨-, hL, -⟩
    · left; omega
    · right; unfold Env.Live at hL; omega
  have wlive : (m2.getMem (top + 18446744073709551504#64)).toNat = 0 ∨
      (m2.getMem (top + 18446744073709551496#64)).toNat + 16 * (m2.getMem (top + 18446744073709551504#64)).toNat ≤
        (env.next m2).toNat := by
    have hb := hret2_20
    have hl := hret2_22
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq, pw] at hb
    rw [lw] at hl
    rcases hb with h0 | ⟨-, hL, -⟩
    · left; omega
    · right; unfold Env.Live at hL; omega
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m2
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m2
  obtain ⟨-, -, -, -, lRM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, -, lRX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 _
  simp only [BitVec.reduceAdd] at l1M l1X l2M l2X lRM lRX
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hq, d5, n5, ?_, ?_, hw, ?_⟩, R4, gr,
    by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact hmu, hq0,
    by rw [← lw, hret2_23]; exact hq0,
    ⟨by rw [l1X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))), ← l1M]; exact hsub.1,
      by rw [l2X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))), ← l2M]; exact hsub.2⟩,
    by
      rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
      rcases hlv with h | h
      · exact .inl h
      · exact .inr (by omega),
    qlive, wlive,
    glen_word hGL (kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))⟩,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))]; exact hW4, hx9,
    by rw [lRX, kw _ (.inr (.inl rfl)), ← lRM]; exact hRl⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    refine ownSlice_mono hOP ?_
    have h1 := hret1_14.1
    have h2 := hret2_14.1
    rw [x1] at h1
    rw [x4, x3] at h2
    omega
  · obtain ⟨-, -, cS, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      F2 _ (by decide) (by decide), MachineState.getMem_setMem_eq, ← cS]
    exact cap_ne_m hv (by omega)

set_option rv_sym.heap true in
/-- **The opening with no abort** (steps 343 to 351): `Transcript::merkle` (`MkW`) of the level's queries against the
    root within `mkN q W`, `W` the leaf words `x9` holds. -/
theorem mk_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 704 + needK ≤ need) (hmk : MkW env p L.merkle.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, N8B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N7B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧ (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 686, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, h18, hq, hRd, hN, hS, hOP, hWS, hT30⟩, hRB, hgr, hF, hmu, hx23, hwq,
    hsub, hlv, hql, hwl, hGL⟩, hW4, hx9, hRl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hOp := base_openings hB hpre hre hnx (by omega)
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hb8 : M.getMem (top + 18446744073709551096#64) = regs .x15 := hN.lv.w.2.2.2.2.2.2.2.2.2.1
  have hrw : InWin env (M.getMem (top + 18446744073709551096#64)) 32 := hb8 ▸ hpre.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  unfold InducedWeightT.SliceN at hq
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hWS (And.intro hT30 (And.intro hRB (And.intro hgr (And.intro hF
    (And.intro hmu (And.intro hwq (And.intro hsub (And.intro hlv (And.intro hGL (And.intro hW4 hRl))))))))))))))))))
  clear hN hRd h26 h22 h27 hS hOP hWS hT30 hRB hgr hF hmu hwq hsub hlv hGL hW4 hRl
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [704] with [hL, hlim] using [hmk]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hWS, hT30, hRB, hgr, hF, hmu, hwq, hsub, hlv, hGL, hW4, hRl⟩ := hX.down
    have hlay := env.layout
  · unfold Transcript.MerkleT.OpeningsT at hOp; exact hOp
  · have hfit := xb_fit hRB.2.2
    simp only [kM] at hfit
    rw [mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv))
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx23)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx9)]
    generalize kQ regs m lv = K at hfit
    generalize mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hfit ⊢
    omega
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have hout : ∀ a, Merkle.Out (updReg (Tactic.rf (R Reg.x0) L.s21.hi (top + 18446744073709550912#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (top + 18446744073709551400#64) (regs Reg.x10)
      (M.getMem (top + 18446744073709551096#64)) (R Reg.x8) (R Reg.x20) (R Reg.x23) (R Reg.x9) (R Reg.x17)
      (regs Reg.x10) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24)
      (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1408#64))
      M a → (top.toNat - 216 ≤ a.toNat ∧ a.toNat + 192 ≤ top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.opening_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call hN hRd hO0 hlim htr hrt hret1_14 hret1_33 hret1_15 (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr h) keep1_1 hT1 hret1_29
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64 ∨ c = 18446744073709551248#64 ∨
      c = 18446744073709551272#64 ∨ c = 18446744073709551200#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact FH _ (by decide) (by decide)
  have h704 : 704 ≤ top.toNat := by omega
  have kx : ∀ c : Word, (c = 18446744073709551496#64 ∨ c = 18446744073709551504#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    intro c hc
    have ec : (top + c).toNat + 104 ≤ top.toNat ∧ top.toNat ≤ (top + c).toNat + 120 := by
      rcases hc with rfl | rfl <;> exact ⟨by tn, by tn⟩
    refine keep1_1 _ (Tactic.le_of_toNat (by tn)) fun h => ?_
    rcases hout _ h with h | h
    · omega
    · unfold InRange at h; omega
  have hmono : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  have hb1 := hret1_32
  rw [mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv))
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx23)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx9)] at hb1
  have R1 := rb_frame (k' := kQ regs m lv) hRB hN.lv.g.1 hret1_14 (fun b hb => by
      rcases hout b hb with h | h
      · omega
      · unfold InRange at h; omega)
    (by
      simp only [kM]; generalize kQ regs m lv = K
      generalize mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hb1 ⊢; omega)
    h704 fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      rcases hout a ho with h | h
      · omega
      · unfold InRange at h; omega
  have gr : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => ?_]
    · exact hgr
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
  obtain ⟨-, -, -, -, l1M⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  obtain ⟨-, -, -, -, l1X⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m1
  obtain ⟨-, -, -, -, l2M⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 M
  obtain ⟨-, -, -, -, l2X⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m1
  obtain ⟨-, -, -, -, lRM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, -, lRX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 _
  simp only [BitVec.reduceAdd] at l1M l1X l2M l2X lRM lRX
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, hq, hRd1, hN1, ?_, ?_, ?_, ?_, hret1_30⟩, R1, gr,
    by rw [kw _ (.inr (.inr (.inr (.inl rfl))))]; exact hF,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact hmu, hx23,
    by rw [kx _ (.inr rfl)]; exact hwq,
    fun hc => ?_,
    ⟨by rw [l1X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))), ← l1M]; exact hsub.1,
      by rw [l2X, kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))), ← l2M]; exact hsub.2⟩,
    by
      rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
      rcases hlv with h | h
      · exact .inl h
      · exact .inr (by omega),
    by
      simp only [Tactic.rf]
      rcases hql with h | h
      · exact .inl h
      · exact .inr (by omega),
    by
      rw [kx _ (.inl rfl), kx _ (.inr rfl)]
      rcases hwl with h | h
      · exact .inl h
      · exact .inr (by omega),
    glen_word hGL (FH _ (by decide) (by decide))⟩,
    by rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))]; exact hW4,
    by rw [lRX, kw _ (.inr (.inl rfl)), ← lRM]; exact hRl⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]
    exact ownSlice_mono hOP hret1_14.1
  · unfold WS at hWS ⊢
    rw [kx _ (.inl rfl), kx _ (.inr rfl)]
    exact hWS
  · rw [FH _ (by decide) (by decide)]; exact hT30
  · obtain ⟨hl, hr⟩ := hret1_31 hc
    rw [e16, e8] at *
    refine ⟨hl.trans hx23, fun j hj => ?_⟩
    rw [hr j (by omega)]
    exact hx9

end Rv64mc.Proof.Whir.VerifyWhirB
