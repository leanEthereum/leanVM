/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidO2

  Above level `0`, the query's lanes in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 418 to 431), the twin of `VerifyWhirB.er_okB`: from `A3F` to `A5F`. `ext_row` (`ErF`) of the
  opened row `ws = words[j]` (its slice at the query's start, kept below `NEXT`) returns a fresh `Vec<E>` of
  `Model.extRowRust ws`, level `lv`'s lanes; the correction's second limb is spilled at `sp + 0x108`, the weight and
  the correction's first limb reloaded.

  ## Main results

  * `evec_of_fresh`, `er_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidO

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (A3B A5B RB kJ loN leafN rb_it glen_it xb_fit LOf FOf)
open Rv64mc.Proof.Whir.VerifyWhirT (QW IT QD it_call it_st row_sw)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A fresh vector of at least one element is a live one.** -/
theorem evec_of_fresh {env : Env} {Y Z : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env Y Z a xs) (h0 : 0 < xs.length) : RingWeight.EVecAt env Z a xs := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have hl := hv.len_le
  simp only [List.length_map] at hl
  refine ⟨ptr, cap, hv, ?_⟩
  rcases hf with h1 | ⟨-, h2⟩
  · omega
  · unfold Env.Live; simp only [Layouts.E.byteSize] at h2 ⊢; omega

set_option rv_sym.heap true in
/-- **`ext_row` with values** (steps 418 to 431) of the opened row `j` into `sp + 0x228`, above level `0`: its
    `2^F` lanes `Model.lanesOfRust lv ws`. -/
theorem er_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need) (her : ErF env p L.extRow.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust}
    {basis : List E → Option E} (hlv : lv ≠ 0)
    (hok : ∀ R X, A5F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A3F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 836, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI⟩, hRB, hg, hVF, hRW, hGL⟩, s, rate,
    rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b, nev, ⟨hQV, hnw, hArr, hRun, hbOf, hHi⟩, s128, s118,
    h24, h21, s110, s108, hnev, se8, h8⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsw := row_sw hD.2.2.2.2.2.2.1 hjw hI.2.2.1
  have hb0 : (env.next X).toNat + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1)) ≤
      env.heapEnd.toNat := xb_fit hRB.2.2
  have hW0 := hRW.2 j hjw
  -- the row `ws` and its slice at `X`
  have hjw' : j < words.length := hnw ▸ hjw
  have hrX := rowsF_it hArr hD.2.2.2.2.2.2.1 hnw hI.2.2.2.1 j hjw'
  unfold Merkle.SliceWordsAt at hrX
  simp only [Layouts.SliceE.ptr, Layouts.SliceE.len, BitVec.add_zero] at hrX
  obtain ⟨hwsX, hlX⟩ := hrX
  have hws0 := hArr j hjw'
  unfold Merkle.SliceWordsAt at hws0
  simp only [Layouts.SliceE.ptr, Layouts.SliceE.len, BitVec.add_zero] at hws0
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hpos : 0 < (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat := by
    rw [hW0]; exact VerifyWhirB.leaf_pos
  have hlen : (words.getD j []).length = (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)).toNat := by
    rw [List.getD_eq_getElem _ _ hjw', hws0.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hws0.1.1; omega)]
  have hsk := hD.2.2.2.2.2.2.1.2 j hjw
  unfold Transcript.MerkleT.SliceKT at hsk
  obtain ⟨hrl, -, -⟩ := hsk.resolve_left (by omega)
  have hes : ∀ (r : Reg → Word) (Y : MachineState), r .x2 = top + 18446744073709550912#64 →
      r .x10 = top + 18446744073709551464#64 → r .x11 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) →
      r .x12 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) →
      (∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b) →
      env.next Y = env.next X → ErS env (words.getD j []) r Y := by
    intro r Y r2 r10 r11 r12 hY hYn
    unfold ErS ExtRow.Pre
    have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
    have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have hnX := hI.2.2.1
    unfold Env.Live at hrl
    simp only [Layouts.K.byteSize] at hrl ⊢
    rw [r2, r10, r11, r12]
    refine ⟨⟨.inr (by rw [e152, e704]; omega), by simp only [Layouts.Vec.byteSize]; omega⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [List.getD_eq_getElem _ _ hjw', hws0.2]
    · rw [List.getD_eq_getElem _ _ hjw']
      refine hws0.1.keep fun b hb => ?_
      unfold InRange at hb
      rw [← List.getD_eq_getElem _ _ hjw', hlen] at hb
      rw [hY b (by omega)]
      exact hI.2.2.2.1 b (by omega)
    · unfold Env.Live; rw [hYn, hlen]; omega
  have hn := her (words.getD j [])
  have hR := And.intro h2 (And.intro h25 h23)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro hRB (And.intro hg (And.intro hVF (And.intro hRW hGL)))))))))))
  have hF := PLift.up (And.intro hQV (And.intro hArr (And.intro hRun (And.intro hbOf (And.intro hHi (And.intro s128
    (And.intro s118 (And.intro h24 (And.intro h21 (And.intro s110 (And.intro s108 (And.intro hnev (And.intro se8
    h8)))))))))))))
  clear hD hI h26 h22 h9 h18 h27 hRB hg hVF hRW hGL hQV hArr hRun hbOf hHi s128 s118 h24 h21 s110 s108 hnev se8 h8
  rv_symT hp stop [990] with [hL, hlim] using [hn]
  · unfold ExtRowB.erBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hW0]
    unfold loN at hb0
    generalize leafN lv (FOf (LOf regs) lv) = W at hb0 ⊢
    generalize kJ regs m lv (j + 1) = K at hb0
    omega
  · exact hes _ _ (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)))
      (Env.next_setMem_stack (by tn))
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, hRB, hg, hVF, hRW, hGL⟩ := hX.down
  obtain ⟨hQV, hArr, hRun, hbOf, hHi, s128, s118, h24, h21, s110, s108, hnev, se8, h8⟩ := hF.down
  have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have hout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R Reg.x0) L.s26.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551464#64) (X0.getMem (wp + BitVec.ofNat 64 (16 * j)))
      (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64)) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17)
      (R Reg.x18) (R Reg.x19) (R Reg.x20) (R Reg.x21) (R Reg.x22) (X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64))
      (R Reg.x24) (X0.getMem (wp + BitVec.ofNat 64 (16 * j))) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29)
      (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1696#64)) (X.setMem (top + 18446744073709551088#64) (R Reg.x8)) a →
      top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e464] at ha
    omega
  have I1 : IT env ret top regs m X0 m1 :=
    it_call (it_st hI hO0 hlim (by decide) (by decide)) hO0 hlim hret1_14 hret1_26 hret1_15
      (fun a ha => .inl (by have := hout a ha; unfold VerifyWhirT.QW; omega)) keep1_1
  have hn1 : (env.next X).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1; rwa [Env.next_setMem_stack (by tn)] at this
  have hb1 := hret1_24
  unfold ExtRowB.erBudget at hb1
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb1
  rw [hW0] at hb1
  have R1 := rb_it (k' := kJ regs m lv (j + 1)) hRB hD hI I1 hn1 (by
    show _ ≤ _ + (loN (leafN lv (FOf (LOf regs) lv)) + kJ regs m lv (j + 1))
    unfold loN
    generalize leafN lv (FOf (LOf regs) lv) = W at hb1 ⊢
    generalize kJ regs m lv (j + 1) = K
    omega)
  have gr : Ground m1 (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by have := hout _ ho; omega,
      VerifyWhirB.get_slot_hi (by decide) (by omega) htr]
    exact hg
  have hl2 : (vecLen m1 (top + 18446744073709551464#64)).toNat = 2 ^ FOf (LOf regs) lv := by
    rw [hret1_22, hW0]
    unfold leafN
    simp only [hlv, ↓reduceIte]
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  -- the frame words the call and the store keep
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551464 →
      c ≠ 18446744073709551088#64 → m1.getMem (top + c) = X.getMem (top + c) := fun c h1 h2 hc => by
    have e := VerifyWhirT.fr_toNat' (top := top) h1 (by omega)
    rw [keep1_1 _ (Tactic.le_of_toNat (by omega)) fun ho => by have := hout _ ho; omega,
      MachineState.getMem_setMem_ne fun he : top + c = top + 18446744073709551088#64 =>
        hc ((BitVec.add_right_inj top).mp he)]
  have hHi1 : HiKept top X0 m1 := hi_trans hHi fun a ha => by
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by have := hout _ ho; omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have hlanes : RingWeight.EVecAt env m1 (top + 18446744073709551464#64)
      (Model.lanesOfRust lv (words.getD j [])) := by
    have hq := hret1_25
    unfold ErQ ExtRow.Post at hq
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
    simp only [Model.lanesOfRust, hlv, ↓reduceIte]
    refine evec_of_fresh hq ?_
    obtain ⟨ptr, cap, hv, -⟩ := hq
    have h1 := hv.len_eq
    have h3 := hv.cap_lt
    have h4 := hv.len_le
    rw [h1, BitVec.toNat_ofNat, List.length_map] at hl2
    simp only [List.length_map] at h4
    rw [Nat.mod_eq_of_lt (by omega)] at hl2
    rw [hl2]; exact Nat.two_pow_pos _
  refine hok _ _ ⟨⟨⟨rfl, rfl, h9, h18, h27, h26, h22, h26, hjw, hjg, hD, I1,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, ?_⟩,
    ⟨R1, gr, hVF, hRW, glen_it hGL hI I1⟩, hl2⟩, words.getD j [], c, b, (qwOf lam qs).getD j 0,
    Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0), qs.getD j 0,
    ⟨s, rate, rest', al, rs, sub, nb, nr, high, op, ov, qs, lam, words, nev, hQV, hnw, hArr, hRun, hbOf, hHi1, rfl,
      rfl, rfl, hnev, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, h24, h24, h21, ?_, ?_, ?_, ?_, hlanes⟩
  · have := hI.2.2.1
    rcases hret1_23 with h | h
    · exact .inl h
    · exact .inr (by omega)
  · rw [kf _ (by decide) (by decide) (by decide)]; exact s128
  · rw [kf _ (by decide) (by decide) (by decide)]; exact s118
  · rw [kf _ (by decide) (by decide) (by decide)]; exact s110
  · rw [kf _ (by decide) (by decide) (by decide)]; exact s108
  · exact s110
  · exact s108
  · exact se8
  · have e088 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := by tn
    rw [keep1_1 _ (Tactic.le_of_toNat (by rw [e704, e088]; omega)) fun ho => by
      have := hout _ ho; rw [e088] at this; omega, MachineState.getMem_setMem_eq]
    exact h8

-- `fr_okB`'s run (two calls, two exits) with the values' moves and the batched value's limbs.
set_option maxHeartbeats 590000 in
set_option rv_sym.heap true in
/-- **The query's end with values** (steps 495 to 515): `fold_row` of the lanes to `folded`, the correction added,
    `E::mul` by the weight, the product added to `b`: the first `j + 1` queries batched; the back edge to query
    `j + 1`'s head, or past the loop with every query batched. -/
theorem fr_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needM : Nat} (hnF : 704 + needF ≤ need) (hnM : 704 + needM ≤ need)
    (hfr : FrF env p L.foldRow.idx needF) (hmu : RingCoefficientsB.MulW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust}
    {basis : List E → Option E}
    (hqe : ∀ R X, QEF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1036, ret, top⟩ :: rest, R, X⟩)
    (hnx : ∀ R X, QHF env ret top regs m fp N0 lv (j + 1) nw wp G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 748, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A5F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨h2, h19, h9, h18, h27, h26, h22, h12, hjw, hjg, hD, hI, hV, hF⟩, ⟨hRB, hg, hVF, hRW, hGL⟩,
    hlen⟩, ws, c, b, w, cr, q, ⟨s, rate, rest', al, rs, sub, nb, nr, high, op, ov, qs, lam, words, nev, hQV, hnw,
    hArr, hRun, hbOf, hHi, hws, hq, hw, hnev, hcr⟩, ⟨s128, s118, s110, s108⟩, h24, h25, h11, h8, h20, h21, sb0,
    hlanes⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  -- the values at `X`, the rounds, the lanes, `folded`
  have hQX := qvF_it hQV hD hVF hI hHi hpre hre (by omega) h16
  have hP := PLift.up hpre
  clear hpre
  obtain ⟨-, pR, lR⟩ := VerifyWhirT.it_hdr hI (c := 18446744073709551344#64) (by decide) (by decide)
    (fun k hk => by unfold QW; simp only [BitVec.toNat_ofNat]; omega)
  have hrsX := hQX.1.1.2.2.1
  have hRA : FoldRow.RoundsAt X (vecPtr X0 (top + 18446744073709551344#64)) rs := pR ▸ roundsAt_of hrsX
  have hrl : rs.length = FOf (LOf regs) lv := by
    rw [← hrsX.1, lR]; exact hVF.2.2.2.2.2.2.2.2.2.1
  have hll : (Model.lanesOfRust lv ws).length = 2 ^ FOf (LOf regs) lv := by
    obtain ⟨_, _, hv, -⟩ := id hlanes
    have h1 := hv.len_eq
    have h3 := hv.cap_lt
    have h4 := hv.len_le
    rw [h1, BitVec.toNat_ofNat, List.length_map] at hlen
    simp only [List.length_map] at h4
    rwa [Nat.mod_eq_of_lt (by omega)] at hlen
  obtain ⟨folded, hfold⟩ : ∃ folded, Model.foldRowRust (Model.lanesOfRust lv ws) (BF64.ofBitVec q) rs =
      some folded := ⟨_, Model.foldRowRust_eq (by rw [hll, hrl])⟩
  have hjq : j < qs.length := by
    have := hQV.2.2.2.2.2.1.1
    rw [← this]; exact hD.1
  have hjw' : j < words.length := hnw ▸ hjw
  have hb' := bOf_succ hbOf hjq hjw' hnev (by rw [hws, ← hq]; exact hfold)
  rw [← hw, ← hcr] at hb'
  have hF4 := (VerifyWhirB.folds_le (LOf regs) lv (VerifyWhirB.xl_get hRB.1).2.2.1).1
  have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have hfs : ∀ r : Reg → Word, r .x2 = top + 18446744073709550912#64 → r .x10 = top + 18446744073709551464#64 →
      r .x12 = vecPtr X0 (top + 18446744073709551344#64) → r .x13 = vecLen X0 (top + 18446744073709551344#64) →
      FrS env (Model.lanesOfRust lv ws) rs r X := by
    intro r r2 r10 r12 r13
    unfold FrS FoldRow.PreR FoldRow.Pre
    rw [r2, r10, r12, r13]
    obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hD.2.2.2.2.2.2.2.1.lv.rV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
    have hl0 : (vecLen X0 (top + 18446744073709551344#64)).toNat = rs.length := by rw [← lR]; exact hrsX.1
    have hrb : (vecPtr X0 (top + 18446744073709551344#64)).toNat + 32 * rs.length ≤ (env.next X0).toNat := by
      rcases hb with h0 | ⟨-, hb, -⟩
      · omega
      · unfold Env.Live at hb; have := Nat.mul_le_mul_left 32 hl; omega
    have hnX := hI.2.2.1
    have hlp : (env.next X0).toNat ≤ (vecPtr X (top + 18446744073709551464#64)).toNat := by
      rcases hF with h0 | h0
      · have hl' := hV.2.2
        rw [h0, hlen] at hl'
        have := Nat.two_pow_pos (FOf (LOf regs) lv)
        exact absurd hl' (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)
      · exact h0
    refine ⟨⟨⟨.inr (by rw [e152, e704]; omega), by simp only [Layouts.Vec.byteSize]; omega⟩, hlanes,
      BitVec.eq_of_toNat_eq (by rw [hl0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), hRA,
      by unfold Env.Live; simp only [Layouts.FoldRound.byteSize]; omega⟩,
      ⟨by rw [e152, e704]; omega, by simp only [Layouts.Vec.byteSize]; omega⟩, .inr ?_⟩
    simp only [Layouts.FoldRound.byteSize]; omega
  have hn := hfr (Model.lanesOfRust lv ws) rs
  have hrs := VerifyWhirT.sl_of_vecT (by omega) hD.2.2.2.2.2.2.2.1.lv.rV (le_trans hI.2.2.1 hnM)
  have hlr : (vecLen X (top + 18446744073709551464#64)).toNat = 2 ^ (vecLen X0 (top + 18446744073709551344#64)).toNat
    := by rw [hlen, hVF.2.2.2.2.2.2.2.2.2.1]
  have hpl : (vecLen X0 (top + 18446744073709551344#64)).toNat = 0 ∨
      Runtime.WinB.Placed env X (vecPtr X0 (top + 18446744073709551344#64))
        (32 * (vecLen X0 (top + 18446744073709551344#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hD.2.2.2.2.2.2.2.1.lv.rV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
    have := hI.2.2.1
    rcases hb with hb | ⟨-, hb, -⟩
    · left; rw [hb] at hl; omega
    · right; left; unfold Env.Live at hb; omega
  have hR := And.intro h2 (And.intro h19 (And.intro h9 (And.intro h18 (And.intro h27 (And.intro h22 h12)))))
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro hF (And.intro hRB (And.intro hg
    (And.intro hVF (And.intro hRW hGL))))))))
  have hFv := PLift.up (And.intro hQV (And.intro hArr (And.intro hRun (And.intro hbOf (And.intro hHi
    (And.intro s128 (And.intro s118 (And.intro h24 (And.intro h25 (And.intro h11 (And.intro h8 (And.intro h20
    (And.intro h21 (And.intro sb0 (And.intro hQX (And.intro hfold hb'))))))))))))))))
  clear hD hI h26 hF hRB hg hVF hRW hGL hQV hArr hRun hbOf hHi s128 s118 h24 h25 h11 h8 h20 h21 sb0 hQX hfold hb'
    hlanes hRA hrsX
  rv_symT hp stop [748, 1036] with [hL, hlim] using [hn, hmu]
  all_goals try
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    first | exact hV.2.2 | exact hrs | exact hlr | exact hpl
  all_goals try (refine hfs _ ?_ ?_ ?_ ?_ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
  all_goals
    obtain ⟨hD, hI, h26, hF, hRB, hg, hVF, hRW, hGL⟩ := hX.down
    obtain ⟨hQV, hArr, hRun, hbOf, hHi, s128, s118, h24, h25, h11, h8, h20, h21, sb0, hQX, hfold, hb'⟩ := hFv.down
    have hlay := env.layout
    have I1 := it_call hI hO0 hlim hret1_14 hret1_18 hret1_15 (fun a ha => .inr (VerifyWhirT.row_out hV hF (by
      simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.E.byteSize] using ha))) keep1_1
    have I2 := it_call I1 hO0 hlim hret2_14 hret2_19 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hD2 := VerifyWhirT.qd_keep hD I2
    have hn2 : (env.next X).toNat ≤ (env.next m2).toNat := le_trans hret1_14.1 hret2_14.1
    have R2 := rb_it (k' := kJ regs m lv (j + 1)) hRB hD hI I2 hn2 (by omega)
    have hnX := hI.2.2.1
    have hnm1 := hret1_14.2.1
    have hHi2 : HiKept top X0 m2 := hi_trans hHi fun a ha => by
      rw [keep2_1 _ (Tactic.le_of_toNat (by tn)), keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by
        have := VerifyWhirT.row_out hV hF (by
          simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.E.byteSize] using ho)
        omega]
    have gr : Ground m2 (regs .x10) false := by
      unfold Ground at hg ⊢
      rw [hHi2 _ htr, ← hHi _ htr]
      exact hg
    have hVF2 := VerifyWhirB.vf_it hVF I2
    have hQ2 := qvF_it hQV hD hVF I2 hHi2 hP.down hre (by omega) h16
    have hA2 := rowsF_it hArr hD.2.2.2.2.2.2.1 hnw I2.2.2.2.1
    have hR2 := runF_it hRun I2.1 hP.down hre I2.2.1 ⟨I2.2.2.1, I2.2.2.2.1⟩ hHi2
    have hfv := hret1_17
    unfold FrQ FoldRow.Post at hfv
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hfv
    rw [h11] at hfv
    obtain ⟨f1, f2⟩ := hfv folded hfold
    have e088 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := by tn
    have s0b : m1.getMem (top + 18446744073709551088#64) = (Model.limbs cr).2 := by
      rw [keep1_1 _ (Tactic.le_of_toNat (by rw [e704, e088]; omega)) fun ho => by
        have := VerifyWhirT.row_out hV hF (by
          simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.E.byteSize] using ho)
        omega]
      exact sb0
    have s1x : m1.getMem (top + 18446744073709551208#64) = (Model.limbs b).1 := by
      rw [keep1_1 _ (Tactic.le_of_toNat (by rw [e704]; tn)) fun ho => by
        have := VerifyWhirT.row_out hV hF (by
          simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.E.byteSize] using ho)
        have : (top + 18446744073709551208#64).toNat = top.toNat - 408 := by tn
        omega]
      exact s128
    have s2x : m1.getMem (top + 18446744073709551192#64) = (Model.limbs b).2 := by
      rw [keep1_1 _ (Tactic.le_of_toNat (by rw [e704]; tn)) fun ho => by
        have := VerifyWhirT.row_out hV hF (by
          simpa only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
            Layouts.E.byteSize] using ho)
        have : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
        omega]
      exact s118
    have v13 : (Model.eMul (R .x8, R .x20) (r1 .x10 ^^^ R .x21,
        r1 .x11 ^^^ m1.getMem (top + 18446744073709551088#64))).1 ^^^ m1.getMem (top + 18446744073709551208#64) =
        (Model.limbs (b + w * (folded + cr))).1 := by
      rw [h8, h20, h21, f1, f2, s0b, s1x, xor_fst, xor_snd, Prod.mk.eta, Model.eMul_eq, xor_fst, add_comm]
    have v21 : (Model.eMul (R .x8, R .x20) (r1 .x10 ^^^ R .x21,
        r1 .x11 ^^^ m1.getMem (top + 18446744073709551088#64))).2 ^^^ m1.getMem (top + 18446744073709551192#64) =
        (Model.limbs (b + w * (folded + cr))).2 := by
      rw [h8, h20, h21, f1, f2, s0b, s2x, xor_fst, xor_snd, Prod.mk.eta, Model.eMul_eq, xor_snd, add_comm]
  · obtain ⟨d1, d2, d3, d4, d5, d6, hK, hQ⟩ := hD2
    obtain ⟨-, pR, lR⟩ := VerifyWhirT.it_hdr I2 (c := 18446744073709551344#64) (by decide) (by decide)
      (fun k hk => by unfold QW; simp only [BitVec.toNat_ofNat]; omega)
    have k936 := I2.2.2.2.2 18446744073709550936#64 (by decide) (by decide)
    have k1496 := I2.2.2.2.2 18446744073709551496#64 (by decide) (by decide)
    have k1008 := I1.2.2.2.2 18446744073709551008#64 (by decide) (by decide)
    have k928 := I2.2.2.2.2 18446744073709550928#64 (by decide) (by decide)
    have k1504 := I2.2.2.2.2 18446744073709551504#64 (by decide) (by decide)
    have hne : j + 1 ≠ (m2.getMem (top + 18446744073709550928#64)).toNat := fun he => hc (by
      rw [k1008, hD.2.2.2.1, ← k928, ← he, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, VerifyWhirT.add_step])
    refine hnx _ _ ⟨⟨⟨rfl, rfl, by rw [pR]; exact h26, lR.symm, ?_, ?_, ?_, by omega, by omega,
      by rw [k1504]; omega, d4, d5, d6, hK, hQ⟩, R2, gr, hVF2, VerifyWhirB.rows_it hRW hD.2.2.2.2.2.2.1 I2,
      glen_it hGL hI I2⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b + w * (folded + cr),
      hQ2, h25, hnw, hA2, hR2, hb', ?_, ?_⟩
    · rw [k936, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, VerifyWhirT.add_step]; rfl
    · rw [← VerifyWhirT.add_step]; rfl
    · rw [k1496, ← VerifyWhirT.add_step]; rfl
    · exact v13
    · exact v21
  · have hq1 : j + 1 = qs.length := by
      have hql := hQV.2.2.2.2.2.1
      obtain ⟨hql1, -, -, -, hqlv, -⟩ := hql
      have k1008 := I1.2.2.2.2 18446744073709551008#64 (by decide) (by decide)
      rw [k1008, hD.2.2.2.1, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, VerifyWhirT.add_step] at hc
      have hc' := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp hc)
      unfold Env.Live at hqlv
      have := (env.next X0).isLt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, hql1, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hc'
      omega
    have hwq : words.length = qs.length := by
      rw [← hnw, hRW.1, ← hVF.2.2.2.1, hQV.2.2.2.2.2.1.1]
    have hbat : Model.batchedRust sub (LOf regs - al.length) (Model.lanesOfRust lv) rs high qs words
        (qwOf lam qs) = some (b + w * (folded + cr)) := by
      rw [batchedRust_eq_take]
      have : ((qs.zip words).zip (qwOf lam qs)).length = j + 1 := by
        rw [List.length_zip, List.length_zip, qwOf_length, hwq]; omega
      rw [this]; exact hb'
    obtain ⟨tk, hG, hT⟩ := hR2
    exact hqe _ _ ⟨⟨⟨rfl, rfl, hD2.2.2.2.2.2.2.2⟩, VerifyWhirB.rb_mono R2 (Nat.le_add_left _ _), gr, hVF2,
      glen_it hGL hI I2⟩, s, rate, rest', c, al, rs, sub, nb, nr, op, ov, qs, lam, b + w * (folded + cr), hQ2.1, h25,
      hQ2.2.2.1, hQ2.2.2.2.2.1, hQ2.2.2.2.2.2.1, hQ2.2.2.2.2.2.2.1, hQ2.2.2.2.2.2.2.2, v13, v21,
      tk, by rw [hG]; unfold mW; simp only [hbat]; rfl, hT⟩

end Rv64mc.Proof.Whir.VerifyWhirW
