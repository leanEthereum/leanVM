/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidI2

  The query's basis in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template steps 391 to
  417), the twins of `VerifyWhirB.at_okB`, `ne_okB` and `bm_okB`: from `B0F` to `A1F` (`Subspace::at` of the level's
  subspace at the query's word, `AtF`, the point `whatOf sub qs j` in `sp + 0x210`), to `A2F` (`novel_eval(high,
  what)`, `NeF`, which returns `nev` on `F ≤ 2^(mu + 1)` coefficients, `Model.novelEvalRust_eq`), to `MidDefs.A3F`
  (the two `base_mul`s, `BmW`, of `nev`'s limbs and `what[mu]`: the correction `Model.mulKE nev what[mu]`).

  The level's values stay stated at the query's start `X0`; a call keeps the words at or above `top` (`HiKept`), the
  query's locals in its caller's frame (`QLF`) and the point's buffer below its entry's `NEXT`. The subspace and
  `high` are read at the calls through `IT` (their frame words are outside `QW`, their buffers below `X0`'s `NEXT`).

  ## Main results

  * `atS_of`, `neS_of`, `qx_of_it`, `sub_it`, `not_out`, `pt_get`, `hi_get`, `wmu_get`, `limbs_mulKE`
  * `at_okF`, `ne_okF`, `bm_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidI

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (B0B A1B A2B A3B VF RowsW muOf qOf LOf FOf AtW NeW BmW kJ kA kL GLen
  rb_mono rb_fst rb_st1 get_ne glen_eq glen_qi get_slot_hi saN_eq neN_eq xb_fit xl_get folds_le fold_sum kJ_succ
  rb_frame saN neN loN leafN)
open Rv64mc.Proof.Whir.VerifyWhirT (QW IT QD NM HS qd_keep it_st it_call it_refl fr_toNat' win8 vecT_of3 shl_m
  sl_of_vecT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq])

theorem atS_of {env : Env} {s : Model.SubspaceRust} {regs : Reg → Word} {m : MachineState}
    (h1 : env.Owned m (regs .x2) (regs .x10) Layouts.Vec.byteSize) (h2 : Subspace.SubspaceAt env m (regs .x11) s) :
    AtS env s regs m := by
  unfold AtS; exact ⟨h1, h2⟩

theorem neS_of {env : Env} {cs : List E} {what : List K} {regs : Reg → Word} {m : MachineState}
    (h : Subspace.EvalPre env cs what regs m) : NeS env cs what regs m := by
  unfold NeS; exact h

/-- **`IT`'s frame words kept outside `QX`.** -/
theorem qx_of_it {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState}
    (h : IT env ret top regs m X0 X) :
    ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QX (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = X0.getMem (top + c) :=
  fun c h1 h2 => h.2.2.2.2 c h1 fun hq => h2 (Or.inl hq)

/-- **The subspace at `sp + 0x140` kept** through an iteration. -/
theorem sub_it {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState} {sub : Model.SubspaceRust}
    (hs : Subspace.SubspaceAt env X0 (top + 18446744073709551232#64) sub) (h : IT env ret top regs m X0 X)
    (ht : 704 ≤ top.toNat) : Subspace.SubspaceAt env X (top + 18446744073709551232#64) sub := by
  have g : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat → ¬ QX (a.toNat + 704 - top.toNat) →
      X.getMem a = X0.getMem a := fun a h1 h2 hp => fr_get ht (qx_of_it h) h1 h2 hp
  have hH : HeapKept env X0 X := ⟨h.2.2.1, h.2.2.2.1⟩
  have e1232 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have e1256 : (top + 18446744073709551232#64 + BitVec.ofNat 64 Layouts.Subspace.inverses).toNat =
      top.toNat - 360 := by
    simp only [Layouts.Subspace.inverses, BitVec.add_assoc, BitVec.reduceAdd]; tn
  unfold Subspace.SubspaceAt at hs ⊢
  have e0 : top + 18446744073709551232#64 + BitVec.ofNat 64 Layouts.Subspace.roots =
      top + 18446744073709551232#64 := BitVec.add_zero _
  rw [e0] at hs ⊢
  exact ⟨wvec_keep g hH hs.1 ht e1232 (by decide) (by decide) (qx_sub 384 (by decide) (by decide)),
    wvec_keep g hH hs.2 ht e1256 (by decide) (by decide) (qx_sub 360 (by decide) (by decide))⟩

/-- A word outside the slot `sp + 0x210`. -/
theorem not_out {top a : Word} (ht : 704 ≤ top.toNat)
    (h : a.toNat + 177 ≤ top.toNat ∨ top.toNat - 152 ≤ a.toNat) :
    ¬ InRange (top + 18446744073709551440#64) Layouts.Vec.byteSize a := by
  have e : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  unfold InRange; rw [e]; simp only [Layouts.Vec.byteSize]; omega

set_option rv_sym.heap true in
/-- **`Subspace::at` with values** (steps 391, 392) into `sp + 0x210`: `at_okB` with the point `whatOf sub qs j`,
    the subspace read through `IT`, the query's word in `x12`. -/
theorem at_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 704 + needA ≤ need) (hat : AtF env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, A1F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 786, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, B0F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 782, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨h2, h9, h18, h27, h25, h23, h10, h11, h26, h22, hjw, hjg, hD, hI⟩, hRB, hgr, hVF, hRW, hgl⟩, s, rate,
    rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b, hQI, hQL, hx12⟩
  obtain ⟨-, -, -, -, -, -, -, hN, -⟩ := qd_keep hD hI
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hs1 := hN.s1
  have hs2 : VecT env X (top + 18446744073709551232#64 + 24#64) 8 := by rw [BitVec.add_assoc]; exact hN.s2
  have hG := hN.lv.g.1
  clear hN
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
  -- the subspace's roots and inverses, `mu + 1` each, read at the query's start
  obtain ⟨-, -, -, -, -, -, -, v1, v2, -⟩ := id hVF
  obtain ⟨-, -, -, -, l1⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X0
  obtain ⟨-, -, -, -, l2⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X0
  simp only [BitVec.reduceAdd] at l1 l2
  rw [l1] at v1
  rw [l2] at v2
  have hr1 : (X.getMem (top + 18446744073709551248#64)).toNat = muOf regs lv + 1 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]; exact v1
  have hr2 : (X.getMem (top + 18446744073709551272#64)).toNat = muOf regs lv + 1 := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]; exact v2
  have hq : j < qOf regs lv := hRW.1 ▸ hjw
  have hk := kJ_succ (m := m) hq
  have hfit : (env.next X).toNat + saN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    rw [hk] at hb
    generalize kA regs m lv j = P at hb
    generalize saN (muOf regs lv) = S at hb ⊢
    omega
  -- the subspace at the call
  have hsub := sub_it hQI.1.1.2.1.2 hI h704
  have hR := And.intro h2 (And.intro h10 h11)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro hRB (And.intro hgr
    (And.intro hVF (And.intro hRW hgl))))))))
  have hVv := PLift.up (And.intro hQI (And.intro hQL hx12))
  clear hD hI h26 h22 hRB hgr hVF hRW hgl hQI hQL hx12
  have hat' := hat sub
  rv_symT hp stop [786] with [hL, hlim] using [hat']
  all_goals
    obtain ⟨hD, hI, h26, h22, hRB, hgr, hVF, hRW, hgl⟩ := hX.down
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hs1.2.2
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hs2.2.2
  · rw [saN_eq (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)]
    exact hfit
  · have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
    refine atS_of ?_ ?_ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · refine ⟨.inr (by rw [e912, e440]; omega), by rw [e440]; simp only [Layouts.Vec.byteSize]; omega⟩
    · exact hsub
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have hb1 := hret1_24
  rw [saN_eq (by
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)] at hb1
  have R1 := rb_frame (k' := kA regs m lv j) hRB hG hret1_14 (fun b hb => by
      simp only [SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e440] at hb; omega)
    (by
      rw [hk]; generalize kA regs m lv j = P
      generalize saN (muOf regs lv) = S at hb1 ⊢; omega) h704
    fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e440] at ho; omega
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => by
      simp only [SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Vec.byteSize, e440] at ho; omega]
    exact hgr
  have hl1 : (vecLen m1 (top + 18446744073709551440#64)).toNat = muOf regs lv + 1 := by
    rw [hret1_22]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rw [hr1, hr2, Nat.min_self]
  -- the point, and the values through the call
  obtain ⟨hQI, hQL, hx12⟩ := hVv.down
  have hq1 := hret1_25
  unfold AtQ Subspace.AtPost at hq1
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq1
  rw [hx12] at hq1
  obtain ⟨ptr, cap, hv, -⟩ := hq1
  have kw : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat + 177 ≤ top.toNat ∨ top.toNat - 152 ≤ a.toNat →
      m1.getMem a = X.getMem a := fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by rw [e912]; exact h1))
    fun ho => not_out h704 h2 (by
      simpa only [SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] using ho)
  refine hok _ _ ⟨⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD,
    it_call hI hO0 hlim hret1_14 hret1_26 hret1_15 (fun a ha => .inl ?_) keep1_1,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, ?_⟩, ⟨R1, gr1, hVF, hRW, ?_⟩, hl1⟩, s, rate,
    rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b,
    ⟨⟨hQI.1.1, hQI.1.2.1, hQI.1.2.2.1, hQI.1.2.2.2.1, hQI.1.2.2.2.2.1, ?hi⟩, hQI.2⟩,
    ⟨?l1, ?l2, hQL.2.2.1, hQL.2.2.2.1, ?l5, ?l6⟩, ptr, cap, hv⟩
  case hi => exact fun a ha => (kw a (by omega) (.inr (by omega))).trans (hQI.1.2.2.2.2.2 a ha)
  case l1 => exact (kw _ (by tn) (.inl (by tn))).trans hQL.1
  case l2 => exact (kw _ (by tn) (.inl (by tn))).trans hQL.2.1
  case l5 => exact (kw _ (by tn) (.inl (by tn))).trans hQL.2.2.2.2.1
  case l6 => exact (kw _ (by tn) (.inl (by tn))).trans hQL.2.2.2.2.2
  · simp only [SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e440] at ha
    unfold QW; omega
  · have := hI.2.2.1
    rcases hret1_23 with h | h
    · exact .inl h
    · exact .inr (by omega)
  · have e336 : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by tn
    refine glen_eq hgl (keep1_1 _ (Tactic.le_of_toNat (by rw [e336]; tn)) fun ho => ?_)
    simp only [SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e440, e336] at ho; omega

/-- **The point at `sp + 0x210`**: its pointer and length words, its words, live unless none. -/
theorem pt_get {env : Env} {X : MachineState} {top ptr : Word} {cap : Nat} {ws : List Word}
    (hv : VecAt WordsAt X (top + 18446744073709551440#64) ptr cap ws)
    (hV : VecT env X (top + 18446744073709551440#64) 8) (hpos : 0 < ws.length) :
    X.getMem (top + 18446744073709551448#64) = ptr ∧
      X.getMem (top + 18446744073709551456#64) = BitVec.ofNat 64 ws.length ∧ WordsAt X ptr ws ∧
      env.Live X ptr (8 * ws.length) := by
  obtain ⟨-, -, -, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pX lX
  refine ⟨pX.symm.trans hv.ptr_eq, lX.symm.trans hv.len_eq, hv.elems, ?_⟩
  have hw := hv.elems.1
  have hle := hv.len_le
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hv.ptr_eq,
    hv.cap_eq] at hb
  rw [hv.len_eq, hv.cap_eq] at hl
  have hc := hv.cap_lt
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hl
  rcases hb with hb | ⟨-, hb, -⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    omega
  · unfold Env.Live at hb ⊢
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hb
    have := Nat.mul_le_mul_left 8 hle
    omega

/-- **`high` at its call**: its length and elements through an iteration, live. -/
theorem hi_get {env : Env} {ret top : Word} {regs : Reg → Word} {m X0 X : MachineState} {high : List E}
    (hH : HighF X0 top high) (hl : (X0.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
      (X0.getMem (top + 18446744073709551072#64)).toNat + 16 * (X0.getMem (top + 18446744073709551064#64)).toNat ≤
        (env.next X0).toNat) (hne : high ≠ []) (hI : IT env ret top regs m X0 X) :
    X.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 high.length ∧
      EListAt X (X.getMem (top + 18446744073709551072#64)) (high.map Model.limbs) ∧
      env.Live X (X.getMem (top + 18446744073709551072#64)) (Layouts.E.byteSize * high.length) := by
  obtain ⟨hn, he⟩ := hH
  rw [hI.2.2.2.2 18446744073709551064#64 (by decide) (by decide),
    hI.2.2.2.2 18446744073709551072#64 (by decide) (by decide)]
  have hpos : 0 < high.length := List.length_pos_of_ne_nil hne
  have hlv : env.Live X0 (X0.getMem (top + 18446744073709551072#64)) (Layouts.E.byteSize * high.length) := by
    unfold Env.Live; simp only [Layouts.E.byteSize]; omega
  have hH : HeapKept env X0 X := ⟨hI.2.2.1, hI.2.2.2.1⟩
  refine ⟨BitVec.eq_of_toNat_eq (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]), he.keep (hH.keeps ?_),
    hH.live hlv⟩
  simpa using hlv

set_option rv_sym.heap true in
/-- **`novel_eval` with values** (steps 393 to 400) of `high` at the point: `ne_okB` with its value `nev`, which it
    returns on `F ≤ 2^(mu + 1)` coefficients. -/
theorem ne_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need) (hne : NeF env p L.novelEval.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, A2F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A1F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 786, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, hI, hV, hV2⟩, ⟨hRB, hgr, hVF, hRW, hgl⟩,
    hlen⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b, hQI, hQL, ptr, cap, hpt⟩
  obtain ⟨-, -, -, -, -, -, -, hN, hS, -⟩ := qd_keep hD hI
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsl := sl_of_vecT (by omega) hV hnM
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pV lV
  rw [pV, lV] at hsl
  unfold HS at hS
  have hG := hN.lv.g.1
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
  have hR := h2
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have kX : ∀ c : Word, 18446744073709550912 ≤ c.toNat → ¬ QW (c.toNat - 18446744073709550912) →
      X.getMem (top + c) = X0.getMem (top + c) := hI.2.2.2.2
  obtain ⟨vF, vH, -, -, -, -, -, -, -, -⟩ := id hVF
  have k64 := kX 18446744073709551064#64 (by decide) (by decide)
  have k72 := kX 18446744073709551072#64 (by decide) (by decide)
  have fF : (X.getMem (top + 18446744073709551064#64)).toNat = FOf (LOf regs) lv := by rw [k64]; exact vF
  have hhP : (X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨ Runtime.WinB.Placed env X
      (X.getMem (top + 18446744073709551072#64)) (16 * (X.getMem (top + 18446744073709551064#64)).toNat) := by
    rw [k64, k72]
    rcases vH with h | h
    · exact .inl h
    · exact .inr (.inl (by have := hI.2.2.1; omega))
  have fW : (X.getMem (top + 18446744073709551456#64)).toNat = muOf regs lv + 1 := by rw [← lV]; exact hlen
  have hwP : (X.getMem (top + 18446744073709551456#64)).toNat = 0 ∨ Runtime.WinB.Placed env X
      (X.getMem (top + 18446744073709551448#64)) (8 * (X.getMem (top + 18446744073709551456#64)).toNat) := by
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := id hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rw [← pV, ← lV]
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (by omega)
    · refine .inr (.inl ?_)
      unfold Env.Live at hb
      have := Nat.mul_le_mul_left 8 hl
      omega
  have hQ := hN.lv.w.2.2.2.2.2.2.2.1
  have hlvl := (xl_get hRB.1).2.2.1
  have h6 := (folds_le _ _ hlvl).2
  have h4 := (folds_le _ _ hlvl).1
  have hfs := fold_sum hlvl (DeriveConfigW.adm hQ).1
  have hpow : FOf (LOf regs) lv ≤ 2 ^ (muOf regs lv + 1) := by
    have h8 : 2 ^ 3 ≤ 2 ^ (muOf regs lv + 1) := Nat.pow_le_pow_right (by decide)
      (show 3 ≤ muOf regs lv + 1 by unfold muOf; omega)
    rw [show 2 ^ 3 = 8 from rfl] at h8
    omega
  have hfitN : (env.next X).toNat + neN (FOf (LOf regs) lv) (muOf regs lv + 1) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    unfold kA at hb
    generalize kJ regs m lv (j + 1) = K at hb
    generalize loN (leafN lv (FOf (LOf regs) lv)) = W at hb
    generalize neN (FOf (LOf regs) lv) (muOf regs lv + 1) = S at hb ⊢
    omega
  -- `novel_eval`'s arguments and its value
  have hHl : high.length = FOf (LOf regs) lv := by rw [← hQI.1.1.2.2.2.1.1, ← vF]
  have hwl : (whatOf sub qs j).length = muOf regs lv + 1 := by
    have e := hpt.len_eq
    have := congrArg BitVec.toNat e
    rw [hlen, BitVec.toNat_ofNat] at this
    simp only [kWords, List.length_map] at this ⊢
    have hw := hpt.elems.1; simp only [kWords, List.length_map] at hw
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨pP, pL, pW, pLv⟩ := pt_get hpt hV (by simp only [kWords, List.length_map]; omega)
  have hev := Model.novelEvalRust_eq (coefficients := high) (what := whatOf sub qs j) (by rw [hHl, hwl]; exact hpow)
  have hhi := hi_get hQI.1.1.2.2.2.1 vH (List.ne_nil_of_length_pos (by rw [hHl]; omega)) hI
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro hRB (And.intro hgr (And.intro hVF
    (And.intro hRW (And.intro hlen hgl))))))))))))))
  have hVv := PLift.up (And.intro hQI (And.intro hQL (And.intro hpt (And.intro hev (And.intro hhi
    (And.intro pP (And.intro pL (And.intro pW pLv))))))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 hRB hgr hVF hRW hlen hgl hQI hQL hpt hev hhi pP pL pW pLv
  have hne' := hne high (whatOf sub qs j)
  rv_symT hp stop [802] with [hL, hlim] using [hne']
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, hRB, hgr, hVF, hRW, hlen, hgl⟩ := hX.down
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [fF, fW]; exact hpow
  · rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fF)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fW)]
    exact hfitN
  · obtain ⟨-, -, -, -, hhi, pP, pL, pW, pLv⟩ := hVv.down
    refine neS_of ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · rw [List.length_map]; exact hhi.1
    · exact hhi.2.1
    · exact hhi.2.2
    · exact pL
    · rw [pP]; exact pW
    · rw [pP]; simpa [kWords] using pLv
  obtain ⟨hQI, hQL, hpt, hev, -, -, -, -, pLv⟩ := hVv.down
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have e440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m1.getMem (top + c) = X.getMem (top + c) := fun c hc =>
    keep1_1 _ (Tactic.le_of_toNat (by have := fr_toNat' (top := top) hc (by omega); omega))
  have hb1 := hret1_16
  rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fF)
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fW)] at hb1
  have R1 := rb_frame (k' := kL regs m lv j) hRB hG hret1_14 (fun _ h => h.elim)
    (by
      unfold kL kA
      generalize kJ regs m lv (j + 1) = K
      generalize loN (leafN lv (FOf (LOf regs) lv)) = W
      generalize neN (FOf (LOf regs) lv) (muOf regs lv + 1) = S at hb1 ⊢
      omega) h704
    fun a h1 h2 _ => keep1_1 a (Tactic.le_of_toNat (by tn))
  have gr1 : Ground m1 (regs .x10) false := by
    unfold Ground at hgr ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn))]
    exact hgr
  obtain ⟨-, -, -, -, lV1⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 m1
  simp only [BitVec.reduceAdd] at lV1
  have hl1 : (vecLen m1 (top + 18446744073709551440#64)).toNat = muOf regs lv + 1 := by
    rw [lV1, kf _ (by decide)]; exact fW
  -- `novel_eval`'s value, the point and the locals through the call
  have hq2 := hret1_17
  unfold NeQ Subspace.EvalPost at hq2
  obtain ⟨r10, r11⟩ := hq2 _ hev
  have hH1 : HeapKept env X m1 := HeapKept.of_frame hret1_14 hnM fun _ h => h.elim
  have hpt1 : VecAt WordsAt m1 (top + 18446744073709551440#64) ptr cap (kWords (whatOf sub qs j)) :=
    hpt.keep (by rw [e440]; simp only [Layouts.Vec.byteSize]; omega)
      (fun b hb => keep1_1 b (Tactic.le_of_toNat (by unfold InRange at hb; rw [e440] at hb; rw [e912]; omega)))
      fun he => he.keep (hH1.keeps pLv)
  refine hok _ _ ⟨⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, (kf _ (by decide)).symm, (kf _ (by decide)).symm, hjw,
    hjg, hD, it_call hI hO0 hlim hret1_14 hret1_18 hret1_15 (fun _ h => h.elim) (fun a ha _ => keep1_1 a ha),
    vecT_of3 hV hret1_14.1 (kf _ (by decide)) (kf _ (by decide)) (kf _ (by decide))⟩,
    ⟨R1, gr1, hVF, hRW, glen_eq hgl (kf _ (by decide))⟩, hl1⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov,
    qs, lam, words, b, _, ⟨⟨hQI.1.1, hQI.1.2.1, hQI.1.2.2.1, hQI.1.2.2.2.1, hQI.1.2.2.2.2.1, ?hi⟩, hQI.2⟩,
    ⟨(kf _ (by decide)).trans hQL.1, (kf _ (by decide)).trans hQL.2.1, hQL.2.2.1, hQL.2.2.2.1,
      (kf _ (by decide)).trans hQL.2.2.2.2.1, (kf _ (by decide)).trans hQL.2.2.2.2.2⟩, ⟨ptr, cap, hpt1⟩, hev, r10,
    r11⟩
  case hi => exact fun a ha => (keep1_1 a (Tactic.le_of_toNat (by rw [e912]; omega))).trans (hQI.1.2.2.2.2.2 a ha)

/-- **`what[mu]`**: word `k` of the point at `sp + 0x210`, `k` spilled at `sp + 0x120`. -/
theorem wmu_get {X : MachineState} {top ptr : Word} {cap k : Nat} {what : List K}
    (hv : VecAt WordsAt X (top + 18446744073709551440#64) ptr cap (kWords what))
    (hk : (X.getMem (top + 18446744073709551200#64)).toNat = k) (hlt : k < what.length) :
    X.getMem (X.getMem (top + 18446744073709551448#64) +
      BitVec.ofNat 64 (8 * (X.getMem (top + 18446744073709551200#64)).toNat)) = (what.getD k 0).toBitVec := by
  obtain ⟨-, -, -, pX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pX
  rw [← pX, hv.ptr_eq, hk, List.getD_eq_getElem _ _ hlt]
  have e := hv.elems.2 k (by simp only [kWords, List.length_map]; exact hlt)
  simpa only [kWords, List.getElem_map] using e

/-- The limbs of `E * K`: both limbs by `base_mul`. -/
theorem limbs_mulKE (x : E) (k : K) :
    (Model.limbs (Model.mulKE x k)).1 = Model.baseMul (Model.limbs x).1 k.toBitVec ∧
      (Model.limbs (Model.mulKE x k)).2 = Model.baseMul (Model.limbs x).2 k.toBitVec := by
  rw [Model.mulKE, Model.limbs_ofLimbsW]; exact ⟨rfl, rfl⟩

set_option rv_sym.heap true in
/-- **The basis element and the two products with values** (steps 401 to 417): `bm_okB` with the correction
    `novel_eval(high, what) * what[mu]`, its first limb spilled at `sp + 0xe8`, its second in `x8`. -/
theorem bm_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needP : Nat} (hnB : 704 + needB ≤ need) (hnP : 704 + needP ≤ need)
    (hbm : BmW env p L.baseMul.idx needB) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv j nw : Nat} {wp : Word}
    {X0 : MachineState} {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : lv ≠ 0 → ∀ R X, A3F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 836, ret, top⟩ :: rest, R, X⟩)
    (hok0 : lv = 0 → ∀ R X, A3F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, A2F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨⟨h2, h9, h18, h27, h25, h23, h26, h22, h19, h8, hjw, hjg, hD, hI, hV⟩,
    ⟨hRB, hgr, hVF, hRW, hgl⟩, hlen⟩, s, rate, rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b, nev,
    hQI, hQL, ⟨ptr, cap, hpt⟩, hev, h10, h11⟩
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hsl := sl_of_vecT (by omega) hV hnM
  obtain ⟨-, -, -, pV, lV⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
  simp only [BitVec.reduceAdd] at pV lV
  rw [pV, lV] at hsl
  rw [lV] at hlen
  have hmu : (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := by
    rw [hI.2.2.2.2 _ (by decide) (by decide)]; exact hVF.2.2.2.2.2.2.2.2.2.2
  have hlt : (X.getMem (top + 18446744073709551200#64)).toNat < (X.getMem (top + 18446744073709551456#64)).toNat := by
    omega
  -- `what[mu]`, the word at `mu`
  have hwl : muOf regs lv < (whatOf sub qs j).length := by
    have e := hpt.len_eq
    obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551440#64 X
    simp only [BitVec.reduceAdd] at lX
    rw [lX] at e
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat] at this
    simp only [kWords, List.length_map] at this ⊢
    have hw := hpt.elems.1; simp only [kWords, List.length_map] at hw
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  have hwmu := wmu_get hpt (hmu.trans hQI.2.symm) (by rw [hQI.2]; exact hwl)
  have hG := (qd_keep hD hI).2.2.2.2.2.2.2.1.lv.g.1
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h19 h8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h25 (And.intro h23 (And.intro hRB (And.intro hgr (And.intro hVF
    (And.intro hRW hgl)))))))))))))
  have hVv := PLift.up (And.intro hQI (And.intro hQL (And.intro hev (And.intro h10 (And.intro h11 hwmu)))))
  clear hD hI h26 h22 h9 h18 h27 h25 h23 hV hRB hgr hVF hRW hgl hQI hQL hev h10 h11 hwmu hpt
  rv_symT hp stop [836, 864] with [hL, hlim] using [hbm, hpb]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h25, h23, hRB, hgr, hVF, hRW, hgl⟩ := hX.down
  · intro _ _ _ _ _ _
    exact absurd (BitVec.le_def.1 hc) (by omega)
  all_goals
    have hk : (X.getMem (top + 18446744073709551200#64)).toNat < (X.getMem (top + 18446744073709551456#64)).toNat :=
      by first | exact BitVec.lt_def.1 hc | exact BitVec.lt_def.1 hc_1
    have hw : InWin env (X.getMem (top + 18446744073709551448#64))
        (8 * (X.getMem (top + 18446744073709551456#64)).toNat) ∧
        (X.getMem (top + 18446744073709551448#64)).toNat % 8 = 0 := by
      rcases hsl with h | h
      · omega
      · exact h
    have LW := win8 hw.1 hw.2 hk hW
    rw [shl_m, show 2 ^ 3 = 8 from rfl] at *
  · exact LW.1
  · exact LW.2
  all_goals
    obtain ⟨hQI, hQL, hev, h10, h11, hwmu⟩ := hVv.down
    have I2 := it_call hI hO0 hlim hret2_14 hret2_18 hret2_15 (fun _ h => h.elim) (fun a ha _ => keep2_1 a ha)
    have hG2 := (qd_keep hD I2).2.2.2.2.2.2.2.1.lv.g.1
    have hn2 := I2.1.1.1.2.1
    have R2 := rb_frame (k' := kL regs m lv j) hRB hG hret2_14 (fun _ h => h.elim) (by have := hret2_17; omega) h704
      fun a h1 h2 _ => keep2_1 a (Tactic.le_of_toNat (by tn))
    have I3 := it_call (it_st I2 hO0 hlim (by decide) (by decide)) hO0 hlim hret3_14 hret3_18 hret3_15
      (fun _ h => h.elim) (fun a ha _ => keep3_1 a ha)
    have R3 := rb_frame (k' := kL regs m lv j) (rb_st1 R2 hG2 hn2 hlim (by decide) (by decide))
      (qd_keep hD (it_st I2 hO0 hlim (by decide) (by decide))).2.2.2.2.2.2.2.1.lv.g.1 hret3_14 (fun _ h => h.elim)
      (by
        have := hret3_17
        simp (disch := first | decide | assumption) only [VerifyWhirB.next_st] at this ⊢
        omega) h704 fun a h1 h2 _ => keep3_1 a (Tactic.le_of_toNat (by tn))
    have gr3 : Ground m3 (regs .x10) false := by
      unfold Ground at hgr ⊢
      rw [keep3_1 _ (Tactic.le_of_toNat (by tn)), get_slot_hi (by decide) h704 htr,
        keep2_1 _ (Tactic.le_of_toNat (by tn))]
      exact hgr
    -- the correction, and the locals through the two calls and the spill
    have kk : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c ≠ 18446744073709551144#64 →
        m3.getMem (top + c) = X.getMem (top + c) := fun c h1 h2 => by
      have e := fr_toNat' (top := top) h1 h704
      rw [keep3_1 _ (Tactic.le_of_toNat (by tn)), MachineState.getMem_setMem_ne fun e' => h2 (by simpa using e'),
        keep2_1 _ (Tactic.le_of_toNat (by tn))]
    have hhi : HiKept top X0 m3 := fun a ha => by
      rw [keep3_1 _ (Tactic.le_of_toNat (by tn)), get_slot_hi (by decide) h704 ha,
        keep2_1 _ (Tactic.le_of_toNat (by tn))]
      exact hQI.1.2.2.2.2.2 a ha
    have c1 : m3.getMem (top + 18446744073709551144#64) =
        (Model.limbs (Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0))).1 := by
      have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
      have e1144 : (top + 18446744073709551144#64).toNat = top.toNat - 472 := by tn
      rw [keep3_1 _ (Tactic.le_of_toNat (by rw [e912, e1144]; omega)), MachineState.getMem_setMem_eq,
        (limbs_mulKE _ _).1, h10, hwmu]
    have c2 : Model.baseMul (R Reg.x11) (X.getMem (X.getMem (top + 18446744073709551448#64) +
        BitVec.ofNat 64 (8 * (X.getMem (top + 18446744073709551200#64)).toNat))) =
        (Model.limbs (Model.mulKE nev ((whatOf sub qs j).getD (LOf regs - al.length) 0))).2 := by
      rw [(limbs_mulKE _ _).2, h11, hwmu]
    have hLw := (qd_keep hD hI).2.2.2.2.2.2.2.1.lv.w
    have hlv64 : lv < 18446744073709551616 := by
      have := hLw.2.1; have := (X.getMem (top + 18446744073709551016#64)).isLt; omega
    rw [hLw.1] at hc
    first | refine hok ?_ _ _ ?_ | refine hok0 ?_ _ _ ?_
    · first
        | (intro h0; apply hc; rw [h0])
        | (have e := congrArg BitVec.toNat hc
           simp only [BitVec.toNat_ofNat] at e
           omega)
    refine ⟨⟨⟨rfl, h9, h18, h27, h25, h23, h26, h22, hjw, hjg, hD, I3⟩, R3, gr3, hVF, hRW, glen_qi hgl hI I3⟩, s, rate,
      rest', c, al, rs, sub, nb, nr, high, op, ov, qs, lam, words, b, nev,
      ⟨hQI.1.1, hQI.1.2.1, hQI.1.2.2.1, hQI.1.2.2.2.1, hQI.1.2.2.2.2.1, hhi⟩,
      (kk _ (by decide) (by decide)).trans hQL.1, (kk _ (by decide) (by decide)).trans hQL.2.1, hQL.2.2.1,
      hQL.2.2.2.1, (kk _ (by decide) (by decide)).trans hQL.2.2.2.2.1,
      (kk _ (by decide) (by decide)).trans hQL.2.2.2.2.2, hev, c1, ?_⟩
    simp only [Tactic.rf]
    exact c2

end Rv64mc.Proof.Whir.VerifyWhirW
