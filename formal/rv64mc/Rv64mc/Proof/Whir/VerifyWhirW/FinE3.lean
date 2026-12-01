/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinE3

  The final level's checked query loop's point and check in `verify_whir::<verify_stacked_opening::{closure#1}>`'s
  functional proof (template steps 737 to 756), the twins of `VerifyWhirB.f8_okB`, `f9_okB` and `fqloopB`: from
  `FinE2.FL2F` through `FL3F` (`Subspace::at`, `MidI.AtF`, of the level's subspace at the query's word: the point
  `sub.at x` at `sp + 0x1e8`) to `novel_eval` of the folded scalars at the point (`MidI.NeF`, which returns on
  `c ≤ 2^(mu + 1)` coefficients, `Model.novelEvalRust_eq`) and the comparison: a mismatch fails pair `j`, so the run
  (`fe_checks_fail`, `feB_fail`), to the exit with `x25 = 0x13`; a match checks it (`fe_checks_succ`), back to the
  head with the cursors past it (`fe_words_drop`, `fe_arr_drop`) or past the loop with every pair checked. The loop
  composes them (`Total.loop`).

  ## Main definitions

  * `FL3F`

  ## Main results

  * `fe_pt`, `f8_okF`, `f9_okF`, `fqloopF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinE2

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirB (FQB FCB FL2B FL3B RB FVB FdB RowsF muOf leafN LOf FOf cN fL fV neN saN saN_eq
  neN_eq cN_le rb_mono rb_frame rowsF_call rowsF_tail xb_fit fvb_keep)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM SlicesT fin_call tr_frame hdrs_keep slices_call sret_slot sliceU_of_vecT
  cur_tail dec_w slices_tail)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-- **After `Subspace::at` with values** (step 744): `FL3B`; `FL2F`'s values at `X0`; `FeIt`; the query's word in
    `x19`; the folded row's value `v` in `x20`/`x8`; the point `sub.at x` at `sp + 0x1e8`. -/
def FL3F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FL3B env ret top regs m fp N0 lv n k R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E) (qs : List (BitVec 64)) (words : List (List (BitVec 64)))
      (j : Nat) (v : E),
    FeV env top regs G cfg lv s rate rest c al rs sub
      (feB (lvd regs cfg basis lv rate rest s c al rs sub) folded qs words) folded qs words j (R .x23) (R .x9) X0 ∧
    qs.length = j + (n + 1) ∧ words.length = j + k ∧
    ((qs.zip words).take j).forM (finalCheck sub (Model.lanesOfRust lv) rs folded) = some () ∧
    FeIt env top X0 M ∧ R .x19 = qs.getD j 0 ∧
    Model.foldRowRust (Model.lanesOfRust lv (words.getD j [])) (BF64.ofBitVec (qs.getD j 0)) rs = some v ∧
    R .x20 = (Model.limbs v).1 ∧ R .x8 = (Model.limbs v).2 ∧
    ∃ ptr cap, VecAt WordsAt M (top + 18446744073709551400#64) ptr cap
      (kWords (sub.at (BF64.ofBitVec (qs.getD j 0))))

set_option rv_sym.heap true in
/-- **`Subspace::at` with values** (steps 737 to 743) of the level's subspace (`SubF`, read at the call through
    `fe_it`) at the query's word `x19` into `sp + 0x1e8`; the folded row's value moved to `x20`/`x8`. -/
theorem f8_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 704 + needA ≤ need) (hat : AtF env p L.«at».idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat} {X0 : MachineState}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hok : ∀ R X, FL3F env ret top regs m fp N0 lv n k X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1488, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FL2F env ret top regs m fp N0 lv n k X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1474, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hS, h130, hF⟩, hRB, hgr, hFV, h25, h18,
    hFd, hRw⟩, s, rate, rest', c, al, rs, sub, folded, qs, words, j, v, hFv, hqn, hwn, hchk, hIt, h19, hfold, h10,
    h11⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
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
    generalize neN (cN regs lv) (muOf regs lv + 1) + VerifyWhirB.fQ regs m lv n = P at hb
    generalize saN (muOf regs lv) = S at hb ⊢
    omega
  clear l1 l2
  -- the subspace at the call
  have hsub := (fe_it hFv hIt hB.2.2.1 h704 hro hR8).1.2.1.2
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22 (And.intro hSl
    (And.intro hRB (And.intro hgr (And.intro hFV (And.intro h25 (And.intro h18 (And.intro hFd (And.intro hRw
    (And.intro hr1 (And.intro hr2 hfit)))))))))))))))
  have hVv := PLift.up (And.intro hFv (And.intro hIt (And.intro h19 (And.intro hfold (And.intro h10 h11)))))
  clear hF hS h130 h26 h22 hSl hB hRB hgr hFV h25 h18 hFd hRw hr1 hr2 hfit hFv hIt h19 hfold h10 h11
  have hat' := hat sub
  rv_symT hp stop [1488] with [hL, hlim] using [hat']
  all_goals
    obtain ⟨hF, hS, h130, h26, h22, hSl, hRB, hgr, hFV, h25, h18, hFd, hRw, hr1, hr2, hfit⟩ := hX.down
  · exact hV1.2.2
  · exact hV2.2.2
  · rw [saN_eq (by
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hr1)]
    exact hfit
  · have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
    refine atS_of ?_ ?_ <;> rg
    · exact ⟨.inr (by rw [e912, e400]; omega), by rw [e400]; simp only [Layouts.Vec.byteSize]; omega⟩
    · exact hsub
  have hB := hF.1.base
  have hlay := env.layout
  have V1 : VecT env m1 (top + 18446744073709551400#64) 8 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => by
    have := sret_slot (top := top) (by omega) rfl ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_26 hret1_15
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
      generalize neN (cN regs lv) (muOf regs lv + 1) + VerifyWhirB.fQ regs m lv n = P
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
  -- the point, and what the call keeps
  obtain ⟨hFv, hIt, h19, hfold, h10, h11⟩ := hVv.down
  have hq1 := hret1_25
  unfold AtQ Subspace.AtPost at hq1
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq1
  rw [h19] at hq1
  obtain ⟨ptr, cap, hv, -⟩ := hq1
  have hIt1 : FeIt env top X0 m1 := feIt_call hIt hret1_14.1
    (fun b hb => hret1_14.getMem_below_next hnM (by have := hIt.1; omega) fun ho => by
      have := sret_slot (top := top) (by omega) rfl ho; have := hIt.1; omega)
    (fun a a1 a2 => rd a a1 a2) fun a ha => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by
      have := sret_slot (top := top) (by omega) rfl ho; omega
  exact hok _ _ ⟨⟨⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, V1⟩, R1, gr1, FV1, h25, h18,
    ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩, hRw1, hl1⟩, s, rate, rest',
    c, al, rs, sub, folded, qs, words, j, v, hFv, hqn, hwn, hchk, hIt1, h19, hfold, h10, h11, ptr, cap, hv⟩

/-- **The point at `sp + 0x1e8`**: its pointer and length words, its words, live unless none. -/
theorem fe_pt {env : Env} {X : MachineState} {top ptr : Word} {cap : Nat} {ws : List Word}
    (hv : VecAt WordsAt X (top + 18446744073709551400#64) ptr cap ws)
    (hV : VecT env X (top + 18446744073709551400#64) 8) (hpos : 0 < ws.length) :
    X.getMem (top + 18446744073709551408#64) = ptr ∧
      X.getMem (top + 18446744073709551416#64) = BitVec.ofNat 64 ws.length ∧ WordsAt X ptr ws ∧
      env.Live X ptr (8 * ws.length) := by
  obtain ⟨-, -, -, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 X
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

set_option rv_sym.heap true in
/-- **The query checked with values** (steps 744 to 756): `novel_eval` of the folded scalars at the point, its value
    `e` (which exists on `c ≤ 2^(mu + 1)` coefficients); `v ≠ e` fails pair `j` and the run, to the exit with
    `0x13`; else pair `j` checked, the cursors past it, back to the head or past the loop with every pair checked. -/
theorem f9_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 704 + needV ≤ need) (hne : NeF env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat} {X0 : MachineState}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hback : ∀ R X, FQF env ret top regs m fp N0 lv n (k - 1) G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, FCF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FL3F env ret top regs m fp N0 lv n k X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1488, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hS, h130, hF⟩, hV⟩, hRB, hgr, hFV, h25,
    h18, hFd, hRw, hlen⟩, s, rate, rest', c, al, rs, sub, folded, qs, words, j, v, hFv, hqn, hwn, hchk, hIt,
    h19, hfold, h20, h8, ptr, cap, hpt⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlay := env.layout
  have h704 : 704 ≤ top.toNat := by omega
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
    generalize VerifyWhirB.fQ regs m lv n = P at hb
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
  -- `novel_eval`'s arguments and its value
  have hFM := fe_it hFv hIt hB.2.2.1 h704 hro hR8
  obtain ⟨⟨fcn, fE⟩, fL⟩ := And.intro hFM.2.1 hFM.2.2.1
  have hcl : folded.length = cN regs lv := by rw [← fcn, fc]
  have hwl : (sub.at (BF64.ofBitVec (qs.getD j 0))).length = muOf regs lv + 1 := by
    have e := hpt.len_eq
    have := congrArg BitVec.toNat e
    rw [hlen, BitVec.toNat_ofNat] at this
    simp only [kWords, List.length_map] at this ⊢
    have hw := hpt.elems.1; simp only [kWords, List.length_map] at hw
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨pP, pL, pW, pLv⟩ := fe_pt hpt hV (by simp only [kWords, List.length_map]; omega)
  obtain ⟨e, hev⟩ : ∃ e, Model.novelEvalRust folded (sub.at (BF64.ofBitVec (qs.getD j 0))) = some e :=
    ⟨_, Model.novelEvalRust_eq (by rw [hcl, hwl]; exact hpow)⟩
  have hjz : j < (qs.zip words).length := by rw [List.length_zip]; omega
  have hGf : v ≠ e → G = none := fun hve => by
    obtain ⟨tk, hG, -⟩ := hFv.1.2.2.2.2.2.2
    rw [hG, feB_fail (d := lvd regs cfg basis lv rate rest' s c al rs sub)
      (fe_checks_fail hchk hjz (by
        rw [fe_zip_get hjz, fe_check_eq (lo := Model.lanesOfRust lv) (qr := (qs.getD j 0, words.getD j []))
          hfold hev]
        simp [hve]))]
  clear pS lS
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro h130 (And.intro h26 (And.intro h22 (And.intro hSl
    (And.intro hqw (And.intro hqa (And.intro h24 (And.intro h27 (And.intro hRB (And.intro hgr (And.intro hFV
    (And.intro h25 (And.intro h18 (And.intro hFd hRw)))))))))))))))
  have hVv := PLift.up (And.intro hFv (And.intro hIt (And.intro h19 (And.intro hfold (And.intro h20 (And.intro h8
    (And.intro hev (And.intro hGf (And.intro hFM (And.intro pP (And.intro pL (And.intro pW (And.intro pLv
    (And.intro fcn (And.intro fE (And.intro fL (And.intro hqn (And.intro hwn (And.intro hchk hjz)))))))))))))))))))
  clear hF h130 h26 h22 hSl hqw hqa h24 h27 hB hV hRB hgr hFV h25 h18 hFd hRw hFv hIt h19 hfold h20 h8 hev hGf hFM pP
    pL pW pLv fcn fE fL hqn hwn hchk hjz hpt hcl hwl
  have hne' := hne folded (sub.at (BF64.ofBitVec (qs.getD j 0)))
  rv_symT hp stop [1250, 1444, 1514] with [hL, hlim] using [hne']
  all_goals
    obtain ⟨hF, h130, h26, h22, hSl, hqw, hqa, h24, h27, hRB, hgr, hFV, h25, h18, hFd, hRw⟩ := hX.down
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [fc, fw]; exact hpow
  · rw [neN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fc)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact fw)]
    exact hfitN
  · obtain ⟨-, -, -, -, -, -, -, -, -, pP, pL, pW, pLv, fcn, fE, fL, -⟩ := hVv.down
    refine neS_of ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> rg
    · refine BitVec.eq_of_toNat_eq ?_
      rw [List.length_map, BitVec.toNat_ofNat, ← fcn, Nat.mod_eq_of_lt (BitVec.isLt _)]
    · exact fE
    · simpa only [Layouts.E.byteSize] using fL
    · exact pL
    · rw [pP]; exact pW
    · rw [pP]; simpa [kWords] using pLv
  all_goals
    obtain ⟨hFv, hIt, h19, hfold, h20, h8, hev, hGf, -, -, -, -, -, -, -, -, hqn, hwn, hchk, hjz⟩ := hVv.down
    have hB := hF.1.base
    have hlay := env.layout
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => False.elim ha
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_18 hret1_15 (fun a ha => False.elim ha)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have hq2 := hret1_17
    unfold NeQ Subspace.EvalPost at hq2
    obtain ⟨r10, r11⟩ := hq2 e hev
  · -- a mismatch: the run fails
    have hGn := hGf fun he => hc (by rw [h20, r10, he])
    subst hGn
    exact hexit _ _ ⟨rfl, hF1.1.base, show (19#64 : Word) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag by decide⟩
  · have hGn := hGf fun he => hc (by rw [h8, r11, he])
    subst hGn
    exact hexit _ _ ⟨rfl, hF1.1.base, show (19#64 : Word) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag by decide⟩
  all_goals
    have hve : v = e := by
      have q1 : (Model.limbs v).1 = (Model.limbs e).1 := by rw [← h20, ← r10]; exact hc_1
      have q2 : (Model.limbs v).2 = (Model.limbs e).2 := by rw [← h8, ← r11]; exact hc_2
      rw [← Model.ofLimbsW_limbs v, ← Model.ofLimbsW_limbs e, Prod.ext q1 q2]
    have hchk1 := fe_checks_succ hchk hjz (by
      rw [fe_zip_get hjz, fe_check_eq (lo := Model.lanesOfRust lv) (qr := (qs.getD j 0, words.getD j []))
        hfold hev]
      simp [hve])
    have hIt1 : FeIt env top X0 m1 := feIt_call hIt hret1_14.1
      (fun b hb => keep1_2 b (.inl (lt_of_lt_of_le hb hIt.1))) (fun a a1 a2 => rd a a1 a2)
      fun a ha => keep1_1 a (Tactic.le_of_toNat (by tn))
    have hFm := fe_it hFv hIt1 hF1.1.base.2.2.1 h704 hro hR8
    have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a :=
      fun a h1 h2 _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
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
    have R1 := rb_frame (k' := VerifyWhirB.fQ regs m lv n) hRB hF.1.g.1 hret1_14 (fun _ h => h.elim)
      (by
        unfold fV
        generalize VerifyWhirB.fQ regs m lv n = P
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
  · -- the next query
    obtain ⟨cw, ca, c8⟩ := cur_tail (w := 8) hqw hqa hn (by decide)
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
    have hjq : j < qs.length := by omega
    have hjw : j < words.length := by omega
    obtain ⟨-, qW, q8⟩ := fe_words_drop hFm.2.2.2.1 hjq
    have qL : env.Live m1 (R .x23 + 8#64) (8 * (qs.drop (j + 1)).length) := by
      have := hFm.2.2.2.2.1
      unfold Env.Live at this ⊢
      rw [q8]
      simp only [List.length_drop] at this ⊢
      omega
    have rA := (fe_arr_drop hFm.2.2.2.2.2.1 hjw).2
    have rS : SlicesT env m1 (R .x9 + 16#64) (words.drop (j + 1)).length := by
      have := slices_tail hFm.2.2.2.2.2.2 (by simp only [List.length_drop]; omega)
      rwa [show (words.drop j).length - 1 = (words.drop (j + 1)).length by simp only [List.length_drop]; omega]
        at this
    exact hback _ _ ⟨⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn1, d24, cw, ca, d27, by omega,
      slices_tail hSl1 hk, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, R1, gr1, FV1, h25, h18,
      Fd1, hRw2⟩, s, rate, rest', c, al, rs, sub, folded, qs, words, j + 1,
      ⟨hFm.1, hFm.2.1, hFm.2.2.1, qW, qL, rA, rS⟩, by omega, by omega, hchk1⟩
  · -- past the loop: every pair checked
    have hn0 : n = 0 := by
      have d24 : R .x24 + 18446744073709551608#64 = BitVec.ofNat 64 (8 * n) := by
        rw [h24, show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
          dec_w (by omega) (by decide), show 8 * (n + 1) - 8 = 8 * n by omega]
      have e := congrArg BitVec.toNat (d24.symm.trans hc)
      have hw := hqw
      unfold InWin at hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      simp at e; omega
    have hz := fe_checks_all hchk1 (by rw [List.length_zip]; omega)
    exact hpast _ _ ⟨⟨⟨rfl, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩,
      rb_mono R1 (Nat.le_add_left _ _), gr1, FV1, h25, Fd1⟩, s, rate, rest', c, al, rs, sub, folded, hFm.1.1,
      hFm.2.1, by rw [← feB_ok hz]; exact hFm.1.2.2.2.2.2.2⟩

/-- **The checked query loop with values** (head pc 1444): `Total.loop` over the queries left, each iteration from
    its head's memory. -/
theorem fqloopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needL needF needA needV : Nat} (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need)
    (hnA : 704 + needA ≤ need) (hnV : 704 + needV ≤ need)
    (hlo : FeLoF env p L.closure0.idx needL) (hfr : FrF env p L.foldRow.idx needF)
    (hat : AtF env p L.«at».idx needA) (hne : NeF env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R X, FCF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X n k, FQF env ret top regs m fp N0 lv n k G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun n R M => ∃ k, FQF env ret top regs m fp N0 lv n k G cfg basis R M)
    fun n R M ⟨k, hI⟩ ih => by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := hI.1.1.2.2.2.1; omega⟩
      exact f6_okF env p i L hp hL hnL hlo hstk h16 hW hre hpre (n := n') (k := k) hpast
        (fun R1 M1 X0 h1 => f7_okF (X0 := X0) env p i L hp hL hnF hfr hstk h16 hW hre hpre hlast
          (f8_okF env p i L hp hL hnA hat hstk h16 hW hre hpre
            (f9_okF env p i L hp hL hnV hne hstk h16 hW hre hpre hlast hexit
              (fun R' M' h' => ih n' R' M' (by omega) ⟨k - 1, h'⟩) hpast)) R1 M1 h1) R M hI
  exact fun R M n k h => key n R M ⟨k, h⟩

end Rv64mc.Proof.Whir.VerifyWhirW
