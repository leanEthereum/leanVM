/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinE2

  The final level's checked query loop's head and `lanes_of`, then `fold_row`, in
  `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template steps 722 to 736), the twins of
  `VerifyWhirB.f6_okB` and `f7_okB`: from `FinE.FQF` past the loop (`FinDefs.FCF`, no row left: every pair checked,
  `fe_checks_all`) or through `FL1F` (`lanes_of`, `FeLoF`, of row `j`: `Model.lanesOfRust lv` of its words) to `FL2F`
  (`fold_row`, `MidO.FrF`, of the lanes at the query's point over the rounds: `Model.foldRowRust`'s value, which
  exists on `2^F` lanes and `F` rounds, `Model.foldRowRust_eq`).

  The loop's values stay stated at the iteration's start `X0` (`FeV`); each call keeps what `FeIt` says
  (`feIt_call`), so `fe_it` moves them to any later memory of the iteration.

  ## Main definitions

  * `FL1F`, `FL2F`

  ## Main results

  * `fe_row`, `f6_okF`, `f7_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinE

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
open Rv64mc.Proof.Whir.VerifyWhirB (FQB FCB FL1B FL2B RB FVB FdB RowsF muOf leafN LOf FOf cN fL loN loN_eq fQ_succ
  rb_mono rb_frame rb_keep rowsF_call xb_fit xb_n0 xl_get fin_F)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM SlicesT fin_call fin_call_f tr_frame hdrs_keep slices_call row_ld q_word
  sliceR_of_vecT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-! ## The invariants -/

/-- **After `lanes_of` with values** (step 731), `n` queries left after this one, from the iteration's start `X0`:
    `FL1B` with `N` `X0`'s `NEXT`; at `X0` `FeV` with the queries from `x23` (this one's) and the rows from `x9`,
    the run `feB`'s, `j` pairs checked; `FeIt`; the query's word in `x19`; the lanes of row `j` at `sp + 0x1e8`. -/
def FL1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FL1B env ret top regs m fp N0 lv n k (env.next X0).toNat R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E) (qs : List (BitVec 64)) (words : List (List (BitVec 64)))
      (j : Nat),
    FeV env top regs G cfg lv s rate rest c al rs sub
      (feB (lvd regs cfg basis lv rate rest s c al rs sub) folded qs words) folded qs words j (R .x23) (R .x9) X0 ∧
    qs.length = j + (n + 1) ∧ words.length = j + k ∧
    ((qs.zip words).take j).forM (finalCheck sub (Model.lanesOfRust lv) rs folded) = some () ∧
    FeIt env top X0 M ∧ R .x19 = qs.getD j 0 ∧
    RingWeight.EVecAt env M (top + 18446744073709551400#64) (Model.lanesOfRust lv (words.getD j []))

/-- **After `fold_row` with values** (step 737): `FL2B`; `FL1F`'s values at `X0`; `FeIt`; the query's word in
    `x19`; the folded row's value `v` in `x10`/`x11`. -/
def FL2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (X0 : MachineState) (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  FL2B env ret top regs m fp N0 lv n k R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E) (qs : List (BitVec 64)) (words : List (List (BitVec 64)))
      (j : Nat) (v : E),
    FeV env top regs G cfg lv s rate rest c al rs sub
      (feB (lvd regs cfg basis lv rate rest s c al rs sub) folded qs words) folded qs words j (R .x23) (R .x9) X0 ∧
    qs.length = j + (n + 1) ∧ words.length = j + k ∧
    ((qs.zip words).take j).forM (finalCheck sub (Model.lanesOfRust lv) rs folded) = some () ∧
    FeIt env top X0 M ∧ R .x19 = qs.getD j 0 ∧
    Model.foldRowRust (Model.lanesOfRust lv (words.getD j [])) (BF64.ofBitVec (qs.getD j 0)) rs = some v ∧
    R .x10 = (Model.limbs v).1 ∧ R .x11 = (Model.limbs v).2

/-! ## Helpers -/

/-- **An opened row's slice**: its words at its pointer, its length word, live when it has words. -/
theorem fe_row {env : Env} {M : MachineState} {r : Word} {ws : List Word} (h : Merkle.SliceWordsAt M r ws)
    (hK : Transcript.MerkleT.SliceKT env M r) (hpos : (M.getMem (r + 8#64)).toNat ≠ 0) :
    WordsAt M (M.getMem r) ws ∧ M.getMem (r + 8#64) = BitVec.ofNat 64 ws.length ∧
      env.Live M (M.getMem r) (8 * ws.length) := by
  simp only [Merkle.SliceWordsAt, Layouts.SliceE.ptr, Layouts.SliceE.len, BitVec.add_zero] at h
  obtain ⟨hws, hlen⟩ := h
  rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl] at hlen
  have hw1 := hws.1
  have hlt : (BitVec.ofNat 64 ws.length).toNat = ws.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold Transcript.MerkleT.SliceKT at hK
  rw [hlen, hlt] at hK hpos
  refine ⟨hws, hlen, ?_⟩
  rcases hK with h0 | ⟨hl, -⟩
  · omega
  · exact hl

/-! ## The parts -/

set_option rv_sym.heap true in
/-- **The loop's head and `lanes_of` with values** (steps 722 to 730): no row left, every pair checked and past the
    loop with the run `fS`'s; else `lanes_of` of row `j` at the level `x18 = lv` into `sp + 0x1e8`, to `FL1F` from
    the head's memory. -/
theorem f6_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needL : Nat} (hnL : 704 + needL ≤ need) (hlo : FeLoF env p L.closure0.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hpast : ∀ R X, FCF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩)
    (hok : ∀ R X X0, FL1F env ret top regs m fp N0 lv n k X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1462, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FQF env ret top regs m fp N0 lv (n + 1) k G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h26, h22, hn, h24, hqw, hqa, h27, h16k, hSl, hS, h130, hF⟩, hRB, hgr, hFV, h25, h18, hFd,
    hRw⟩, s, rate, rest', c, al, rs, sub, folded, qs, words, j, hV, hqn, hwn, hchk⟩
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
  have hjq : j < qs.length := by omega
  have hq19 := (fe_words_drop hV.2.2.2.1 hjq).1
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22
    (And.intro hSl (And.intro hqw (And.intro hqa (And.intro h24 (And.intro h27 (And.intro hRB (And.intro hgr
    (And.intro hFV (And.intro h25 (And.intro h18 (And.intro hFd hRw))))))))))))))))
  have hVv := PLift.up (And.intro hV (And.intro hq19 hchk))
  clear hF hS h130 h26 h22 hSl hqw hqa h24 h27 hB hRB hgr hFV h25 h18 hFd hRw hV hq19 hchk
  have hlo' := hlo (words.getD j [])
  rv_symT hp stop [1514, 1462] with [hL, hlim] using [hlo']
  all_goals
    obtain ⟨hF, hS, h130, h26, h22, hSl, hqw, hqa, h24, h27, hRB, hgr, hFV, h25, h18, hFd, hRw⟩ := hX.down
    obtain ⟨hV, hq19, hchk⟩ := hVv.down
    have hB := hF.1.base
    have hlay := env.layout
  · -- no row left: every pair checked, past the loop
    have hk0 : k = 0 := by
      have e := congrArg BitVec.toNat (h27.symm.trans hc)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16k] at e
      simp at e; omega
    have hz := fe_checks_all hchk (by rw [List.length_zip]; omega)
    exact hpast _ _ ⟨⟨⟨rfl, hS, h130, hF⟩, rb_mono hRB (Nat.le_add_left _ _), hgr, hFV, h25, hFd⟩, s, rate,
      rest', c, al, rs, sub, folded, hV.1.1, hV.2.1, by rw [← feB_ok hz]; exact hV.1.2.2.2.2.2.2⟩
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
  -- row `j`
  all_goals
    have hjw : j < words.length := by omega
    have hrow := (fe_arr_drop hV.2.2.2.2.2.1 hjw).1
    have hK0 : Transcript.MerkleT.SliceKT env M (R Reg.x9) := by
      rcases hV.2.2.2.2.2.2 with h0 | ⟨-, -, -, hK⟩
      · simp at h0; omega
      · have := hK 0 (by simp; omega)
        rwa [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at this
    obtain ⟨rW, rL, rLv⟩ := fe_row hrow hK0 (by
      rw [hW0]; unfold leafN; split <;> exact Nat.ne_of_gt (Nat.two_pow_pos _))
  · unfold FeLoS LanesOf.Pre
    rg
    have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    exact ⟨⟨.inr (by rw [e912, e400]; omega), by rw [e400]; simp only [Layouts.Vec.byteSize]; omega⟩,
      ⟨rL, rW⟩, by simpa only [Layouts.K.byteSize] using rLv⟩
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
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_26 hret1_15 (fun a ha => .inl (hout a ha))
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
  have FV1 : FVB top regs lv m1 := VerifyWhirB.fvb_keep hFV (rd _ (by omega) (by omega))
    (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega)) (rd _ (by omega) (by omega))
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
  -- the lanes, and what the call keeps
  have hq := hret1_25
  unfold FeLoQ LanesOfW.PostW LanesOf.Post at hq
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  rw [h18, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlv64] at hq
  have hlanes : RingWeight.EVecAt env m1 (top + 18446744073709551400#64)
      (Model.lanesOfRust lv (words.getD j [])) := by
    refine evec_of_fresh hq.2 ?_
    obtain ⟨_, _, hv, -⟩ := id hq.2
    have h1 := hv.len_eq
    have h3 := hv.cap_lt
    have h4 := hv.len_le
    rw [h1, BitVec.toNat_ofNat, List.length_map] at hlen
    simp only [List.length_map] at h4
    rw [Nat.mod_eq_of_lt (by omega)] at hlen
    rw [hlen]; exact Nat.two_pow_pos _
  have hIt : FeIt env top M m1 := feIt_call feIt_refl hret1_14.1
    (fun b hb => hret1_14.getMem_below_next hnM hb fun ho => by have := hout b ho; omega) rd
    fun a ha => keep1_1 a (Tactic.le_of_toNat (by tn)) fun ho => by have := hout a ho; omega
  refine hok _ _ M ⟨⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1, hsN, hn0,
    hgN, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, V1, hret1_23⟩, (xb_n0 hRB.2.2).2, R1, gr1,
    FV1, h25, h18, ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩, hRw1, hlen⟩,
    s, rate, rest', c, al, rs, sub, folded, qs, words, j, hV, by omega, hwn, hchk, hIt, hq19, hlanes⟩

set_option rv_sym.heap true in
/-- **`fold_row` with values** (steps 731 to 736) of row `j`'s lanes at the query's point over the rounds (`F` of
    them at the final level, `fin_F`; their buffer below `X0`'s `NEXT`, the lanes' at or above it): its value `v`,
    which exists on `2^F` lanes (`Model.foldRowRust_eq`), in `x10`/`x11`. -/
theorem f7_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 704 + needF ≤ need) (hfr : FrF env p L.foldRow.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv n k : Nat} {X0 : MachineState}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hok : ∀ R X, FL2F env ret top regs m fp N0 lv n k X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1474, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FL1F env ret top regs m fp N0 lv n k X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1462, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hsN, hmN, hgN, hS, h130, hF, hV, hfr'⟩,
    hN0, hRB, hgr, hFV, h25, h18, hFd, hRw, hlen⟩, s, rate, rest', c, al, rs, sub, folded, qs, words, j, hFv, hqn,
    hwn, hchk, hIt, h19, hlanes⟩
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
  -- the rounds and the lanes at the call
  have hFM := fe_it hFv hIt hB.2.2.1 h704 hro hR8
  have hrsM := hFM.1.1.1.2.2.1
  have hRA : FoldRow.RoundsAt M (vecPtr M (top + 18446744073709551344#64)) rs := roundsAt_of hrsM
  have hrl : rs.length = 4 := by rw [← hrsM.1, hFV.2.2.2]; exact fin_F hlast
  have hll : (Model.lanesOfRust lv (words.getD j [])).length = 2 ^ rs.length := by
    obtain ⟨_, _, hv, -⟩ := id hlanes
    have h1 := hv.len_eq
    have h3 := hv.cap_lt
    have h4 := hv.len_le
    rw [h1, BitVec.toNat_ofNat, List.length_map] at hlen
    simp only [List.length_map] at h4
    rw [Nat.mod_eq_of_lt (by omega), fin_F hlast, ← hrl] at hlen
    exact hlen
  obtain ⟨v, hfold⟩ : ∃ v,
      Model.foldRowRust (Model.lanesOfRust lv (words.getD j [])) (BF64.ofBitVec (qs.getD j 0)) rs = some v :=
    ⟨_, Model.foldRowRust_eq hll⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have hfs : ∀ r : Reg → Word, r .x2 = top + 18446744073709550912#64 → r .x10 = top + 18446744073709551400#64 →
      r .x12 = R .x26 → r .x13 = R .x22 → FrS env (Model.lanesOfRust lv (words.getD j [])) rs r M := by
    intro r r2 r10 r12 r13
    unfold FrS FoldRow.PreR FoldRow.Pre
    rw [r2, r10, r12, r13, h26, h22]
    have pX : vecPtr M (top + 18446744073709551344#64) = vecPtr X0 (top + 18446744073709551344#64) := by
      have := hIt.2.2.1 (top + 18446744073709551352#64) (by tn) (by tn)
      rw [vecPtr_eq, vecPtr_eq]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact this
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ : VecT env X0 (top + 18446744073709551344#64) 32 := hFv.1.2.2.2.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    have hl0 : (vecLen X0 (top + 18446744073709551344#64)).toNat = rs.length := hFv.1.1.1.2.2.1.1
    have hrb : (vecPtr M (top + 18446744073709551344#64)).toNat + 32 * rs.length ≤ (env.next X0).toNat := by
      rw [pX]
      rcases hb with h0 | ⟨-, hb, -⟩
      · omega
      · unfold Env.Live at hb; have := Nat.mul_le_mul_left 32 hl; omega
    have hlp : (env.next X0).toNat ≤ (vecPtr M (top + 18446744073709551400#64)).toNat := by
      rcases hfr' with h0 | h0
      · have hl' := hV.2.2
        rw [h0, hlen] at hl'
        have := Nat.two_pow_pos (FOf (LOf regs) lv)
        exact absurd hl' (by rw [show (0#64 : Word).toNat = 0 from rfl]; omega)
      · exact h0
    have hnX := hIt.1
    refine ⟨⟨⟨.inr (by rw [e912, e400]; omega), by rw [e400]; simp only [Layouts.Vec.byteSize]; omega⟩, hlanes,
      BitVec.eq_of_toNat_eq (by rw [← h22, ← hrsM.1, ← h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
      hRA,
      by unfold Env.Live; simp only [Layouts.FoldRound.byteSize]; omega⟩,
      ⟨by rw [e912, e400]; omega, by rw [e400]; simp only [Layouts.Vec.byteSize]; omega⟩, .inr ?_⟩
    simp only [Layouts.FoldRound.byteSize]; omega
  have hfr1 := hfr (Model.lanesOfRust lv (words.getD j [])) rs
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22
    (And.intro hSl (And.intro hsN (And.intro hmN (And.intro hgN (And.intro hfr' (And.intro hN0 (And.intro hRB
    (And.intro hgr (And.intro hFV (And.intro h25 (And.intro h18 (And.intro hFd hRw)))))))))))))))))
  have hVv := PLift.up (And.intro hFv (And.intro hIt (And.intro h19 hfold)))
  clear hF hS h130 h26 h22 hSl hsN hmN hgN hfr' hB hN0 hRB hgr hFV h25 hFd hRw hFv hIt h19 hfold hFM hrsM hRA
    hlanes
  rv_symT hp stop [1474] with [hL, hlim] using [hfr1]
  all_goals try first | exact hV.2.2 | exact hlr
  all_goals try (refine hfs _ ?_ ?_ ?_ ?_ <;> rg)
  obtain ⟨hF, hS, h130, h26, h22, hSl, hsN, hmN, hgN, hfr', hN0, hRB, hgr, hFV, h25, h18, hFd, hRw⟩ := hX.down
  obtain ⟨hFv, hIt, h19, hfold⟩ := hVv.down
  have hB := hF.1.base
  have hrow : ∀ a, Spec.Whir.FoldRow.Out (updReg (Tactic.rf (R Reg.x0) L.s44.hi (top + 18446744073709550912#64)
      (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (top + 18446744073709551400#64)
      (R Reg.x19) (R Reg.x26) (R Reg.x22) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (R Reg.x19)
      (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28)
      (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 2948#64)) M a →
      (env.next X0).toNat ≤ a.toNat ∧ a.toNat < (env.next M).toNat := fun a ha => by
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
  obtain ⟨hF1, rd⟩ := fin_call_f hF hO0 hlim hret1_14 hret1_18 hret1_15 hrow hmN hgN keep1_1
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
  have FV1 : FVB top regs lv m1 := VerifyWhirB.fvb_keep hFV (rd _ (by omega)) (rd _ (by omega)) (rd _ (by omega))
    (rd _ (by omega))
  -- the value, and what the call keeps
  have hq := hret1_17
  unfold FrQ FoldRow.Post at hq
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
  rw [h19] at hq
  obtain ⟨f1, f2⟩ := hq v hfold
  have hIt1 : FeIt env top X0 m1 := feIt_call hIt hret1_14.1
    (fun b hb => hret1_14.getMem_below_next hnM (by have := hIt.1; omega) fun ho => by have := hrow b ho; omega)
    (fun a a1 _ => rd a a1) fun a ha => rd a (by omega)
  exact hok _ _ ⟨⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩, R1, gr1, FV1, h25, h18,
    ⟨by rw [k1192]; exact hFd.1, by rw [k1184]; exact le_trans hFd.2 hret1_14.1⟩, hRw1⟩, s, rate, rest', c, al,
    rs, sub, folded, qs, words, j, v, hFv, hqn, hwn, hchk, hIt1, h19, hfold, f1, f2⟩

end Rv64mc.Proof.Whir.VerifyWhirW
