/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidA

  The non-final level's first three steps in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (template steps 260 to 284, `VerifyWhirT.ns1_ok`'s, `fh_ok`'s and `ns3_ok`'s): `next_scalars(2)` with no abort
  (`NsW`) and its two elements unless `Err`, so the panic of the length checks is dead; `Digest::from_halves` with no
  heap use (`FhW`); `next_scalars(F)` with no abort, `F` read from the rounds' capacity (`RdW`, `XL`), its `F`
  elements unless `Err`. The budget after `Subspace::new` (`midK`) pays `nsN 2` and `nsN F` (`midK_eq`, `kH`).
  Beside the invariants each part carries `mu`'s frame word (`sp + 0x120`, which `read_ood` reads), from `BInv`'s
  `log_n - alphas.len` and `fold_sum` at pc 520.

  ## Main definitions

  * `FhW`

  ## Main results

  * `len_keep`, `leaf_word`, `ns1_okB`, `fh_okB`, `ns3_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidDefs

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BInv N1 N2 N3 of_binv nm_call pc_keep ld_goals_m tr_frame)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `Digest::from_halves` with no heap use: `Hash.DigestFromHalvesT.specT`'s contract with `NEXT` not raised (the
    caller derives it with `HoldsT.within`). -/
def FhW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Hash.DigestFromHalvesT.PreT env)
    (fun r m r' m' => Spec.Hash.DigestFromHalves.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Spec.Hash.DigestFromHalves.Out

/-- A vector's length in the frame (`top + c`) kept by a memory agreeing on its length word. -/
theorem len_keep {top c : Word} {M X : MachineState}
    (h : X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64))) : vecLen X (top + c) = vecLen M (top + c) := by
  rw [(Runtime.SavedT.hdr_at top c X).2.2.2.2, (Runtime.SavedT.hdr_at top c M).2.2.2.2, h]

/-- `merkle`'s leaf words (`x9` at pc 520): `1` past level `0` else `2`, shifted by the fold. -/
theorem leaf_word {lv f : Nat} (hl : lv ≤ 5) (h4 : 4 ≤ f) (h6 : f ≤ 6) :
    ((BinOp.ult.eval 0#64 (BitVec.ofNat 64 lv) + 1#64) <<< (BitVec.ofNat 64 f &&& 63#64).toNat).toNat =
      leafN lv f := by
  interval_cases lv <;> interval_cases f <;> decide

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `next_scalars`' out into the slot `sp + 0x1e8` (`ha`), as `nm_call` takes it. -/
local macro "nsout" : tactic => `(tactic| (
  simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
    Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.stream_offset] at ha ⊢
  rw [e400] at ha
  rcases ha with h | h | h
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · have h26 := hret1_26
    simp only [Layouts.Transcript.byteSize] at h26
    subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩))

set_option rv_sym.heap true in
/-- **`next_scalars(2)` with no abort** (steps 260 to 264) into the slot `sp + 0x1e8`, from `BInvB` at a non-final
    level. -/
theorem ns1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, N1B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, BInvB env ret top regs m fp N0 lv (midK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) ≠ X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨hBI, hXL, hg, hal, hXB, hGL⟩, -⟩
  have hrl : (vecLen M (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hfull, -⟩ := hBI
    rw [hfull]; exact (xl_get hXL).2.2.2.1
  have hx9 : (R .x9).toNat = leafN lv (FOf (LOf regs) lv) := by
    have hLv := (of_binv hBI).2.2.lv
    have hRd := (of_binv hBI).2.1
    obtain ⟨-, -, -, -, -, -, h10, h9, -⟩ := hBI
    obtain ⟨-, -, hlvL, hcap, -, -, -⟩ := xl_get hXL
    have hlen := DeriveConfigW.length_foldsOf (LOf regs)
    have hL30 : LOf regs ≤ 30 := (DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1).2.1
    have hF46 := folds_le (LOf regs) lv hlvL
    have e144 : M.getMem (top + 18446744073709551144#64) = BitVec.ofNat 64 (FOf (LOf regs) lv) := by
      apply BitVec.eq_of_toNat_eq
      rw [← hRd.2, hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h9, h10, hLv.w.1, e144]
    exact leaf_word (by omega) hF46.1 hF46.2
  have hmu : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (vecLen M (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen M (top + 18446744073709551256#64)).toNat = muOf regs lv + 1 := by
    have hLv := (of_binv hBI).2.2.lv
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h27, h200, -, hl232, -, -, hl256, -⟩ := hBI
    obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hXL
    have hfs := fold_sum hlvL (DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1).1
    have h0 : (M.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := by
      rw [h200, hLv.w.2.2.2.2.2.2.2.2.1, BitVec.toNat_sub]
      change _ = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv)
      have := (regs .x11).isLt
      have hal' : (vecLen M (top + 18446744073709551296#64)).toNat =
          aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv := hal
      rw [hal']
      change (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) + 2 ≤ (regs .x11).toNat at hfs
      omega
    exact ⟨h0, by rw [hl232, h0], by rw [hl256, h0]⟩
  obtain ⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN⟩ := of_binv hBI
  clear hBI
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hb2 : (env.next M).toNat + nsN 2 ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    rw [midK_eq] at hb
    generalize kH regs m lv = P at hb
    generalize nsN 2 = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 hw8)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hXL (And.intro hal (And.intro hXB (And.intro hmu (And.intro hx9 (And.intro hrl hGL)))))))))))
  clear hN hRd h26 h22 h27 hXL hal hXB hmu hx9 hrl hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 hsp hg
  rv_symT hp stop [530] with [hL, hlim] using [hns]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hg
  · unfold Fits
    rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    exact hb2
  rw [hw8] at *
  obtain ⟨hN, hRd, h26, h22, h27, hXL, hal, hXB, hmu, hx9, hrl, hGL⟩ := hX.down
  have hlay := env.layout
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have hG := hN.lv.g.1
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hro hret1_14 hret1_34 hret1_15 (fun a ha => by nsout)
    keep1_1 hT1 hret1_29
  have hn1 := hret1_33
  rw [nsN_eq (k := 2) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hn1
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, hRd1, hN1, hret1_30⟩, ?_, hret1_31,
    fun h => by
      have := hret1_32 h
      rwa [show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl] at this,
    ⟨by rw [len_keep (FH (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.2.1,
    by rw [len_keep (FH (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2.2⟩,
    by unfold GLen; rw [len_keep (FH (18446744073709551320#64 + 16#64) (by decide) (by decide))]
       exact hGL⟩,
    by rw [FH _ (by decide) (by decide)]; exact hmu.1, hx9,
    by rw [len_keep (FH (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hrl⟩
  refine rb_frame ⟨hXL, hal, hXB⟩ hG hret1_14 (fun b ha => ?_) ?_ (by omega) fun a h1 h2 h3 => ?_
  · have hd : (top.toNat ≤ b.toNat + 248 ∧ b.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize b := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega
  · rw [midK_eq]
    exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · clear hn1 hb2
    refine rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    have hd : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega


set_option rv_sym.heap true in
/-- **The next root with no abort** (steps 265 to 278): `next_scalars`' `Err` to the exit, the length checks (their
    panic dead: two elements unless `Err`), the two scalars loaded, `Digest::from_halves` into `sp + 0x1c8`. -/
theorem fh_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needP : Nat} (hnF : 704 + needF ≤ need) (hnP : 704 + needP ≤ need)
    (hfh : FhW env p L.fromHalves.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N2B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N1B env ret top regs m fp N0 lv R X ∧ (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN, hV⟩, hRB, hg, hl2, hmu, hGL⟩, hw, hx9, hrl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 (And.intro hV
    (And.intro hRB (And.intro hg (And.intro hl2 (And.intro hmu (And.intro hw (And.intro hx9
    (And.intro hrl hGL)))))))))))))
  clear hN hRd h26 h22 h27 hV hB hRB hg hl2 hmu hw hx9 hrl hGL
  rv_symT hp stop [1250, 558] with [hL, hlim] using [hfh, hpb]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hRB, hg, hl2, hmu, hw, hx9, hrl, hGL⟩ := hX.down
    have hB := hN.lv.base
    have hlay := env.layout
  · exact hexit _ _ ⟨rfl, hB⟩
  -- the length checks' panics: two elements
  · intro _ _ _ _ _ _; have h := hl2 hc_1; rw [hc] at h; exact absurd h (by decide)
  · intro _ _ _ _ _ _; have h := hl2 hc_1; rw [hc] at h; exact absurd h (by decide)
  all_goals have H := ld_goals_m hV hnM hW hc_1 hc_2 hc
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2
  have e368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hout : ∀ a, Spec.Hash.DigestFromHalves.Out (updReg (Tactic.rf (R Reg.x0) L.s14.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551368#64) (M.getMem (M.getMem (top + 18446744073709551408#64)))
      (M.getMem (M.getMem (top + 18446744073709551408#64) + 8#64))
      (M.getMem (M.getMem (top + 18446744073709551408#64) + 16#64))
      (M.getMem (M.getMem (top + 18446744073709551408#64) + 24#64)) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x26)
      (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 1116#64)) M a →
      top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat := fun a ha => by
    simp only [Spec.Hash.DigestFromHalves.Out, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, toNat_alignToDword, e368, Layouts.Digest.byteSize] at ha
    omega
  have hT := tr_frame hB hO0 (by tn) (by omega) hret3_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hro hret3_14 hret3_19 hret3_15
    (fun a ha => .inl (hout a ha)) keep3_1 hT.1 hT.2
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, hRd1, hN1⟩,
    rb_frame hRB hN.lv.g.1 hret3_14 (fun b hb => by have := hout b hb; omega) (by omega) (by omega)
      fun a h1 h2 h3 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => by
        have := hout a ha; omega,
    by unfold Ground; rw [keep3_1 _ (Tactic.le_of_toNat (by tn)) fun ha => by have := hout _ ha; omega]; exact hg,
    ⟨by rw [len_keep (FH (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.1,
    by rw [len_keep (FH (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2⟩,
    by unfold GLen; rw [len_keep (FH (18446744073709551320#64 + 16#64) (by decide) (by decide))]
       exact hGL⟩,
    by rw [FH _ (by decide) (by decide)]; exact hw, hx9,
    by rw [len_keep (FH (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hrl⟩

set_option rv_sym.heap true in
/-- **`next_scalars(fold_count)` with no abort** (steps 279 to 284) into the slot `sp + 0x1e8`, the count the rounds'
    capacity, `F`. -/
theorem ns3_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, N3B env ret top regs m fp N0 lv R X ∧
      (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N2B env ret top regs m fp N0 lv R X ∧ (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (R .x9).toNat = leafN lv (FOf (LOf regs) lv) ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN⟩, hRB, hg, hmu, hGL⟩, hw, hx9, hrl⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hF : (M.getMem (top + 18446744073709551144#64)).toNat = FOf (LOf regs) lv := by
    rw [← hRd.2]; exact (xl_get hRB.1).2.2.2.1
  have hbF : (env.next M).toNat + nsN (FOf (LOf regs) lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (nsN (FOf (LOf regs) lv) + kR regs m lv) ≤ _ at hb
    generalize kR regs m lv = P at hb
    generalize nsN (FOf (LOf regs) lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 hw8)
  rv_introT hR
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hRB (And.intro hmu (And.intro hw (And.intro hx9 (And.intro hrl hGL))))))))))
  clear hN hRd h26 h22 h27 hRB hmu hw hx9 hrl hGL
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 hsp hg
  rv_symT hp stop [570] with [hL, hlim] using [hns]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hg
  · rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hF)]
    exact hbF
  rw [hw8] at *
  obtain ⟨hN, hRd, h26, h22, h27, hRB, hmu, hw, hx9, hrl, hGL⟩ := hX.down
  have hlay := env.layout
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, rd1⟩ := nm_call hN hRd hO0 hlim htr hro hret1_14 hret1_34 hret1_15 (fun a ha => by nsout)
    keep1_1 hT1 hret1_29
  have hn1 := hret1_33
  rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hF)] at hn1
  refine hok _ _ ⟨⟨⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, hret1_30⟩, ?_, hret1_31,
    fun h => by
      have := hret1_32 h
      rw [show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl] at this
      exact this.trans hF,
    ⟨by rw [len_keep (FH (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.1,
    by rw [len_keep (FH (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2⟩,
    by unfold GLen; rw [len_keep (FH (18446744073709551320#64 + 16#64) (by decide) (by decide))]
       exact hGL⟩,
    by rw [FH _ (by decide) (by decide)]; exact hw, hx9,
    by rw [len_keep (FH (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hrl⟩
  refine rb_frame hRB hN.lv.g.1 hret1_14 (fun b ha => ?_) ?_ (by omega) fun a h1 h2 h3 => ?_
  · have hd : (top.toNat ≤ b.toNat + 248 ∧ b.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize b := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega
  · exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · clear hn1 hbF
    refine rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ha => ?_
    have hd : (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := by nsout
    rcases hd with h | h
    · omega
    · unfold InRange at h; omega

end Rv64mc.Proof.Whir.VerifyWhirB
