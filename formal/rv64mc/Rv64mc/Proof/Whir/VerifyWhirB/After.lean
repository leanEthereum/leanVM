/-
  Rv64mc.Proof.Whir.VerifyWhirB.After

  After a level's rounds in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template steps
  241 to 259, `VerifyWhirT.sn_ok`'s): `Subspace::new(mu)` with no abort (`SnW`), `mu = log_n - (A0 + F)` at least `2`
  (`fold_sum`: the folds drawn so far are a prefix of `foldsOf log_n`, whose sum leaves at least `2`), its budget
  `snN mu` the first term of what follows the rounds (`rest_split`); then the final-level test, which compares the
  level with the last level's index (`XL`), so the final branch is taken exactly at `lv + 1 = levels` and carries the
  final level's budget (`finK`), the other the non-final level's and the later levels' (`midK`).

  ## Main definitions

  * `SnW`, `midS`, `finS`, `muOf`, `qOf`, `midK`, `finK`, `aftK`, `BInvB`

  ## Main results

  * `sum_foldsOf`, `fold_sum`, `midR_eq`, `finR_eq`, `rest_split`, `sn_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundN
import Rv64mc.Proof.Whir.VerifyWhirT.After

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (AInv BInv sn_mem)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `Subspace::new` with no abort and its heap use (`BoolB2a.subspaceNewW`'s form). -/
def SnW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SubspaceNewB.PreB env)
    (fun regs m r' m' => SubspaceNewT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SubspaceNewB.snBudget regs m)
    (Spec.Whir.SretOut Layouts.Subspace.byteSize)

/-- A non-final level's heap after its rounds and `Subspace::new`. -/
def midS (F mu q W : Nat) : Nat :=
  nsN 2 + nsN F + roN mu + sqN q + pwN q + mkN q W + q * queryN mu F W + 2 * ggN + GluedWeightEvaluateB.iwN mu q

/-- The final level's heap after its rounds and `Subspace::new`. -/
def finS (L F mu q W n : Nat) : Nat :=
  nsN (2 ^ mu + F) + sqN q + mkN q W + q * queryN mu (2 ^ mu + F) W + scN mu + feoN mu + 2 * catN L + ebN n L +
    mleN mu

theorem midR_eq (F mu q W : Nat) : midR F mu q W = snN mu + midS F mu q W := by
  unfold midR midS; simp only [Nat.add_assoc]

theorem finR_eq (L F mu q W n : Nat) : finR L F mu q W n = snN mu + finS L F mu q W n := by
  unfold finR finS; simp only [Nat.add_assoc]

/-- The variables left after level `lv`'s rounds. -/
abbrev muOf (regs : Reg → Word) (lv : Nat) : Nat := LOf regs - (aOf (LOf regs) lv + FOf (LOf regs) lv)

/-- Level `lv`'s queries' count. -/
abbrev qOf (regs : Reg → Word) (lv : Nat) : Nat := (qsOf (LOf regs) (regs .x12).toNat).getD lv 0

/-- **A non-final level's budget after `Subspace::new`**, and the later levels'. -/
abbrev midK (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  midS (FOf (LOf regs) lv) (muOf regs lv) (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) +
    remN (LOf regs) (nOf regs m) (lv + 1) (aOf (LOf regs) lv + FOf (LOf regs) lv) (qsOf (LOf regs) (regs .x12).toNat)

/-- **The final level's budget after `Subspace::new`.** -/
abbrev finK (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  finS (LOf regs) (FOf (LOf regs) lv) (muOf regs lv) (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) (nOf regs m)

/-- The budget after `Subspace::new`, by the level's place. -/
abbrev aftK (regs : Reg → Word) (m : MachineState) (lv : Nat) : Nat :=
  if lv + 1 < (foldsOf (LOf regs)).length then midK regs m lv else finK regs m lv

theorem sum_foldsOf (L : Nat) : (foldsOf L).sum = 6 + 4 * ((L - 12) / 4 + 1) := by
  simp [foldsOf, List.sum_replicate, Nat.mul_comm]

/-- **The folds drawn through level `lv` leave at least `2` variables**, at a size `16 ≤ L ≤ 30`. -/
theorem fold_sum {L lv : Nat} (hl : lv < (foldsOf L).length) (h16 : 16 ≤ L) :
    aOf L lv + FOf L lv + 2 ≤ L := by
  have e1 : aOf L lv + FOf L lv = ((foldsOf L).take (lv + 1)).sum := by
    rw [List.sum_take_succ _ _ hl]; simp [aOf, FOf, hl]
  have e2 := List.sum_take_add_sum_drop (foldsOf L) (lv + 1)
  rw [e1]
  have := sum_foldsOf L
  omega

/-- **What follows the rounds** is `Subspace::new`'s and the budget after it. -/
theorem rest_split {regs : Reg → Word} {m : MachineState} {lv : Nat} (hl : lv < (foldsOf (LOf regs)).length)
    (hq : lv < (qsOf (LOf regs) (regs .x12).toNat).length) :
    restOf regs m lv = snN (muOf regs lv) + aftK regs m lv := by
  unfold aftK
  split
  · rw [restOf, restN_mid (by omega) hq, midR_eq, Nat.add_assoc]
  · rw [restOf, restN_fin (by omega) hq, finR_eq]

/-- **After a level's rounds with no abort**: `BInv`; `XL`; no ground challenge waiting; `alphas`' length `A0 + F`;
    `XB` at `A0 + F` alphas with `k` left. -/
def BInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv k : Nat)
    (R : Reg → Word) (X : MachineState) : Prop :=
  BInv env ret top regs m lv R X ∧ XL top (LOf regs) fp N0 lv (aOf (LOf regs) lv) X ∧ Ground X (regs .x10) false ∧
    (vecLen X (top + 18446744073709551296#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv ∧
    XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) k X ∧
    GLen top regs lv X

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **After a level's rounds with no abort** (steps 241 to 259): `Subspace::new(mu)`, the spill of `mu`, the shifts,
    and the final-level test: to the final level (pc 1298) with `finK` left, or the non-final one (pc 520) with
    `midK`. -/
theorem sn_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hsn : SnW env p L.new.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    (hfin : ∀ R X, BInvB env ret top regs m fp N0 lv (finK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩)
    (hnf : ∀ R X, BInvB env ret top regs m fp N0 lv (midK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) ≠ X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, AInvB env ret top regs m fp N0 lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h27, h13, h22, hfull, hRd, hLv⟩, hXL, hg, hal, hXB, hGL⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  obtain ⟨-, -, hlvL, -, -, -, -⟩ := xl_get hXL
  have hQ := hLv.w.2.2.2.2.2.2.2.1
  have hadm := DeriveConfigW.adm hQ
  have hfs := fold_sum hlvL hadm.1
  have hlq : lv < (qsOf (LOf regs) (regs .x12).toNat).length := by rw [qs_len hQ]; exact hlvL
  have hmu : (M.getMem (top + 18446744073709551120#64) - R .x27).toNat = muOf regs lv := by
    rw [hLv.w.2.2.2.2.2.2.2.2.1, h27, BitVec.toNat_sub]
    change _ = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv)
    have := (regs .x11).isLt
    have hal' : (vecLen M (top + 18446744073709551296#64)).toNat =
        aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv := hal
    rw [hal']
    change (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) + 2 ≤ (regs .x11).toNat at hfs
    omega
  have hsnf : (env.next M).toNat + snN (muOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    change _ + restOf regs m lv ≤ _ at hb
    rw [rest_split hlvL hlq] at hb
    generalize aftK regs m lv = P at hb
    generalize snN (muOf regs lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre hB
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h13 (And.intro h22 (And.intro hfull
    (And.intro hXL (And.intro hg (And.intro hal (And.intro hXB hGL))))))))))
  clear hLv hRd h27 h13 h22 hfull hXL hg hal hXB hGL
  rv_symT hp stop [520, 1298] with [hL, hlim] using [hsn]
  · rw [snN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)]
    exact hsnf
  all_goals
    obtain ⟨hLv, hRd, h27, h13, h22, hfull, hXL, hg, hal, hXB, hGL⟩ := hX.down
    have hlay := env.layout
    have e232 : (top + 18446744073709551232#64).toNat + 384 = top.toNat := by tn
    have e24 : top + 18446744073709551232#64 + 24#64 = top + 18446744073709551256#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e24] at hret1_24 hret1_25 hret1_26 hret1_27 hret1_28 hret1_29 hret1_30 hret1_31
    have V1 : VecT env m1 (top + 18446744073709551232#64) 8 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have V2 : VecT env m1 (top + 18446744073709551256#64) 8 :=
      ⟨hret1_24, ⟨hret1_25, hret1_26, hret1_27, hret1_28⟩, hret1_29⟩
    have hsn1 := hret1_32
    rw [snN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)] at hsn1
    have hO0' := hO0
    gen_mem
    obtain ⟨hL', hRd', nX, kF, kS, kmu⟩ := sn_mem (Z := X) hLv hRd hO0 hlim htr hro hret1_14 hret1_33 hret1_15
      (fun a ha => by
        simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.Subspace.byteSize] at ha
        omega) keep1_1 hXe.symm
    have k1152 := kF 18446744073709551152#64 (by decide) (by decide) (by decide)
    have k1128 := kF 18446744073709551128#64 (by decide) (by decide) (by decide)
    have k1144 := kF 18446744073709551144#64 (by decide) (by decide) (by decide)
    have k1088 := kF 18446744073709551088#64 (by decide) (by decide) (by decide)
    have k1120 := kF 18446744073709551120#64 (by decide) (by decide) (by decide)
    have hd : ∀ c : Word,
        (c = 18446744073709551344#64 ∨ c = 18446744073709551296#64 ∨ c = 18446744073709551320#64) →
        vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
          vecLen X (top + c) = vecLen M (top + c) := by
      intro c hc
      obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
      obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
      rw [cX, cM, pX, pM, lX, lM]
      rcases hc with rfl | rfl | rfl <;>
        exact ⟨kF _ (by decide) (by decide) (by decide), kF _ (by decide) (by decide) (by decide),
          kF _ (by decide) (by decide) (by decide)⟩
    obtain ⟨cR, pR, lR⟩ := hd _ (.inl rfl)
    obtain ⟨-, -, lA⟩ := hd _ (.inr (.inl rfl))
    obtain ⟨-, -, lG⟩ := hd _ (.inr (.inr rfl))
    have hGX : GLen top regs lv X := by unfold GLen; rw [lG]; exact hGL
    have hsub : ∀ c : Word, (c = 18446744073709551232#64 ∨ c = 18446744073709551256#64) →
        X.getMem (top + c) = m1.getMem (top + c) ∧ X.getMem (top + (c + 8#64)) = m1.getMem (top + (c + 8#64)) ∧
          X.getMem (top + (c + 16#64)) = m1.getMem (top + (c + 16#64)) := by
      intro c hc
      rcases hc with rfl | rfl <;>
        exact ⟨kS _ (by decide) (by decide), kS _ (by decide) (by decide), kS _ (by decide) (by decide)⟩
    obtain ⟨s0, s8, s16⟩ := hsub _ (.inl rfl)
    obtain ⟨t0, t8, t16⟩ := hsub _ (.inr rfl)
    have hXL' : XL top (LOf regs) fp N0 lv (aOf (LOf regs) lv) X :=
      xl_keep hXL fun c hc => by
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
    have hgX : Ground X (regs .x10) false := by
      unfold Ground
      rw [← hXe, get_slot_hi (by decide) (by omega) htr, keep1_1 _ (Tactic.le_of_toNat (by tn)) fun h => by
        simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.Subspace.byteSize] at h
        omega]
      exact hg
    have halX : (vecLen X (top + 18446744073709551296#64)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv := by
      rw [lA]; exact hal
    have hXBX : ∀ k, (env.next X).toNat + k ≤ (env.next M).toNat + restOf regs m lv →
        XB env top (LOf regs) fp N0 (aOf (LOf regs) lv + FOf (LOf regs) lv) k X := by
      intro k hk
      have hf1 := folds_frame hXB hret1_14 fun b hb => by
        simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.Subspace.byteSize] at hb
        omega
      have hg1 := buf_frame hLv.g.1 hret1_14 fun b hb => by
        simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.Subspace.byteSize] at hb
        omega
      obtain ⟨hn4, hn5⟩ := xb_n0 hXB
      refine xb_keep hXB hLv.g.1 (by rw [nX]; exact hret1_14.1) hk (Nat.le_refl _) (fun j hj => ?_)
        (fun c hc => by
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide))
        fun b h1 h2 => ?_
      · rw [← hXe, get_slot_lo (by decide) (by omega) ?_]
        · exact hf1 j hj
        · have e : (fp + BitVec.ofNat 64 (8 * j)).toNat = fp.toNat + 8 * j := toNat_add_ofNat (by omega)
          rw [e]; omega
      · obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
        rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
          ← Runtime.VecHdrT.vecPtr_eq] at hb
        rw [← hXe, get_slot_lo (by decide) (by omega) ?_]
        · exact hg1 b h1 h2
        · rcases hb with hb | ⟨-, hb, -⟩
          · rw [hb, Nat.mul_zero] at h2; omega
          · unfold Env.Live at hb
            have hle : (vecPtr M (top + 18446744073709551320#64)).toNat +
                80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤ (env.next M).toNat := by
              rw [Nat.mul_comm]; exact hb
            omega
    have hlv := hLv.w.1
    obtain ⟨-, -, -, -, -, -, h128⟩ := xl_get hXL
    have hlen := DeriveConfigW.length_foldsOf (LOf regs)
    have hL30 : LOf regs ≤ 30 := hadm.2.1
    have hrest := rest_split (m := m) hlvL hlq
    first
      | refine hfin _ _ ⟨⟨?_, hXL', hgX, halX, hXBX _ ?_, hGX⟩, by rw [k1152, k1128]; exact hc⟩
      | refine hnf _ _ ⟨⟨?_, hXL', hgX, halX, hXBX _ ?_, hGX⟩, by rw [k1152, k1128]; exact hc⟩
    · unfold BInv
      rw [k1152, k1128, k1144, k1088, kmu]
      obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
      obtain ⟨-, -, -, pS', lS'⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m1
      obtain ⟨-, -, -, pT, lT⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
      obtain ⟨-, -, -, pT', lT'⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m1
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h13.trans pR.symm, h22.trans lR.symm,
        by rw [lR, cR]; exact hfull, h27.trans lA.symm, by rw [k1120, lA, h27],
        VerifyWhirT.vecT_of3 V1 (by rw [nX]) s0 s8 s16, by rw [lS, s16, ← lS']; exact hret1_22,
        by rw [pS, s8, ← pS']; omega, VerifyWhirT.vecT_of3 V2 (by rw [nX]) t0 t8 t16,
        by rw [lT, t16, ← lT']; exact hret1_30, by rw [pT, t8, ← pT']; omega, hRd', hL'⟩
    · rw [hlv, h128] at hc
      have hcv : lv = (foldsOf (LOf regs)).length - 1 ↔
          BitVec.ofNat 64 lv = BitVec.ofNat 64 ((foldsOf (LOf regs)).length - 1) := by
        refine ⟨fun h => by rw [h], fun h => ?_⟩
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact this
      rw [nX, hrest]
      by_cases hl1 : lv + 1 < (foldsOf (LOf regs)).length
      · simp only [aftK, hl1, ↓reduceIte]
        first
          | exact absurd (hcv.2 hc) (by omega)
          | exact Nat.le_trans (Nat.add_le_add_right hsn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
      · simp only [aftK, hl1, ↓reduceIte]
        first
          | exact absurd (hcv.1 (by omega)) hc
          | exact Nat.le_trans (Nat.add_le_add_right hsn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))

end Rv64mc.Proof.Whir.VerifyWhirB
