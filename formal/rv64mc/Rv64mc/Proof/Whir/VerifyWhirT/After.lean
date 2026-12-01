/-
  Rv64mc.Proof.Whir.VerifyWhirT.After

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 5: after a level's rounds (template steps 241 to 259,
  program counters 482 to 518): `Subspace::new(mu)` into the slot `sp + 0x140`, `mu` spilled at `sp + 0x120`, the
  query loop's shifts computed, and the final-level test, to the non-final level (pc 520) or the final one (pc 1298).

  ## Main definitions

  * `BInv`: the state at both exits

  ## Main results

  * `sn_mem`: the level's facts across `Subspace::new` and the spill
  * `sn_ok`: steps 241 to 259
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundL
import Rv64mc.Proof.Whir.SubspaceNewT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A level after its rounds** (steps 260 and 649): the level `x12` (`sp + 0xf0`), the last level's index `x18`
    (`sp + 0xd8`), the fold count `x11`, `x13 = 1`, `x10` (`2` past level `0`, else `1`), the shifts `x9`, `x8`; the
    rounds' pointer `x26` and length `x22`, full; `alphas`' length `x27`; `mu` at `sp + 0x120`; the subspace's two
    vectors of `mu + 1` elements at `sp + 0x140` and `sp + 0x158`, allocated since the entry; `RdW`, `LvM`. -/
def BInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x12 = X.getMem (top + 18446744073709551152#64) ∧ R .x18 = X.getMem (top + 18446744073709551128#64) ∧
    R .x11 = X.getMem (top + 18446744073709551144#64) ∧ R .x13 = 1#64 ∧
    R .x10 = BinOp.ult.eval 0#64 (X.getMem (top + 18446744073709551152#64)) + 1#64 ∧
    R .x9 = R .x10 <<< (X.getMem (top + 18446744073709551144#64) &&& 63#64).toNat ∧
    R .x8 = 1#64 <<<
      (X.getMem (top + 18446744073709551200#64) + X.getMem (top + 18446744073709551088#64) &&& 63#64).toNat ∧
    R .x26 = vecPtr X (top + 18446744073709551344#64) ∧ R .x22 = vecLen X (top + 18446744073709551344#64) ∧
    vecLen X (top + 18446744073709551344#64) = vecCap X (top + 18446744073709551344#64) ∧
    R .x27 = vecLen X (top + 18446744073709551296#64) ∧
    X.getMem (top + 18446744073709551200#64) =
      X.getMem (top + 18446744073709551120#64) - vecLen X (top + 18446744073709551296#64) ∧
    VecT env X (top + 18446744073709551232#64) 8 ∧
    (vecLen X (top + 18446744073709551232#64)).toNat = (X.getMem (top + 18446744073709551200#64)).toNat + 1 ∧
    (env.next m).toNat ≤ (vecPtr X (top + 18446744073709551232#64)).toNat ∧
    VecT env X (top + 18446744073709551256#64) 8 ∧
    (vecLen X (top + 18446744073709551256#64)).toNat = (X.getMem (top + 18446744073709551200#64)).toNat + 1 ∧
    (env.next m).toNat ≤ (vecPtr X (top + 18446744073709551256#64)).toNat ∧
    RdW top lv X ∧ LvM env ret top regs m lv X

/-- A word of `Subspace::new`'s slot lies in the round loop's scratch. -/
theorem in_scr {t a : Nat} (h : t ≤ a + 384 ∧ a + 336 < t) : t - 440 ≤ a ∧ a < t - 320 := by omega

/-- A word of `Subspace::new`'s slot lies in the frame below the saved slots. -/
theorem in_fr {t a : Nat} (h : t ≤ a + 384 ∧ a + 336 < t) : t - 704 ≤ a ∧ a + 104 < t := by omega

/-- A level word outside the round loop's scratch is not the spill `sp + 0x120`. -/
theorem ne_sp {t a : Nat} (h3 : ¬ (t - 440 ≤ a ∧ a < t - 320)) (e : a + 416 = t) : False := by
  omega

/-- **The level's facts across `Subspace::new`** (writing at most its slot `[sp + 0x140, sp + 0x170)`) and the spill
    of `v` at `sp + 0x120`: `LvM`, `RdW`, the frame words outside the slot and the spill kept, the slot's words
    those after the call. -/
theorem sn_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m M m1 Z : MachineState} {lv : Nat}
    {out' : Word → Prop} {v : Word} (hLv : LvM env ret top regs m lv M) (hRd : RdW top lv M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M m1) (hc : m1.code = M.code) (hs : env.Static m1)
    (hout : ∀ a, out' a → top.toNat ≤ a.toNat + 384 ∧ a.toNat + 336 < top.toNat)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → m1.getMem a = M.getMem a)
    (hZ : Z = m1.setMem (top + 18446744073709551200#64) v) :
    LvM env ret top regs m lv Z ∧ RdW top lv Z ∧ env.next Z = env.next m1 ∧
      (∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551200 →
        (c.toNat < 18446744073709551232 ∨ 18446744073709551280 ≤ c.toNat) →
        Z.getMem (top + c) = M.getMem (top + c)) ∧
      (∀ c : Word, 18446744073709551232 ≤ c.toNat → c.toNat < 18446744073709551280 →
        Z.getMem (top + c) = m1.getMem (top + c)) ∧ Z.getMem (top + 18446744073709551200#64) = v := by
  have hlay := env.layout
  have hn0 := hLv.base.1.1.1
  have hnM := hLv.base.1.1.2.1
  have hT := tr_frame hLv.base hO0 (by tn) (by omega) hf fun a ha => by have := hout a ha; omega
  obtain ⟨b1, rd1⟩ := base_call hLv.base hlim htr hro hf hc hs (fun a ha => .inl (in_fr (hout a ha))) hk
    hT.1 hT.2
  have hL1 := lvm_keep hLv b1 hf.1 (by omega)
    (fun a h1 h2 h3 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => h3 (in_scr (hout a ho)))
    (glued_rd hLv hO0 (by omega) hf fun a ho => .inl (by have := hout a ho; omega))
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  obtain ⟨b2, n2⟩ := base_slot b1 hO0 hlim hnx (a := top + 18446744073709551200#64) (v := v) (by tn) (by tn)
  have e200 : (top + 18446744073709551200#64).toNat + 416 = top.toNat := by tn
  subst hZ
  have kS : ∀ a : Word, a ≠ top + 18446744073709551200#64 →
      (m1.setMem (top + 18446744073709551200#64) v).getMem a = m1.getMem a := fun a h =>
    MachineState.getMem_setMem_ne h
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551200 →
      (c.toNat < 18446744073709551232 ∨ 18446744073709551280 ≤ c.toNat) →
      (m1.setMem (top + 18446744073709551200#64) v).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e : (top + c).toNat + 18446744073709551616 = top.toNat + c.toNat := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    rw [kS _ (Tactic.ne_of_toNat (by omega))]
    exact rd1 _ (by omega) fun ho => by have := hout _ ho; omega
  have hL2 := lvm_keep hL1 b2 (by rw [n2]) (by omega)
    (fun a h1 h2 h3 => kS a (Tactic.ne_of_toNat (by intro h; exact ne_sp h3 (by omega))))
    (fun b h1 h2 => by
      have hgl := hL1.g.1.2.1.2.2.1
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hgl
      have hn1 := hL1.base.1.1.2.1
      rcases hgl with h | ⟨-, h, -⟩
      · omega
      · unfold Env.Live at h
        exact kS b (Tactic.ne_of_toNat (by omega)))
  refine ⟨hL2, ⟨?_, ?_⟩, n2, kF, fun c h1 h2 => kS _ (Tactic.ne_of_toNat ?_), MachineState.getMem_setMem_eq⟩
  · rw [kF _ (by decide) (by decide) (by decide)]; exact hRd.1
  · obtain ⟨-, -, cZ, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64
      (m1.setMem (top + 18446744073709551200#64) v)
    obtain ⟨-, -, cM, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
    rw [cZ, kF _ (by decide) (by decide) (by decide), kF _ (by decide) (by decide) (by decide), ← cM]
    exact hRd.2
  · have e : (top + c).toNat + 18446744073709551616 = top.toNat + c.toNat := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    omega

set_option rv_sym.heap true in
/-- **After a level's rounds** (steps 241 to 259): `Subspace::new(mu)`, the spill of `mu`, the shifts, and the
    final-level test: to the final level (pc 1298) or the non-final one (pc 520), with `BInv`. -/
theorem sn_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need)
    (hsn : SubspaceNewT.specT env p L.new.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hfin : ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩)
    (hnf : ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) ≠ X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, AInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h27, h13, h22, hfull, hRd, hLv⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre hB
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h13 (And.intro h22 hfull)))))
  clear hLv hRd h27 h13 h22 hfull
  rv_symT hp stop [520, 1298] with [hL, hlim] using [hsn]
  all_goals
    obtain ⟨hLv, hRd, h27, h13, h22, hfull⟩ := hX.down
    have e232 : (top + 18446744073709551232#64).toNat + 384 = top.toNat := by tn
    have e24 : top + 18446744073709551232#64 + 24#64 = top + 18446744073709551256#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e24] at hret1_24 hret1_25 hret1_26 hret1_27 hret1_28 hret1_29 hret1_30 hret1_31
    have V1 : VecT env m1 (top + 18446744073709551232#64) 8 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have V2 : VecT env m1 (top + 18446744073709551256#64) 8 :=
      ⟨hret1_24, ⟨hret1_25, hret1_26, hret1_27, hret1_28⟩, hret1_29⟩
    gen_mem
    obtain ⟨hL', hRd', nX, kF, kS, kmu⟩ := sn_mem (Z := X) hLv hRd hO0 hlim htr hro hret1_14 hret1_32 hret1_15
      (fun a ha => by
        simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.Subspace.byteSize] at ha
        omega) keep1_1 hXe.symm
    have k1152 := kF 18446744073709551152#64 (by decide) (by decide) (by decide)
    have k1128 := kF 18446744073709551128#64 (by decide) (by decide) (by decide)
    have k1144 := kF 18446744073709551144#64 (by decide) (by decide) (by decide)
    have k1088 := kF 18446744073709551088#64 (by decide) (by decide) (by decide)
    have k1120 := kF 18446744073709551120#64 (by decide) (by decide) (by decide)
    have hd : ∀ c : Word, (c = 18446744073709551344#64 ∨ c = 18446744073709551296#64) →
        vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
          vecLen X (top + c) = vecLen M (top + c) := by
      intro c hc
      obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
      obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
      rw [cX, cM, pX, pM, lX, lM]
      rcases hc with rfl | rfl <;>
        exact ⟨kF _ (by decide) (by decide) (by decide), kF _ (by decide) (by decide) (by decide),
          kF _ (by decide) (by decide) (by decide)⟩
    obtain ⟨cR, pR, lR⟩ := hd _ (.inl rfl)
    obtain ⟨-, -, lA⟩ := hd _ (.inr rfl)
    have hsub : ∀ c : Word, (c = 18446744073709551232#64 ∨ c = 18446744073709551256#64) →
        X.getMem (top + c) = m1.getMem (top + c) ∧ X.getMem (top + (c + 8#64)) = m1.getMem (top + (c + 8#64)) ∧
          X.getMem (top + (c + 16#64)) = m1.getMem (top + (c + 16#64)) := by
      intro c hc
      rcases hc with rfl | rfl <;>
        exact ⟨kS _ (by decide) (by decide), kS _ (by decide) (by decide), kS _ (by decide) (by decide)⟩
    obtain ⟨s0, s8, s16⟩ := hsub _ (.inl rfl)
    obtain ⟨t0, t8, t16⟩ := hsub _ (.inr rfl)
    first
      | refine hfin _ _ ⟨?_, by rw [k1152, k1128]; exact hc⟩
      | refine hnf _ _ ⟨?_, by rw [k1152, k1128]; exact hc⟩
    unfold BInv
    rw [k1152, k1128, k1144, k1088, kmu]
    obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 X
    obtain ⟨-, -, -, pS', lS'⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 m1
    obtain ⟨-, -, -, pT, lT⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 X
    obtain ⟨-, -, -, pT', lT'⟩ := Runtime.SavedT.hdr_at top 18446744073709551256#64 m1
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h13.trans pR.symm, h22.trans lR.symm,
      by rw [lR, cR]; exact hfull, h27.trans lA.symm, by rw [k1120, lA, h27],
      vecT_of3 V1 (by rw [nX]) s0 s8 s16, by rw [lS, s16, ← lS']; exact hret1_22,
      by rw [pS, s8, ← pS']; omega, vecT_of3 V2 (by rw [nX]) t0 t8 t16, by rw [lT, t16, ← lT']; exact hret1_30,
      by rw [pT, t8, ← pT']; omega, hRd', hL'⟩

end Rv64mc.Proof.Whir.VerifyWhirT
