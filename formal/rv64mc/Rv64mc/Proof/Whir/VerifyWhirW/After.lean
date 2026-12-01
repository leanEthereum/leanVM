/-
  Rv64mc.Proof.Whir.VerifyWhirW.After

  After a level's rounds in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template steps
  241 to 259), the twin of `VerifyWhirB.sn_okB`: from `AInvF` to `BFF` (the final level) or `BMF` (a non-final one).
  This file holds its pieces: `Subspace::new`'s functional form (`SnF`, its contract `Subspace.newSpec` with `SnW`),
  the tail split at `Subspace::new` (`run_tail`, from `levelTail_eq`), the run kept across a call (`runAt_call`), the
  three vectors' buffers below `NEXT` (`bufBelow_of`), the subspace kept (`subAt_keep`), and the part itself
  (`sn_okF`): the block length in `x8` (step 255) from `mu` and the rate word at `sp + 0xb0`, which `AInvF` carries
  since the level's start (step 65), as the mirror's `1 <<< ((mu + rate) % 64)` (`bl_word`).

  ## Main definitions

  * `SnS`, `SnQ`, `SnF`

  ## Main results

  * `snF_of`, `snF_ofT`, `run_tail`, `runAt_call`, `buf_le`, `bufBelow_of`, `wvec_fresh`, `subAt_keep`, `bl_word`,
    `sn_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.After
import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundN
import Rv64mc.Proof.Whir.SubspaceNewW

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirB
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (AInv BInv sn_mem)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `Subspace::new`'s functional form -/

/-- `Subspace::new`'s functional precondition, sealed for the executor. -/
@[irreducible] def SnS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Subspace.NewPre env regs m

/-- `Subspace::new`'s functional postcondition, sealed for the executor. -/
@[irreducible] def SnQ (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Subspace.NewPost env regs m r' m'

/-- **`Subspace::new` with no abort and its value**: `SnW` with the functional contract. -/
def SnF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => SubspaceNewB.PreB env regs m ∧ SnS env regs m)
    (fun regs m r' m' => (SubspaceNewT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + SubspaceNewB.snBudget regs m) ∧ SnQ env regs m r' m')
    (Spec.Whir.SretOut Layouts.Subspace.byteSize)

theorem snF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : SnW env p i need)
    (hs : Subspace.newSpec env p i need) : SnF env p i need := by
  unfold SnF SnS SnQ; exact hB.of_holds hs

/-- `SnF` from `SnW` and `Subspace::new`'s functional total contract (`SubspaceNewW.FnT`, the table's form). -/
theorem snF_ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : SnW env p i need)
    (hF : SubspaceNewW.FnT env p i need) : SnF env p i need := by
  unfold SnF SnS SnQ
  exact (hB.and_both hF).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨hP, hA⟩, hal⟩, hw⟩ => ⟨⟨he, hs', hst, hn, ⟨hP, hP.1⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hR⟩, hc⟩ => ⟨⟨ha, hf, hs, hR.1, hR.2.2⟩, hc⟩) fun _ _ _ _ _ _ _ h => h


/-! ## The level's tail -/

/-- **The tail after the rounds**: `Subspace::new(mu)`'s subspace, then the mirror's branch. -/
theorem run_tail {regs : Reg → Word} {cfg : Model.WhirConfigRust} {basis : List E → Option E} {lv rate : Nat}
    {rest : List (ℕ × ℕ)} {s : Model.WhirLocals} {c : E} {al : List E} {rs : List FoldRound}
    {sub : Model.SubspaceRust} (hs : Model.SubspaceRust.new (LOf regs - al.length) = some sub) :
    tailOf regs cfg basis lv rate rest s (c, al, rs) =
      if lv = cfg.folds.length - 1 then fTail (lvd regs cfg basis lv rate rest s c al rs sub)
      else mTail (lvd regs cfg basis lv rate rest s c al rs sub) := by
  show levelTail _ _ _ _ _ _ _ _ _ = _
  rw [levelTail_eq, hs]; rfl

/-- **The run kept across a call** writing neither the heap below `NEXT` nor at or above the stack top. -/
theorem runAt_call {env : Env} {M X : MachineState} {top a : Word} {G : Option (Unit × Model.TState)}
    {k : Model.TM Unit} (h : RunAt env M a G k) (hO : OwnedT env M top a) (hH : HeapKept env M X)
    (hk : ∀ y : Word, top.toNat ≤ y.toNat → X.getMem y = M.getMem y) : RunAt env X a G k := by
  obtain ⟨tk, hG, ht⟩ := h
  have hq : Keeps M X (M.getMem (a + 328#64)) Layouts.Proof.byteSize := by
    rcases hO.2.1 with h1 | h1
    · exact hH.keeps h1
    · exact fun y hy => hk y (by unfold InRange at hy; omega)
  have ha := hO.1.1
  refine ⟨tk, hG, ht.keep hO.1.2 (fun y hy => ?_) hq hH⟩
  rcases ha with ha | ha
  · exact hH.2 y (by unfold InRange at hy; simp only [Layouts.Transcript.byteSize] at ha hy; omega)
  · exact hk y (by unfold InRange at hy; omega)

/-- A vector's buffer lies below `NEXT`, or it has no capacity. -/
theorem buf_le {env : Env} {M : MachineState} {h : Word} {s : Nat} (hV : VecT env M h s) :
    vecCap M h = 0#64 ∨ (vecPtr M h).toNat + s * (vecCap M h).toNat ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb', -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb'
  rcases hb' with h0 | ⟨-, hl, -⟩
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · unfold Env.Live at hl; rw [Nat.mul_comm]; exact .inr hl

/-- **The three buffers below `nb`**, `NEXT` at most `nb`, their headers read alike. -/
theorem bufBelow_of {env : Env} {M X : MachineState} {top : Word} {nb : Nat} (vA : VecT env M (hA top) 16)
    (vR : VecT env M (hR top) 32) (vG : VecT env M (hG top) 80) (hn : (env.next M).toNat ≤ nb)
    (cA : vecCap X (hA top) = vecCap M (hA top)) (pA : vecPtr X (hA top) = vecPtr M (hA top))
    (cR : vecCap X (hR top) = vecCap M (hR top)) (pR : vecPtr X (hR top) = vecPtr M (hR top))
    (cG : vecCap X (hG top) = vecCap M (hG top)) (pG : vecPtr X (hG top) = vecPtr M (hG top)) :
    BufBelow X top nb := by
  unfold BufBelow
  rw [cA, pA, cR, pR, cG, pG]
  refine ⟨(buf_le vA).imp_right fun h => ?_, (buf_le vR).imp_right fun h => ?_,
    (buf_le vG).imp_right fun h => ?_⟩ <;> omega

/-- **A fresh vector of at least one word is a live one.** -/
theorem wvec_fresh {env : Env} {m m' : MachineState} {a : Word} {ws : List Word} (h : FreshVecW env m m' a ws)
    (hne : 0 < ws.length) : WVecAt env m' a ws := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have := hv.len_le
  refine ⟨ptr, cap, hv, ?_⟩
  rcases hf with h0 | ⟨-, h2⟩
  · omega
  · unfold Env.Live; simp only [Layouts.K.byteSize] at h2 ⊢; omega

/-- **A subspace kept** by a memory keeping the heap and its 48 bytes. -/
theorem subAt_keep {env : Env} {a : Word} {s : Model.SubspaceRust} {M X : MachineState}
    (hv : Subspace.SubspaceAt env M a s) (hk : HeapKept env M X) (ha : a.toNat + 48 < 2 ^ 64)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → X.getMem b = M.getMem b) :
    Subspace.SubspaceAt env X a s := by
  have e0 : (a + BitVec.ofNat 64 Layouts.Subspace.roots).toNat = a.toNat :=
    toNat_add_ofNat (by simp only [Layouts.Subspace.roots]; omega)
  have e24 : (a + BitVec.ofNat 64 Layouts.Subspace.inverses).toNat = a.toNat + 24 :=
    toNat_add_ofNat (by simp only [Layouts.Subspace.inverses]; omega)
  refine ⟨LiveVecAt.keep' hk hv.1 (by rw [e0]; simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb => ?_) fun _ hl hw => keepWords hk hw hl,
    LiveVecAt.keep' hk hv.2 (by rw [e24]; simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb => ?_) fun _ hl hw => keepWords hk hw hl⟩
  · unfold InRange at hb; rw [e0] at hb; simp only [Layouts.Vec.byteSize] at hb; exact hs b (by omega) (by omega)
  · unfold InRange at hb; rw [e24] at hb; simp only [Layouts.Vec.byteSize] at hb; exact hs b (by omega) (by omega)

/-- **The block length** `1 << ((mu + rate) & 63)` (step 255) from `mu`'s and the rate's words. -/
theorem bl_word {w v : Word} {mu rate : Nat} (hw : w.toNat = mu) (hv : v = BitVec.ofNat 64 rate) :
    (1#64 : Word) <<< ((w + v) &&& 63#64).toNat = 1#64 <<< ((mu + rate) % 64) := by
  congr 1
  rw [hv, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, hw,
    show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem ne_416 {t a : Nat} (ht : 704 ≤ t) (h : t - 336 ≤ a) : a ≠ t - 416 := by omega

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **After a level's rounds with values** (steps 241 to 259): `sn_okB` with the level's tail split at
    `Subspace::new`, its subspace in the slot `sp + 0x140`, and the mirror's branch the code's: to the final level
    (pc 1298) with `BFF` or the non-final one (pc 520) with `BMF`. -/
theorem sn_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hsn : SnF env p L.new.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hfin : ∀ R X, BFF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩)
    (hnf : ∀ R X, BMF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, AInvF env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h19, h27, h13, h22, hfull, hRd, hLv⟩, hXL, hg, hal, hXB, hGL⟩, s, rate, rest', c, al, rs,
    hRdF, hRun, h25, hc2, hrt⟩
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
  have hm64 : muOf regs lv < 64 := by have h30 : LOf regs ≤ 30 := hadm.2.1; unfold muOf; omega
  have h704 : 704 ≤ top.toNat := by omega
  have hP := PLift.up hpre
  clear hpre hB
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h13 (And.intro h22 (And.intro hfull
    (And.intro hXL (And.intro hg (And.intro hal (And.intro hXB hGL))))))))))
  have hF := PLift.up (And.intro hRdF (And.intro hRun (And.intro h25 (And.intro hc2 hrt))))
  clear hLv hRd h27 h13 h22 hfull hXL hg hal hXB hGL hRdF hRun h25 hc2 hrt
  rv_symT hp stop [520, 1298] with [hL, hlim] using [hsn]
  · rw [snN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hmu)]
    exact hsnf
  · have e1 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    have e2 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
    unfold SnS Subspace.NewPre Env.Owned
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Layouts.Subspace.byteSize]
    rw [e1, e2, hmu]
    exact ⟨⟨.inr (by omega), by omega⟩, hm64⟩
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
    -- the subspace `Subspace::new(mu)` leaves in its slot
    have e2 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
    have hout : ∀ a, Spec.Whir.SretOut Layouts.Subspace.byteSize (updReg (Tactic.rf (R Reg.x0) L.s12.hi
        (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7)
        (M.getMem (top + 18446744073709551120#64) - R Reg.x27) (R Reg.x9) (top + 18446744073709551232#64)
        (M.getMem (top + 18446744073709551120#64) - R Reg.x27) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15)
        (R Reg.x16) (R Reg.x17) (R Reg.x18) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22)
        (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x13) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
        Reg.x1 (L.base + 992#64)) M a → top.toNat - 384 ≤ a.toNat ∧ a.toNat < top.toNat - 336 := fun a ha => by
      simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Subspace.byteSize, e2] at ha
      omega
    have hQ1 := hret1_33
    unfold SnQ Subspace.NewPost at hQ1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hQ1
    rw [hmu] at hQ1
    have hsub := hQ1 _ (Model.SubspaceRust.new_eq hm64)
    have hS1 : Subspace.SubspaceAt env m1 (top + 18446744073709551232#64)
        ⟨subspaceRoots (muOf regs lv), (subspaceRoots (muOf regs lv)).map Model.kInvK⟩ :=
      ⟨wvec_fresh hsub.1 (by simp [subspaceRoots, kWords]), wvec_fresh hsub.2 (by simp [subspaceRoots, kWords])⟩
    have hH1 : HeapKept env M m1 := HeapKept.of_frame hret1_14 hnM fun b hb => by have := hout b hb; omega
    clear hQ1 hsub hret1_33
    gen_mem
    obtain ⟨hL', hRd', nX, kF, kS, kmu⟩ := sn_mem (Z := X) hLv hRd hO0 hlim htr hro hret1_14 hret1_34 hret1_15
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
    obtain ⟨cA, pA, lA⟩ := hd _ (.inr (.inl rfl))
    obtain ⟨cG, pG, lG⟩ := hd _ (.inr (.inr rfl))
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
    -- the values: the frame words outside the slot and the spill, the words at or above `top`
    obtain ⟨hRdF, hRun, h25, hc2, hrt⟩ := hF.down
    have e1200 : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    have hfr : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat ≠ top.toNat - 416 →
        (a.toNat < top.toNat - 384 ∨ top.toNat - 336 ≤ a.toNat) → X.getMem a = M.getMem a := fun a h1 h2 h3 => by
      rw [← hXe, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact keep1_2 a (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) fun ho => by
        have := hout a ho; omega
    have hab : ∀ a : Word, top.toNat - 336 ≤ a.toNat → X.getMem a = M.getMem a := fun a h1 =>
      hfr a ((Nat.sub_le_sub_left (by decide) _).trans h1) (ne_416 h704 h1) (.inr h1)
    have hHX : HeapKept env M X := by
      rw [← hXe]; exact Proof.Transcript.heapKept_store hH1 (Nat.le_refl _) (by omega) hnM
    have hRdX := rdF_keep hRdF hLv.aV hLv.rV hLv.g.1 hHX (by omega)
      (fun a h1 _ => hab a ((Nat.sub_le_sub_left (by decide) _).trans h1))
      (fun y h1 _ => hab y ((Nat.sub_le _ _).trans (hro.trans h1))) hP.down.2.2.2.2.2.1
      (hfr _ (by tn) (by tn) (.inl (by tn)))
    have hc2X : X.getMem (c2Slot top) = (Model.limbs c).2 := by
      have e : (c2Slot top).toNat = top.toNat - 392 := by unfold c2Slot; tn
      rw [hfr _ (by omega) (by omega) (.inl (by omega))]; exact hc2
    have hBX : BufBelow X top (env.next X).toNat :=
      bufBelow_of hLv.aV hLv.rV hLv.g.1 hHX.1 cA pA cR pR cG pG
    have hSX : Subspace.SubspaceAt env X (top + 18446744073709551232#64)
        ⟨subspaceRoots (muOf regs lv), (subspaceRoots (muOf regs lv)).map Model.kInvK⟩ := by
      refine subAt_keep hS1 ?_ (by omega) fun b h1 h2 => ?_
      · rw [← hXe]; exact Proof.Transcript.heapKept_store Proof.Transcript.heapKept_refl (Nat.le_refl _) (by omega)
          (by omega)
      · rw [← hXe, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hall : al.length = aOf (LOf regs) lv + FOf (LOf regs) lv := by
      rw [← hRdF.2.1.1]; exact hal
    have hnew : Model.SubspaceRust.new (LOf regs - al.length) =
        some ⟨subspaceRoots (muOf regs lv), (subspaceRoots (muOf regs lv)).map Model.kInvK⟩ := by
      rw [hall]; exact Model.SubspaceRust.new_eq hm64
    have hRunX := runAt_call hRun hLv.base.2.2.1 hHX fun y hy => hab y ((Nat.sub_le _ _).trans hy)
    rw [run_tail hnew] at hRunX
    have hLvC := And.intro hRdX (And.intro hc2X hBX)
    have hfold : cfg.folds = foldsOf (LOf regs) := (DeriveConfigW.shape hcfg).1
    have hcv : lv = cfg.folds.length - 1 ↔
        BitVec.ofNat 64 lv = BitVec.ofNat 64 ((foldsOf (LOf regs)).length - 1) := by
      rw [hfold]
      refine ⟨fun h => by rw [h], fun h => ?_⟩
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    have hc' := hc
    rw [hlv, h128] at hc'
    have hx8 : (1#64 : Word) <<< ((M.getMem (top + 18446744073709551120#64) - R .x27 +
        M.getMem (rtSlot top)) &&& 63#64).toNat = 1#64 <<< ((LOf regs - al.length + rate) % 64) := by
      rw [bl_word hmu hrt, hall]
    first
      | refine hfin _ _ ⟨⟨⟨?_, hXL', hgX, halX, hXBX _ ?_, hGX⟩, by rw [k1152, k1128]; exact hc⟩, s, rate,
          rest', c, al, rs, _, hLvC, ⟨hnew, hSX⟩, h25,
          by simp only [Tactic.rf]; exact hx8,
          by simpa only [eq_true (hcv.2 hc'), ↓reduceIte] using hRunX⟩
      | refine hnf _ _ ⟨⟨⟨?_, hXL', hgX, halX, hXBX _ ?_, hGX⟩, by rw [k1152, k1128]; exact hc⟩, s, rate,
          rest', c, al, rs, _, hLvC, ⟨hnew, hSX⟩, h25,
          by simp only [Tactic.rf]; exact hx8,
          by simpa only [eq_false fun h => hc' (hcv.1 h), ↓reduceIte] using hRunX⟩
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
    · rw [nX, hrest]
      by_cases hl1 : lv + 1 < (foldsOf (LOf regs)).length
      · simp only [aftK, hl1, ↓reduceIte]
        first
          | exact absurd (hcv.2 hc') (by rw [hfold]; omega)
          | exact Nat.le_trans (Nat.add_le_add_right hsn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
      · simp only [aftK, hl1, ↓reduceIte]
        first
          | exact absurd (hcv.1 (by rw [hfold]; omega)) hc'
          | exact Nat.le_trans (Nat.add_le_add_right hsn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))

end Rv64mc.Proof.Whir.VerifyWhirW
