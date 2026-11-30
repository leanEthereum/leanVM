/-
  Rv64mc.Proof.Keccak.VerifyKeccakB.Last

  `last` in `verify_keccak` with no abort (labels 162 to 214, `VerifyKeccakT.Last`'s parts): the segment's
  `eq_kernel` (one coordinate, two values) into `sp + 0x560`, the depth's dispatch to `segments - 1 = 1` (the bound
  `depth < 25` and the other rungs refuted by `8 < depth ≤ 12`), then the kernel's element `1` (its bounds check
  refuted by the length `2`), the lanes' prefix of `25` (its check refuted by the lanes' `32`), `dot` with `output`
  (`dt_sealedB`: both of `25` elements) and `E::mul`. `headB` composes `VerifyKeccakB.Entry`, `VerifyKeccakB.Weights`
  and these from the prologue's stores (label 14) to label 214.

  ## Main definitions

  * `DtPreB`, `DtPostB`, `D191B`

  ## Main results

  * `dt_sealedB`, `pk_okB`, `pd_okB`, `headB`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Weights

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Keccak.VerifyKeccakT (Ctx BaseM I214 W162 D191 DtPre TrPost EkPre VPost WMem fk_rd vecOk_of
  wmem_keep base_none ownSlice_mono next_slot)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- `dot`'s arguments with no abort, sealed: `DtPre`, the slices of one length. -/
@[irreducible] def DtPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  DtPre env ret top regs m r M' ∧ r .x13 = r .x11

/-- After `dot` with no abort, sealed: `TrPost`, `NEXT` kept, the tag kept. -/
@[irreducible] def DtPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  TrPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat ∧
    m'.getMem (regs .x11) = M'.getMem (regs .x11)

/-- **`dot`'s no-abort contract at a call**, from `DtPreB` to `DtPostB`. -/
theorem dt_sealedB {p : Lprog (Op Reg) Reg} {j needD : Nat} (hdt : DtW env p j needD) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) :
    HoldsT env p j needD (DtPreB env ret top regs m) (DtPostB env ret top regs m) := by
  refine Isa.TContract.mono hdt (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold DtPreB at hcp
    obtain ⟨hcp, e13⟩ := hcp
    unfold DtPre at hcp
    obtain ⟨e2, ho1, ho2, hw1, hw2, -⟩ := hcp
    unfold Multilinear.DotSafeT.PreS
    rw [e2]
    refine ⟨e13, ho1, by rw [← e13]; exact ho2, ?_⟩
    rcases hw1 with h | ⟨h1, h2⟩
    · exact .inl h
    · rcases hw2 with h' | ⟨h1', h2'⟩
      · exact .inl (by rw [← e13]; exact h')
      · exact .inr ⟨h1, h2, by rw [← e13]; exact h1', h2'⟩
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold DtPreB at hcp
    obtain ⟨hcp, -⟩ := hcp
    unfold DtPre at hcp
    obtain ⟨e2, -, -, -, -, hB⟩ := hcp
    have e2' : top' = top + 18446744073709549072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold DtPostB TrPost
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by tn
    obtain ⟨b, k⟩ := base_none hB hlim hf hc hst (fun a h => hf.getMem_above (by omega) h id)
    have ht := tag_lt hC hB hlim
    rw [hsp] at ht
    exact ⟨⟨b, fun a h1 h2 _ => k a (.inr h1)⟩, by have := hP.2; omega, k _ ht⟩

/-- At label 191, after the dispatch: `D191`, `XK` within `kG`, the index `1` in `a0`, the point's `n` (`sp + 0x78`),
    the lanes' `32` (`sp + 0x90`), the weights' `1600` (`s5`), the segment's kernel's `2` (`sp + 0x570`). -/
def D191B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  D191 env ret top regs m R M ∧ XK env regs m (kG (nK regs)) M ∧ (R .x10).toNat = 1 ∧
    (M.getMem (top + 18446744073709549192#64)).toNat = nK regs ∧
    (M.getMem (top + 18446744073709549216#64)).toNat = 32 ∧ (R .x21).toNat = 1600 ∧
    (M.getMem (top + 18446744073709550464#64)).toNat = 2

set_option rv_sym.heap true in
/-- **The segment's `eq_kernel` and the dispatch with no abort** (labels 162 to 191): `eq_kernel(&segment)` (one
    coordinate) into `sp + 0x560`, then the depth's ladder, which reaches label 191 with the index `1` only. -/
theorem pk_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK needP : Nat} (hnK : 2544 + needK ≤ need) (hnP : 2544 + needP ≤ need)
    (hek : OpenB.EkW env p L.eqKernel.idx needK)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (h191 : ∀ R M, D191B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 382, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, W162B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h4, hP, h22, h23, hV⟩, hXK, hWL, h1600⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hek' := ek_sealedB (ret := ret) hek hC hlim hW.top_le h16 (s := 18446744073709550448#64) (k := 1) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 := ⟨h2, h19, h20⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hd1 := hCB.d1
  have hd2 := hCB.d2
  have hfk := fit_kH hCB
  have hX := PLift.up (And.intro hP (And.intro h22 (And.intro h23 (And.intro hV (And.intro hXK
    (And.intro hWL h1600))))))
  clear hP h2 h19 h20 h22 h23 hV hXK hWL h1600
  rv_introT hR
  rv_symT hp stop [382] with [hL, hlim] using [hek', hpb]
  all_goals try (exfalso; bv_omega)
  · unfold EkPreB EkPre
    obtain ⟨hP, -, -, hV, hXK, hWL, -⟩ := hX.down
    have hs := VerifyLayerT.vec_slice hP.2.2.2.1 hnM
    have hpl := VerifyLayerB.vec_placed hP.2.2.2.1 hnM (le_refl _)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs hpl
    have e30 := hP.2.2.2.2.1
    have e28 := hP.2.2.2.2.2.1
    have hl1 := hWL.1
    rw [← e28] at hl1
    rw [← e30, ← e28, hl1] at hpl
    refine ⟨⟨rfl, rfl, ?_, hP.1⟩, BitVec.eq_of_toNat_eq (by
      show (M.getMem (top + 18446744073709549112#64)).toNat = (1#64).toNat
      rw [hl1]; rfl), ?_, .inr (hpl.resolve_left (by decide))⟩
    · show Multilinear.EqKernelT.SliceT env (M.getMem (top + 18446744073709549120#64))
        (M.getMem (top + 18446744073709549112#64)).toNat
      rw [e30, e28]
      rcases hs with h0 | ⟨-, hw, ha⟩
      · exact .inl h0
      · exact .inr ⟨hw, ha⟩
    · have h0 := hXK.1
      obtain ⟨-, -, -, -, -, hkF, -⟩ := k_vals (nK regs) 0
      rw [hkF] at h0
      simp only [Field.ScaledNewB.scaledBudget, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd]
      omega
  · obtain ⟨hP, h22, h23, hV, hXK, hWL, h1600⟩ := hX.down
    unfold LPostB VPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hn1, hl1, hg1⟩ := hret1_16
    simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reducePow] at hl1
    have hn1' := hret1_14.1
    have rk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → c.toNat + 8 ≤ 18446744073709550448 →
        MachineState.getMem m1 (top + c) = M.getMem (top + c) := fun c h1 h2 =>
      fk_rd f1 hlim (by decide) h1 (.inl (by simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega))
    refine h191 _ _ ⟨⟨rfl, rfl, rfl, hP.2.1.2.1, h4, by simp [Tactic.rf], hP.2.2.1, wmem_keep hP b1 hn1' rk,
      by rw [rk _ (by decide) (by decide)]; exact h22, by rw [rk _ (by decide) (by decide)]; exact h23, ?_, v1⟩,
      ⟨?_, ?_⟩, by simp [Tactic.rf], by rw [rk _ (by decide) (by decide)]; exact hWL.2.1,
      by rw [rk _ (by decide) (by decide)]; exact hWL.2.2, h1600, hl1⟩
    · rw [rk _ (by decide) (by decide)]
      exact hV.mono hn1'
    · have h0 := hXK.1
      obtain ⟨-, -, -, -, -, hkF, hkG, -⟩ := k_vals (nK regs) 0
      rw [hkF] at h0
      rw [hkG]
      simp only [Field.ScaledNewB.scaledBudget, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hn1
      omega
    · rw [hg1]; exact hXK.2

set_option rv_sym.heap true in
/-- **`last` with no abort** (labels 191 to 214): the kernel's element `1` (its bounds check refuted by the length
    `2`), the lanes' prefix of `25` (its check refuted by the lanes' `32`), `dot` with `output`, `E::mul`; to
    `I214B`. -/
theorem pd_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM needP needF : Nat} (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnP : 2544 + needP ≤ need) (hnF : 2544 + needF ≤ need)
    (hdt : DtW env p L.dot.idx needD) (hem : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (h214 : ∀ R M, I214B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, D191B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 382, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, h10, h12, hP, h22, h23, hV, hK⟩, hXK, h10n, hl78, hl90, h1600, hkl⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hdt' := dt_sealedB (ret := ret) (regs := regs) (m := m) hdt hC hlim
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧
    R .x27 = regs .x11 ∧ R .x12 = regs .x16 := ⟨h2, h19, h20, h27, h12⟩
  have hnM := hP.1.1.1.2.1
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs00 := hP.1.1.2.2.1
  have hhe := hW.heapEnd_le
  have h23n : (R .x23).toNat = 32 := by rw [h23]; exact hl90
  obtain ⟨hb, hlc, -⟩ := vecOk_of hK
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hb hlc
  have hker : (M.getMem (top + 18446744073709550464#64)).toNat = 0 ∨
      (0x10000000 ≤ (M.getMem (top + 18446744073709550456#64)).toNat ∧
        (M.getMem (top + 18446744073709550456#64)).toNat + 16 * (M.getMem (top + 18446744073709550464#64)).toNat ≤
          env.heapEnd.toNat ∧ (M.getMem (top + 18446744073709550456#64)).toNat % 8 = 0) := by
    rcases hb with hb | ⟨b1, b2, b3⟩
    · left; omega
    · right; unfold Env.Live at b2; exact ⟨b1, by omega, b3⟩
  have hsh : (R .x10 <<< 4).toNat = 16 * (R .x10).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hX := PLift.up (And.intro hP (And.intro h22 (And.intro h23 (And.intro hV (And.intro hXK
    (And.intro hl78 h1600))))))
  clear hP h2 h19 h20 h27 h12 h22 h23 hV hK hb hlc hXK hl78 h1600
  rv_introT hR
  rv_symT hp stop [428] with [hL, hlim] using [hdt', hem, hpb, hsf]
  all_goals try (
    have hlt := BitVec.lt_def.1 hc_1
    rcases hker with h0 | ⟨b1, b2, b3⟩
    · omega
    have ea : (M.getMem (top + 18446744073709550456#64) + R .x10 <<< 4).toNat =
        (M.getMem (top + 18446744073709550456#64)).toNat + 16 * (R .x10).toNat := by
      rw [BitVec.toNat_add, hsh]; omega
    have ea8 : (M.getMem (top + 18446744073709550456#64) + R .x10 <<< 4 + 8#64).toNat =
        (M.getMem (top + 18446744073709550456#64)).toNat + 16 * (R .x10).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), ea]
    first
      | (refine hW.heapObj ?_ ?_ <;> omega)
      | omega)
  · unfold DtPreB DtPre
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat, Nat.reducePow,
      Nat.reduceMod]
    obtain ⟨hP, h22, h23, -⟩ := hX.down
    obtain ⟨lb, ll, -⟩ := vecOk_of hP.2.2.2.2.2.2.2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at lb ll
    rw [h23] at hc
    rw [h22]
    have hlt := BitVec.lt_def.1 hc
    simp only [BitVec.toNat_ofNat] at hlt
    rcases lb with l0 | ⟨l1, l2, l3⟩
    · omega
    unfold Env.Live at l2
    have hsp : (top + 18446744073709549072#64).toNat = top.toNat - 2544 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ho := ownSlice_mono (M := M) (top' := top + 18446744073709549072#64) hC.sO hn0 (by omega)
    rcases ho with ho | ⟨ho1, ho2, ho3⟩
    · omega
    refine ⟨⟨trivial, Multilinear.DotOwnT.owned_of_live (by unfold Env.Live; omega), ho1,
      .inr ⟨.inl ⟨l1, by omega⟩, l3⟩, .inr ⟨ho2, ho3⟩, hP.1⟩, trivial⟩
  · obtain ⟨hP, h22, h23, hV, hXK, hl78, h1600⟩ := hX.down
    unfold DtPostB TrPost at hret3_16
    obtain ⟨⟨b3, f3⟩, hn3, hg3⟩ := hret3_16
    obtain ⟨b4, k4⟩ := base_none b3 hlim hret4_14 hret4_19 hret4_15 keep4_1
    have hg4 := keep4_2 _ (tag_lt hC b3 hlim)
    have rk : ∀ c : Word, 18446744073709549072 ≤ c.toNat → MachineState.getMem m4 (top + c) = M.getMem (top + c) :=
      fun c hc' => by
        have := c.isLt
        have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
        rw [k4 _ (.inr (by omega)), f3 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
    have hn4 : (env.next M).toNat ≤ (env.next m4).toNat := le_trans hret3_14.1 hret4_14.1
    obtain ⟨-, ⟨f1, f2, f3', f4⟩, -, -, -, -, v68, -⟩ := hP
    refine h214 _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ⟨by rw [rk _ (by decide)]; exact f1, by rw [rk _ (by decide)]; exact f2,
      by rw [rk _ (by decide)]; exact f3', by rw [rk _ (by decide)]; exact f4⟩, ?_, ?_, b4⟩, ⟨?_, ?_⟩, ?_, h1600⟩
    · refine VerifyLayerT.vec_keep3 v68 hn4 (rk _ (by decide)) ?_ ?_
      · rw [BitVec.add_assoc]; exact rk _ (by decide)
      · rw [BitVec.add_assoc]; exact rk _ (by decide)
    · rw [rk _ (by decide)]; exact hV.mono hn4
    · have := hXK.1; have := hret4_18; omega
    · rw [hg4, hg3]; exact hXK.2
    · rw [rk _ (by decide)]; exact hl78

/-- **From the prologue's stores to `last` with no abort** (labels 14 to 214): `ent_okB`, `p81B`, `p103B`, the
    weights (`pa_okB`, `wl_loopB`), the segment's kernel and the dispatch (`pk_okB`), `last` (`pd_okB`); errors to
    the epilogue with `PostX` vacuous, else `I214B`. -/
theorem headB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needB needG needS needC needK needA needH needR needBm needP needD needM needF : Nat}
    (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need)
    (hnC : 2544 + needC ≤ need) (hnK : 2544 + needK ≤ need) (hnA : 2544 + needA ≤ need)
    (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need) (hnBm : 2544 + needBm ≤ need)
    (hnP : 2544 + needP ≤ need) (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnF : 2544 + needF ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SasW env p L.samples.idx needS) (hcc : CcW env p L.concat.idx needC)
    (hek : OpenB.EkW env p L.eqKernel.idx needK) (hal : AlW env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hbm : BmW env p L.baseMul.idx needBm) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hdt : DtW env p L.dot.idx needD) (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, I214B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 428, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ :=
  ent_okB env p i L hp hL hnB hnG hgb hgc hstk h16 hW hC hCB hfin
    (p81B env p i L hp hL hnS hnC hsa hcc hstk h16 hW hC hCB
      (p103B env p i L hp hL hnS hnK hsa hek hstk h16 hW hC hCB
        (pa_okB env p i L hp hL hnA hnH hnR hal hhe hrs hstop hstk h16 hW hC hCB fun q R M h =>
          wl_loopB env p i L hp hL hnBm hnP hbm hpb hstop hstk h16 hW hC q
            (pk_okB env p i L hp hL hnK hnP hek hpb hstop hstk h16 hW hC hCB
              (pd_okB env p i L hp hL hnD hnM hnP hnF hdt hmul hpb hsf hstop hstk h16 hW hC hok))
            1600 R M ⟨0, rfl, h⟩)))

end Rv64mc.Proof.Keccak.VerifyKeccakB

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakB.headB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakB.headB
