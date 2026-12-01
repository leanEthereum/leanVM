/-
  Rv64mc.Proof.Layout.CloneFormsFLoop

  `<Vec<Form> as Clone>::clone`'s functional contract (`CloneFormsF.SpecF`): the inner loop (`innerF`, each monomial
  cloned by `<Vec<usize> as Clone>::clone`'s functional contract, each coefficient read from the source), the outer
  loop (`outerF`, each source `Form` read and its terms' block allocated) and the entry (`totalF`), as
  `CloneFormsFreshT`'s with the values of `CloneFormsF`.

  ## Main results

  * `innerF`, `outerF`
  * `totalF`
-/

import Rv64mc.Proof.Layout.CloneFormsF

namespace Rv64mc.Proof.Layout.CloneFormsF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.CloneUsizeF (CloneSpecF)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq post_ok)
open Rv64mc.Proof.Layout.CloneFormsT hiding PostT SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.CloneFormsFreshT hiding SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn CoordsIn)
open Rv64mc.Proof.Layout.SpecExtendFormVals
open Rv64mc.Gen.Alloc.Vec.VecForm.AsClone.Clone (Link tmpl d_c8_d6dfd6bc_words d_c8_51ab739d_words)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The terms cloned and the clones done are kept** by a memory agreeing below `N`, where they all lie. -/
theorem vals_keep {fs : List Form} {f : Form} {D Hw T N N' : Word} {n j t FL : Nat} {M M' : MachineState}
    (hTF : TermsF f (T + BitVec.ofNat 64 (40 * FL)) N T t M) (hd : DF fs D n Hw j M) (ht : t ≤ FL)
    (hT : T.toNat + 40 * FL ≤ N.toNat) (hDH : D.toNat + 24 * n ≤ Hw.toNat) (hH : Hw.toNat ≤ N.toNat) (hj : j ≤ n)
    (hN : N.toNat ≤ N'.toNat) (hk : ∀ b : Word, b.toNat < N.toNat → M'.getMem b = M.getMem b) :
    TermsF f (T + BitVec.ofNat 64 (40 * FL)) N' T t M' ∧ DF fs D n Hw j M' := by
  have := N.isLt
  exact ⟨termsF_keep hTF (by omega) (fun b _ h2 => hk b (by omega)) (fun b _ h2 => hk b h2) hN,
    doneF_keep hd (by omega) (fun b _ h2 => hk b (by omega)) fun b _ h2 => hk b (by omega)⟩

set_option rv_sym.heap true in
/-- **The inner loop**, from its head to the join: `CloneFormsFreshT.inner` with the values, each monomial cloned by
    `clone`'s functional contract. -/
theorem innerF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 176 + needC ≤ need) (hcl : CloneSpecF env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fs : List Form} {lo hi : Word}
    (hk : ∀ r' m', HoldsT.post env (PostF env fs) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hAF : ArgsF env fs lo hi m top regs) {D a T Hw : Word}
    {j k : Nat} {f : Form} (hf : fs[j]? = some f) (ha : a.toNat = (regs .x11).toNat + 24 * j)
    (hjk : j + k + 1 = (regs .x12).toNat) (hFa : FormT env m a) (hFi : FormIn lo hi m a f)
    (hDH : D.toNat + 24 * (regs .x12).toNat ≤ Hw.toNat)
    (h78 : 0 < k → ∀ R M, OInvF env fs m top ret regs D (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ q R M, IInvF env fs m top ret regs D Hw j k a T f q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvF env fs m top ret regs D Hw j k a T f) fun q R M hI ih => ?_
  have hlay := env.layout
  have hJ := joinF hp hL hk hAF hf h78 (Hw := Hw) (j := j) (k := k)
  have hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  obtain ⟨hfl, -, hparts⟩ := formIn_parts hFi
  obtain ⟨hstk, hW, h16, -, -, -, -, -⟩ := id hAF.1
  obtain ⟨t, ⟨⟨hR, h19, h24, h25, h26, h21, h22, sT, s23, hHT, hT2, hT8, hB, hdone, hM, htq, h27, h20, hterms⟩, hC⟩,
    hTF, hd⟩ := id hI
  clear hI
  have := hW.nextAddr_ge
  rcases Nat.eq_zero_or_pos q with hq | hq
  · -- no term left: to the join
    clear hFa
    have hx : R .x21 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h21, hq]; rfl)
    have hft : t = (vecLen m a).toNat := by omega
    rw [← hft] at hTF
    have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * t)) (env.next M) T t M := fun _ => hTF
    have hd' : True → DF fs D (regs .x12).toNat Hw j M := fun _ => hd
    clear hTF hd hparts hAF ih h78 hk hstop
    have hR' := And.intro hR hx
    rv_introT hR'
    rv_symT hp stop [194] with [hL]
    refine hJ _ _ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ hjk ?_ ?_ (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩) hB hDH (by omega) hdone hM
      ?_ hC ?_ (hd' trivial)
    · simp only [Tactic.rf]; rw [h19]; exact ha
    · simpa only [Tactic.rf] using h24
    · simpa only [Tactic.rf] using h25
    · simpa only [Tactic.rf] using s23
    · simp only [Tactic.rf]; rw [h26]; exact hFL40
    · simp only [Tactic.rf]
    · simp only [Tactic.rf]; rw [sT]; exact hHT
    · simp only [Tactic.rf]; rw [sT, h26]; exact hT2
    · simp only [Tactic.rf]; rw [sT]; exact hT8
    · simp only [Tactic.rf]; rw [sT, h26, ← hft]; exact hterms
    · simp only [Tactic.rf]; rw [sT, h26, ← hft]; exact hTF' trivial
    · simp only [Tactic.rf]; rw [h26, ← addr_eq ha]
    · simp only [Tactic.rf]; rw [h26]; exact hfl
  · have hFL : 0 < (vecLen m a).toNat := by omega
    obtain ⟨hP1, hP2, hP8⟩ := hFa.foot.resolve_left (by omega)
    have ht : t < f.terms.length := by omega
    obtain ⟨hsrc, es0, hs1, hs2⟩ := hparts t ht
    have hx : f.terms[t]? = some f.terms[t] := List.getElem?_eq_getElem ht
    have hafter := afterF hp hL hk hAF hf hfl hx hsrc hs1 hs2 (T := T) (q := q) ha hjk hDH hFL40 hP1 hP2 hP8 h78
      (fun R' M' h => ih (q - 1) R' M' (by omega) h)
    have hx27 : R .x27 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
      BitVec.eq_of_toNat_eq (by rw [h27, toNat_add_ofNat (by omega)])
    have hnm := hM.2.1.1
    have hnM := hM.2.1.2.1
    have hW1 := hW.heapEnd_le
    have hSt : env.Static M := hM.2.2.1
    have hcM : M.code = m.code := hM.2.2.2
    have w8 : (R .x27 + 8#64).toNat = (R .x27).toNat + 8 := toNat_add_ofNat (by omega)
    have w16 : (R .x27 + 16#64).toNat = (R .x27).toNat + 16 := toNat_add_ofNat (by omega)
    have ag : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb =>
      hM.2.1.getMem_below_next (by omega) hb id
    have hBt : BufT env M (M.getMem (R .x27 + 16#64)) (M.getMem (R .x27 + 8#64)) 8 := by
      have hv := (vecT_buf (hFa.2 t (by omega))).1
      rw [← hx27, vecLen_eq, vecPtr_eq] at hv
      rw [ag _ (by omega), ag _ (by omega)]
      exact hv.mono hnm
    obtain ⟨b1, b2, b3⟩ := hB
    have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
    rw [← hx27] at hsrc
    have hS := src_of (S := top + 18446744073709551472#64) hsrc (by omega) (by omega) (hAF.keep hM)
      (by rw [e144]; have := hAF.2.2.2; omega)
    have hS' : True → WordsAt M (M.getMem (R .x27 + 8#64)) (f.terms[t].1.map (BitVec.ofNat 64)) ∧
        (M.getMem (R .x27 + 16#64)).toNat = (f.terms[t].1.map (BitVec.ofNat 64)).length ∧
        ((f.terms[t].1.map (BitVec.ofNat 64)).length = 0 ∨
          (M.getMem (R .x27 + 8#64)).toNat + 8 * (f.terms[t].1.map (BitVec.ofNat 64)).length ≤
            (top + 18446744073709551472#64).toNat ∨
          (top + 18446744073709551472#64).toNat + 24 ≤ (M.getMem (R .x27 + 8#64)).toNat) ∧
        f.terms[t].1.length < 2 ^ 63 := fun _ => ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.2.2⟩
    have hTF' : True → TermsF f (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)) (env.next M) T t M := fun _ => hTF
    have hd' : True → DF fs D (regs .x12).toNat Hw j M := fun _ => hd
    clear hFa ag hS hsrc hTF hd hparts hAF ih h78 hk hx27 hs1 hs2 es0
    rv_introT hR
    rv_symT hp stop [144, 194] with [hL] using [hcl (f.terms[t].1.map (BitVec.ofNat 64))]
    · exact absurd (congrArg BitVec.toNat hc) (by rw [h21]; simp only [BitVec.toNat_ofNat]; omega)
    · obtain ⟨g1, g2, g3, -⟩ := hS' trivial
      exact Runtime.CloneUsizeF.src_intro g1 g2 g3
    · -- after the clone
      obtain ⟨-, g2, -, hlt⟩ := hS' trivial
      have e168 := es (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
      have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      obtain ⟨hM1, hn1, hk1⟩ := call_keep hstk hM hret1_14 hret1_15 hret1_25 (fun b hb => by
        obtain ⟨h1, h2⟩ := hb
        change (top + 18446744073709551472#64).toNat ≤ b.toNat at h1
        change b.toNat < (top + 18446744073709551472#64).toNat + 24 at h2
        omega) keep1_2
      have hd1 := Runtime.CloneUsizeF.dst_elim hret1_24
      simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hd1
      have eL : (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat)).toNat = T.toNat + 40 * (vecLen m a).toNat :=
        toNat_add_ofNat (by omega)
      have hC1 : CloneAt m1 (top + 18446744073709551472#64) (T + BitVec.ofNat 64 (40 * (vecLen m a).toNat))
          (env.next m1) f.terms[t].1 := by
        refine cloneAt_of hd1.1 hd1.2 hret1_22 (by rw [g2, List.length_map]) hlt (hret1_23.imp id fun h => ?_)
        unfold Env.Fresh at h
        exact ⟨by omega, h.2⟩
      have hv := vals_keep (hTF' trivial) (hd' trivial) (by omega) hT2 hDH (by omega) (by omega) hn1
        fun b hb => hk1 b (.inl hb) (.inl (by omega))
      refine hafter _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ h19 h24 h25 h26 h21 h22 h27 h20 htq hq ?_ ?_ hHT (by omega) hT8
        ⟨b1, by omega, b3⟩ ?_ hM1 ?_ ?_ ?_ ?_ ?_ hC1
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact sT
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact s23
      · exact DoneT.keep hdone (by omega) (by omega) hn1 fun b hb => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact TermsT.keep hterms (by omega) hn1 fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      · exact hC.keep (by omega) fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact hv.1
      · exact hv.2

end Rv64mc.Proof.Layout.CloneFormsF
