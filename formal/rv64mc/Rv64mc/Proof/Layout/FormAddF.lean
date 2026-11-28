/-
  Rv64mc.Proof.Layout.FormAddF

  `<Form as Add>::add(self, other)` computes `Model.addRust`: `FormAddT`'s run over `add_scaled`'s functional
  contract (`AddScaledF`) with the weight `ONE`, `self`'s value moved with its header to the result's slot
  (`selfV_move`).

  ## Main definitions

  * `PreF`, `PostF`, `SpecF`, `specW`

  ## Main results

  * `selfV_move`, `othV_keep`, `totalF`
-/

import Rv64mc.Proof.Layout.FormAddT
import Rv64mc.Proof.Layout.AddScaledF

namespace Rv64mc.Proof.Layout.FormAddF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormAddT (PreT PostT OutT saved saved_get ASPre termsT_keep off24)
open Rv64mc.Proof.Layout.AddScaledVals
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff ExtraF)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.Form.AsAdd.Add (Link tmpl)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The functional precondition**: `FormAddT.PreT`, `self` (`a1`) holding `f`'s terms in `[lo, NEXT)`, `other`'s
    terms `os` (`a2`, `a3`) in a region apart from `self` (`AddScaledF.OthV`). -/
def PreF (env : Env) (f : Form) (os : List (List Nat × E)) (lo lo2 hi2 : Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ SelfV env lo (regs .x11) m f.terms ∧ lo.toNat ≤ (env.next m).toNat ∧
    OthV env lo2 hi2 (regs .x11) (regs .x12) m os ∧ (regs .x13).toNat = os.length

/-- **The functional postcondition**: `FormAddT.PostT`, the result holding `addRust f ⟨os⟩`. -/
def PostF (env : Env) (f : Form) (os : List (List Nat × E)) (lo : Word) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SelfV env lo (regs .x10) m' (Model.addRust f ⟨os⟩).terms

/-- **The functional total contract of `<Form as Add>::add`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f os lo lo2 hi2, HoldsT env p i need (PreF env f os lo lo2 hi2) (PostF env f os lo) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ f os lo lo2 hi2, HoldsW env p i need (PreF env f os lo lo2 hi2) (PostF env f os lo) OutT

theorem ofF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun f os lo lo2 hi2 => (h f os lo lo2 hi2).holds_abort_code

variable {env : Env}

/-- **`self`'s value moved with its header** from `a` to `a'`, at or above `NEXT`, the words below `NEXT` kept. -/
theorem selfV_move {lo a a' : Word} {M M' : MachineState} {acc : List (List Nat × E)} (h : SelfV env lo a M acc)
    (hw : ∀ j, j < 3 → M'.getMem (a' + BitVec.ofNat 64 (8 * j)) = M.getMem (a + BitVec.ofNat 64 (8 * j)))
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → M'.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (ha' : (env.next M).toNat ≤ a'.toNat) :
    SelfV env lo a' M' acc := by
  obtain ⟨-, hle, hpb, hreg, hterms⟩ := selfV_parts h
  obtain ⟨hF, hS⟩ := h
  have hp : vecPtr M' a' = vecPtr M a := hw 1 (by omega)
  have hc : vecCap M' a' = vecCap M a := hw 0 (by omega)
  refine ⟨formIn_mono (FormInKeep.formIn_move hF hw fun b _ h2 => hk b h2) hn, fun t ht => ?_⟩
  rw [hp, hc]
  have hmn := termIn_mono (hterms t ht)
  obtain ⟨s1, s2⟩ := hS t ht
  have h8 : M'.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) =
      M.getMem (vecPtr M a + BitVec.ofNat 64 (40 * t) + 8#64) := by
    have hr := hreg.resolve_left (by omega)
    have := Nat.mul_le_mul_left 40 (show t + 1 ≤ (vecCap M a).toNat by omega)
    exact hk _ (by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega)
  refine ⟨s1, ?_⟩
  rw [h8]
  rcases s2 with s2 | ⟨-, s3⟩
  · exact .inl s2
  · rcases Nat.eq_zero_or_pos (acc[t]).1.length with h0 | h0
    · exact .inl h0
    · exact .inr ⟨.inl (by have := hmn.2.resolve_left (by omega); omega), s3⟩


/-- **`other`'s terms kept** by a memory agreeing below `NEXT`, `self`'s header saying the same. -/
theorem othV_keep {lo2 hi2 a a1 : Word} {m M : MachineState} {os : List (List Nat × E)}
    (h : OthV env lo2 hi2 a a1 m os) (hk : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b)
    (hn : (env.next m).toNat ≤ (env.next M).toNat) (hp : vecPtr M a = vecPtr m a) (hc : vecCap M a = vecCap m a)
    (hbuf : os.length = 0 ∨ a1.toNat + 40 * os.length ≤ (env.next m).toNat) : OthV env lo2 hi2 a a1 M os := by
  obtain ⟨⟨hb, he⟩, hh, hbd, hha, hhb⟩ := h
  refine ⟨⟨hb, fun t ht => ?_⟩, by omega, hbd, hha, by rw [hp, hc]; exact hhb⟩
  have hT := he t ht
  simp only [Layouts.VecUsizeE.byteSize] at hT hb ⊢
  have hmn := termIn_mono hT
  have hbuf := hbuf.resolve_left (by omega)
  refine termIn_copy hT (fun o ho _ => hk _ ?_) (fun k hk' => hk _ ?_)
  · have := Nat.mul_le_mul_left 40 (show t + 1 ≤ os.length by omega)
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  · have := hmn.2.resolve_left (by omega); rw [toNat_add_ofNat (by omega)]; omega

set_option rv_sym.heap true in
/-- **`<Form as Add>::add` computes `Model.addRust`**, with 32 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 32 + needA ≤ need) (has : AddScaledF.SpecF env p L.addScaled.idx needA) :
    SpecF env p i need := by
  intro f os lo lo2 hi2
  have has' : HoldsT env p L.addScaled.idx needA
      (fun regs m => ASPre env regs m ∧ Hide (ExtraF env f os 1 lo lo2 hi2 regs m))
      (AddScaledF.PostF env f os 1 lo) AddScaledT.OutT AbortStop :=
    Isa.TContract.mono (has f os 1 lo lo2 hi2)
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ =>
        ⟨⟨he, hs, hst, hn, ⟨by unfold ASPre at hP; exact hP.1, hide_iff.1 hP.2⟩, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  rv_autoT hp with [hL] using [has']
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 32 ≤ top.toNat := by omega
    have hMs : ((MachineState.setMem m (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9) = saved m top ret regs := rfl
    rw [hpre_2] at hpre_6 hpre_9
    have hF : FormT env m (regs .x11) := ⟨⟨hpre_12, ⟨hpre_13, hpre_14, hpre_15, hpre_16⟩, hpre_17⟩, hpre_18⟩
    have hft := hF.foot
    have hcb := vecT_buf hF.1
    have hbufN : (vecCap m (regs .x11)).toNat = 0 ∨
        (vecPtr m (regs .x11)).toNat + 40 * (vecCap m (regs .x11)).toNat ≤ (env.next m).toNat := by
      have hb := hpre_15
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
      rcases hb with h | ⟨-, h, -⟩
      · exact .inl h
      · unfold Env.Live at h; exact .inr (by omega)
    have hsg : ∀ b : Word, (top.toNat ≤ b.toNat ∨ b.toNat + 32 ≤ top.toNat) →
        (saved m top ret regs).getMem b = m.getMem b := fun b hb => saved_get (by omega) hb
    have hnS : env.next (saved m top ret regs) = env.next m := hsg _ (.inr (by omega))
  · unfold ASPre AddScaledT.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false]
    rw [hMs]
    have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hh : ∀ b : Word, (regs .x11).toNat ≤ b.toNat → b.toNat < (regs .x11).toNat + 24 →
        (saved m top ret regs).getMem b = m.getMem b := fun b h1 h2 => hsg b (.inl (by omega))
    have ec : vecCap (saved m top ret regs) (regs .x11) = vecCap m (regs .x11) := by
      rw [vecCap_eq, vecCap_eq]; exact hh _ (by omega) (by omega)
    have ep : vecPtr (saved m top ret regs) (regs .x11) = vecPtr m (regs .x11) := by
      rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by omega) (by omega)
    have hlow : ∀ b : Word, b.toNat < (env.next m).toNat → (saved m top ret regs).getMem b = m.getMem b :=
      fun b hb => hsg b (.inr (by omega))
    have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 :=
      Runtime.CloneT.toNat_add_neg rfl (by omega)
    have hob : (regs .x13).toNat = 0 ∨ (regs .x12).toNat + (regs .x13).toNat * 40 ≤ (env.next m).toNat :=
      hpre_19.imp id fun ⟨_, h2, _⟩ => by unfold Env.Live at h2; omega
    refine ⟨FormT.keep hF (by rw [hnS]) hh fun b h1 h2 => hlow b (by rcases hft with h | h <;> omega),
      ⟨.inr (by omega), by omega⟩,
      Runtime.VecReprT.BufT.mono (show BufT env m (regs .x13) (regs .x12) 40 from hpre_19) (by rw [hnS]),
      termsT_keep hpre_20 hob (by rw [hnS]) hlow, ?_, ?_⟩
    · rw [ec, ep]; exact hbufN.imp id fun h => .inr (by omega)
    · rw [ec, ep]
      by_cases hz : (regs .x13).toNat = 0
      · exact .inl hz
      · exact .inr ⟨.inl (by have := hob.resolve_left hz; omega), hpre_21.resolve_left hz⟩
  · have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have hh : ∀ b : Word, (regs .x11).toNat ≤ b.toNat → b.toNat < (regs .x11).toNat + 24 →
        (saved m top ret regs).getMem b = m.getMem b := fun b h1 h2 => hsg b (.inl (by omega))
    have ec : vecCap (saved m top ret regs) (regs .x11) = vecCap m (regs .x11) := by
      rw [vecCap_eq, vecCap_eq]; exact hh _ (by omega) (by omega)
    have ep : vecPtr (saved m top ret regs) (regs .x11) = vecPtr m (regs .x11) := by
      rw [vecPtr_eq, vecPtr_eq]; exact hh _ (by omega) (by omega)
    have hlow : ∀ b : Word, b.toNat < (env.next m).toNat → (saved m top ret regs).getMem b = m.getMem b :=
      fun b hb => hsg b (.inr (by omega))
    have hob : (regs .x13).toNat = 0 ∨ (regs .x12).toNat + (regs .x13).toNat * 40 ≤ (env.next m).toNat :=
      hpre_19.imp id fun ⟨_, h2, _⟩ => by unfold Env.Live at h2; omega
    refine hide_iff.2 ?_
    unfold ExtraF
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      Tactic.rf_get_x14, reduceCtorEq, ite_false]
    rw [hMs]
    refine ⟨selfV_keep ⟨hpre_22, hpre_23⟩ hlow (fun j hj => hh _ (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega)) (by rw [hnS]), by rw [hnS]; exact hpre_24,
      othV_keep ⟨⟨hpre_25, hpre_26⟩, hpre_27, hpre_28, hpre_29, hpre_30⟩ hlow (by rw [hnS]) ep ec
        (by rw [← hpre_31]; rcases hob with h | h <;> omega), hpre_31, by rw [Model.limbs_one]; rfl,
      by rw [Model.limbs_one]; rfl⟩
  all_goals
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := Runtime.CloneT.toNat_add_neg rfl (by omega)
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := Runtime.CloneT.toNat_add_neg rfl (by omega)
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := Runtime.CloneT.toNat_add_neg rfl (by omega)
    have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := Runtime.CloneT.toNat_add_neg rfl (by omega)
    have x8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
    have x16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have ec : vecCap (saved m top ret regs) (regs .x11) = vecCap m (regs .x11) := by
      rw [vecCap_eq, vecCap_eq]; exact hsg _ (.inl (by omega))
    have ep : vecPtr (saved m top ret regs) (regs .x11) = vecPtr m (regs .x11) := by
      rw [vecPtr_eq, vecPtr_eq]; exact hsg _ (.inl (by omega))
    rw [hMs] at hret1_14 hret1_23
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have k1 : ∀ b : Word, top.toNat - 32 ≤ b.toNat → b.toNat < top.toNat →
        m1.getMem b = (saved m top ret regs).getMem b := fun b h1 h2 => hret1_14.2.2 b fun hw => by
      have := hret1_14.2.1
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at h1; omega
      · rcases hw with hw | hw
        · simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hw; unfold InRange at hw; omega
        · simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hw
          rw [ep, ec] at hw; unfold InRange at hw; omega
    have s8 : m1.getMem (top + 18446744073709551608#64) = ret := by
      rw [k1 _ (by omega) (by omega)]; simp only [saved]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_eq]
  · exact s8
  · have s16 : m1.getMem (top + 18446744073709551600#64) = regs .x8 := by
      rw [k1 _ (by omega) (by omega)]; simp only [saved]
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    have s24 : m1.getMem (top + 18446744073709551592#64) = regs .x9 := by
      rw [k1 _ (by omega) (by omega)]; simp only [saved, MachineState.getMem_setMem_eq]
    have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    rw [hnS] at hn1
    -- the frame
    have F0 : env.Frame top Tactic.F m (saved m top ret regs) :=
      Tactic.frame_store (Tactic.frame_store (Tactic.frame_store (Tactic.frame_refl hpre_5) (by omega) (by omega))
        (by omega) (by omega)) (by omega) (by omega)
    have F1 : env.Frame top (OutT regs m) m m1 := (Tactic.frame_weaken F0).trans hret1_14 (by omega) fun b hb => by
      simp only [AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hb
      rw [ep, ec] at hb
      exact .inr (.inr (.inr (.inr hb)))
    have hst : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b.toNat ≤ (regs .x10).toNat + 16 →
        b.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ b.toNat := fun b h1 h2 => .inr (by omega)
    have hnx : ∀ b : Word, (regs .x10).toNat ≤ b.toNat → b ≠ env.nextAddr := fun b h1 e => by rw [e] at h1; omega
    have hout : ∀ k, k ≤ 16 → ∀ b : Word, b.toNat = (regs .x10).toNat + k → OutT regs m b := fun k hk b hb =>
      .inl (by unfold InRange; omega)
    refine ⟨⟨rfl, s16, s24, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      Tactic.frame_out (Tactic.frame_out (Tactic.frame_out F1 (hout 0 (by omega) _ rfl) (hnx _ (by omega)))
        (hout 8 (by omega) _ a8) (hnx _ (by omega))) (hout 16 (by omega) _ a16) (hnx _ (by omega)),
      Tactic.static_store (Tactic.static_store (Tactic.static_store hret1_15 (hst _ (by omega) (by omega)))
        (hst _ (by omega) (by omega))) (hst _ (by omega) (by omega)), ?_⟩
    -- the result
    have hF1 : FormT env m1 (regs .x11) := ⟨⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩, hret1_22⟩
    have hft1 := hF1.foot
    generalize hM3 : ((m1.setMem (regs .x10) (m1.getMem (regs .x11))).setMem (regs .x10 + 8#64)
        (m1.getMem (regs .x11 + 8#64))).setMem (regs .x10 + 16#64) (m1.getMem (regs .x11 + 16#64)) = M3
    have r0 : M3.getMem (regs .x10) = m1.getMem (regs .x11) := by
      rw [← hM3, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_eq]
    have r8 : M3.getMem (regs .x10 + 8#64) = m1.getMem (regs .x11 + 8#64) := by
      rw [← hM3, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
    have r16 : M3.getMem (regs .x10 + 16#64) = m1.getMem (regs .x11 + 16#64) := by
      rw [← hM3, MachineState.getMem_setMem_eq]
    have rk : ∀ b : Word, (b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.toNat) →
        M3.getMem b = m1.getMem b := fun b hb => by
      rw [← hM3, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega))]
    have hN3 : env.next M3 = env.next m1 := rk _ (.inl (by omega))
    have hx10 : (env.next m1).toNat ≤ (regs .x10).toNat := by omega
    have hF3 : FormT env M3 (regs .x11) :=
      FormT.keep hF1 (by rw [hN3]) (fun b h1 h2 => rk b (off24 hpre_11 h1 h2))
        fun b h1 h2 => rk b (.inl (Nat.lt_of_lt_of_le (by rcases hft1 with h | h <;> omega) hx10))
    have ep3 : vecPtr M3 (regs .x10) = vecPtr m1 (regs .x11) := by rw [vecPtr_eq, vecPtr_eq, r8]
    have el3 : vecLen M3 (regs .x10) = vecLen m1 (regs .x11) := by rw [vecLen_eq, vecLen_eq, r16]
    have ec3 : vecCap M3 (regs .x10) = vecCap m1 (regs .x11) := by rw [vecCap_eq, vecCap_eq, r0]
    have hpl1 : vecPtr M3 (regs .x11) = vecPtr m1 (regs .x11) := by
      rw [vecPtr_eq, vecPtr_eq]; exact rk _ (off24 hpre_11 (by omega) (by omega))
    have hll1 : vecLen M3 (regs .x11) = vecLen m1 (regs .x11) := by
      rw [vecLen_eq, vecLen_eq]; exact rk _ (off24 hpre_11 (by omega) (by omega))
    have hcl1 : vecCap M3 (regs .x11) = vecCap m1 (regs .x11) := by
      rw [vecCap_eq, vecCap_eq]; exact rk _ (off24 hpre_11 (by omega) (by omega))
    have hSV3 : SelfV env lo (regs .x10) M3 (Model.addScaledRust f ⟨os⟩ 1).terms := by
      refine selfV_move ⟨hret1_24, hret1_25⟩ (fun j hj => ?_) (fun b hb => rk b (.inl (by omega))) (by rw [hN3])
        (by omega)
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simpa using r0
      · exact r8
      · exact r16
    refine ⟨⟨⟨CloneFormsT.vecT_copy hF3.1 (.inr ⟨by omega, by omega⟩) hpre_8 (Nat.le_refl _)
      (by rw [r0]; exact (rk _ (off24 hpre_11 (by omega) (by omega))).symm)
      (by rw [r8]; exact (rk _ (off24 hpre_11 (by omega) (by omega))).symm)
      (by rw [r16]; exact (rk _ (off24 hpre_11 (by omega) (by omega))).symm), ?_⟩, ?_⟩, hSV3⟩
    · rw [ep3, el3, ← hpl1, ← hll1]; exact hF3.2
    · rw [ep3, ec3]
      rcases hret1_23 with ⟨h1, h2⟩ | h1
      · exact .inl ⟨by rw [h1, ep], by rw [h2, ec]⟩
      · exact .inr h1

end Rv64mc.Proof.Layout.FormAddF
