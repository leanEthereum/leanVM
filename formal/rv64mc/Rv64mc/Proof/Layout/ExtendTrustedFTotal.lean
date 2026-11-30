/-
  Rv64mc.Proof.Layout.ExtendTrustedFTotal

  `Vec<BusBlock>::extend_trusted` over `build_layout`'s closure states its values (`ExtendTrustedF.SpecF`):
  `reserve` keeps the old `BusBlock`s' six words at the buffer it leaves (`after_reserve_kw6`, as
  `ExtendTrustedKeepT.after_reserve_kw` for all six), and the entry (`totalF`, as `ExtendTrustedKeepT.total`) runs
  `ExtendTrustedFLoop.loopF`.

  ## Main results

  * `after_reserve_kw6`
  * `totalF`
-/

import Rv64mc.Proof.Layout.ExtendTrustedFLoop

namespace Rv64mc.Proof.Layout.ExtendTrustedF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.CloneFormsT (es)
open Rv64mc.Proof.Layout.ExtendTrustedT (cnt bufHi PreT OutT Args Buf MInv saved saved_get word_of_grown cnt_toNat
  after_reserve)
open Rv64mc.Gen.Alloc.Vec.VecBusBlock.ExtendTrustedMapIterVecFH61757d77 (Link tmpl)
open LeanVM.Protocol.Verifier (Form)

/-- **After `reserve`**, `KW6` at the buffer it leaves: the entry's buffer, whose old `BusBlock`s lie below `NEXT`
    and are kept, or a fresh one holding the old block's bytes (`Grown`). Hypotheses as
    `ExtendTrustedKeepT.after_reserve_kw`'s. -/
theorem after_reserve_kw6 {env : Env} {m m1 : MachineState} {top ret : Word} {regs : Reg → Word}
    {out : Word → Prop} (hA : Args env m top regs) (h144 : 144 ≤ top.toNat)
    (hF1 : env.Frame (top + 18446744073709551472#64) out (saved m top ret regs) m1)
    (hout : ∀ b, out b → b = rvCapAt (regs .x10) ∨ b = rvPtrAt (regs .x10))
    (hV1 : VecT env m1 (regs .x10) 48)
    (hkeep : cnt regs m ≤ (vecCap (saved m top ret regs) (regs .x10)).toNat -
        (vecLen (saved m top ret regs) (regs .x10)).toNat →
      vecCap m1 (regs .x10) = vecCap (saved m top ret regs) (regs .x10) ∧
        vecPtr m1 (regs .x10) = vecPtr (saved m top ret regs) (regs .x10))
    (hgrow : ¬ cnt regs m ≤ (vecCap (saved m top ret regs) (regs .x10)).toNat -
        (vecLen (saved m top ret regs) (regs .x10)).toNat →
      Grown env (saved m top ret regs) m1 (regs .x10)
        ((vecLen (saved m top ret regs) (regs .x10)).toNat + cnt regs m) 48) :
    KW6 m (regs .x10) (m1.getMem (regs .x10 + 8#64)) m1 := by
  have hlay := env.layout
  obtain ⟨hstk, hW, -, h2, hV, -⟩ := id hA
  obtain ⟨hhd1, hhd2⟩ := hA.hdr
  have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have hW1 := hW.heapEnd_le
  have := hW.nextAddr_ge
  have ea8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have ea16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hsN : env.next (saved m top ret regs) = env.next m := by
    show (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
    exact saved_get h144 (.inl (by omega))
  have hn1 := hF1.1
  rw [hsN] at hn1
  have hn2 := hF1.2.1
  have kLow : ∀ a : Word, a.toNat < (env.next m).toNat → m1.getMem a = m.getMem a := fun a ha => by
    have e1 : m1.getMem a = (saved m top ret regs).getMem a := hF1.2.2 a fun hw => by
      rcases hw with hw | hw | hw | hw
      · have := hw.2; rw [e144] at this; omega
      · rw [hsN] at hw; omega
      · rw [hw] at ha; omega
      · rcases hout a hw with rfl | rfl
        · rw [rvCapAt_eq] at ha; omega
        · rw [rvPtrAt_eq, ea8] at ha; omega
    rw [e1]
    exact saved_get h144 (.inl (by omega))
  have sv : ∀ b : Word, top.toNat ≤ b.toNat → (saved m top ret regs).getMem b = m.getMem b := fun b hb =>
    saved_get h144 (.inr hb)
  have hcap0 : vecCap (saved m top ret regs) (regs .x10) = vecCap m (regs .x10) := by
    rw [vecCap_eq, vecCap_eq, sv _ (by omega)]
  have hptr0 : vecPtr (saved m top ret regs) (regs .x10) = vecPtr m (regs .x10) := by
    rw [vecPtr_eq, vecPtr_eq, sv _ (by omega)]
  have hlen0 : vecLen (saved m top ret regs) (regs .x10) = vecLen m (regs .x10) := by
    rw [vecLen_eq, vecLen_eq, sv _ (by omega)]
  rw [hcap0, hlen0] at hkeep hgrow
  rw [hptr0] at hkeep
  obtain ⟨-, ⟨-, -, hB1, hB2⟩, -⟩ := hV1
  rw [rvCapAt_eq, rvPtrAt_eq] at hB1
  rw [rvCapAt_eq] at hB2
  have hbuf := hA.buf
  have hroom0 : (vecLen m (regs .x10)).toNat ≤ (vecCap m (regs .x10)).toNat := hV.2.2
  by_cases hr : cnt regs m ≤ (vecCap m (regs .x10)).toNat - (vecLen m (regs .x10)).toNat
  · obtain ⟨-, hp⟩ := hkeep hr
    rw [vecPtr_eq] at hp
    rw [hp]
    have hrefl : KW6 m (regs .x10) (vecPtr m (regs .x10)) m := fun _ _ _ _ => rfl
    rcases hbuf with h0 | ⟨h1, h3⟩
    · exact fun i hi => absurd hi (by omega)
    · exact hrefl.keep (by have := (env.next m).isLt; omega) fun b _ hb2 => kLow b (by omega)
  · obtain ⟨g1, g2, g3⟩ := hgrow hr
    rw [rvPtrAt_eq, rvCapAt_eq, sv _ (by omega), sv _ (by omega)] at g3
    rw [rvPtrAt_eq, rvCapAt_eq] at g2
    rw [rvCapAt_eq] at g1
    unfold Env.Fresh at g2
    rw [hsN] at g2
    intro i hi o ho
    have hC : 0 < (vecCap m (regs .x10)).toNat := by omega
    obtain ⟨hP1, hP2⟩ := hbuf.resolve_left (by omega)
    have hP8 : (vecPtr m (regs .x10)).toNat % 8 = 0 := by
      rcases (vecT_buf hV).1 with h0 | ⟨-, -, h3⟩
      · omega
      · exact h3
    obtain ⟨hQ1, hQ2, hQ8⟩ := hB1.resolve_left (by omega)
    unfold Env.Live at hQ2
    rw [vecCap_eq] at hP2 hC
    rw [vecPtr_eq] at hP1 hP2 hP8 ⊢
    have hlen : i < (m.getMem (regs .x10)).toNat := by rw [vecCap_eq] at hroom0; omega
    rw [word_of_grown (C := (m.getMem (regs .x10)).toNat) g3 hP8 hQ8 (by omega) (by omega) (by omega) (by omega)]
    exact saved_get h144 (.inl (by rw [toNat_add_ofNat (by omega)]; omega))

-- The entry steps `reserve`'s call with the thirty-one conjuncts of `PreF` in every goal's context, as
-- `ExtendTrustedKeepT.total` does with thirty; the limit is about 1.5 times the measured use.
set_option maxHeartbeats 550000 in
set_option rv_sym.heap true in
/-- **`Vec<BusBlock>::extend_trusted` states its values**, with 144 bytes of stack beyond its callees'. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR needC : Nat} (hnR : 144 + needR ≤ need) (hnC : 144 + needC ≤ need)
    (hres : ReserveSpecT env 8 48 p L.reserve.idx needR) (hcl : CloneFormsF.SpecF env p L.clone.idx needC) :
    SpecF env p i need := by
  intro fss
  rv_autoT hp stop [78, 118] with [hL] using [hres]
  all_goals
    have hlay := env.layout
    have h144 : 144 ≤ top.toNat := by have := hpre_31.nextAddr_ge; omega
  -- `reserve`'s precondition, read through the prologue's stores
  all_goals try
    have hx8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hcap0 : (saved m top ret regs).getMem (regs .x10) = m.getMem (regs .x10) :=
      saved_get h144 (.inr (by rw [← hpre_2]; exact hpre_12))
    have hptr0 : (saved m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
      saved_get h144 (.inr (by rw [← hpre_2, hx8]; omega))
    have hSn : (saved m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr :=
      saved_get h144 (.inl (by omega))
    simp only [saved] at hcap0 hptr0 hSn
    simp only [rvCapAt_eq, rvPtrAt_eq, hcap0, hptr0, Env.Live, Env.next, hSn] at hpre_9 hpre_10 hpre_11 ⊢
    first
    | exact hpre_9
    | exact hpre_10
    | exact hpre_9.imp id fun h => h.2.1
    | (rwa [vecLen_eq, vecCap_eq] at hpre_11)
  all_goals
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hA : Args env m top regs := ⟨hlim, hpre_31, hpre_30, hpre_2,
      ⟨hpre_6, ⟨hpre_7, hpre_8, hpre_9, hpre_10⟩, hpre_11⟩, ⟨hpre_12, hpre_13⟩, hpre_14, ⟨hpre_15, hpre_16⟩, hpre_17,
      hpre_18, hpre_19, hpre_20, hpre_21, hpre_22, hpre_23, hpre_24, hpre_25, hpre_26, hpre_27, hpre_28⟩
    have hAF : ArgsF env fss m top regs := ⟨hA, extraF_elim hpre_29⟩
  -- after `reserve`
  all_goals
    have hn : ((m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 3 * 12297829382473034411#64).toNat =
        cnt regs m := cnt_toNat hpre_19 hpre_20
    rw [hn] at hret1_17 hret1_18
    have hKW := after_reserve_kw6 hA h144 hret1_14 (fun b hb => hb)
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩ hret1_17 hret1_18
    obtain ⟨hMI, hBuf, kTop, l1⟩ := after_reserve hA h144 hpre_5 hpre_4 hret1_14 hret1_15 hret1_25 (fun b hb => hb)
      ⟨hret1_19, ⟨hret1_20, hret1_21, hret1_22, hret1_23⟩, hret1_24⟩ hret1_16 hret1_17 hret1_18
    have ha16 : (regs .x11 + 16#64).toNat = (regs .x11).toNat + 16 := toNat_add_ofNat (by omega)
    have ha24 : (regs .x11 + 24#64).toNat = (regs .x11).toNat + 24 := toNat_add_ofNat (by omega)
    have ha32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
    have kI : ∀ o : Nat, o < 40 → ∀ b : Word, b.toNat = (regs .x11).toNat + o → m1.getMem b = m.getMem b :=
      fun o ho b hb => kTop b (by rw [← hpre_2] at *; omega) fun h => by
        unfold InRange at h; rcases hpre_18 with h' | h' <;> omega
    have hD0 : ∀ M, DoneV env fss m regs (m1.getMem (regs .x10 + 8#64)) (env.next m1).toNat 0 M := fun M => by
      unfold DoneV; intro _ _ h; omega
  · -- `begin = end`: no `BusBlock`s
    have hn0 : cnt regs m = 0 := by unfold cnt; rw [hc]; simp
    have hD := hD0 m1
    rw [← hn0] at hD
    exact exitF hp hL hk hAF hBuf _ _ ⟨rfl, rfl, rfl, rfl⟩ (by simp only [Tactic.rf]; rw [l1, hn0, Nat.add_zero])
      (hn0 ▸ hMI) hKW hD
  · -- into the loop
    have hn0 : 0 < cnt regs m := by
      have : (m.getMem (regs .x11 + 8#64)).toNat ≠ (m.getMem (regs .x11)).toNat := by
        intro h; apply hc; exact BitVec.eq_of_toNat_eq h
      unfold cnt; omega
    have hsl := hA.src_lt hn0
    obtain ⟨hQ1, hQ2, hQ8⟩ := hBuf.pos hn0
    have hroom := hBuf.2.1
    have hN1 := hMI.2.2.2.1
    have hnM := hMI.1.2.1.2.1
    have hdiv : (m.getMem (regs .x11 + 8#64)).toNat - (m.getMem (regs .x11)).toNat = 24 * cnt regs m := by
      unfold cnt; omega
    have hD := hD0 m1
    rw [show 0 = cnt regs m - (cnt regs m - 1 + 1) by omega] at hD
    exact loopF hp hL hnC hcl hk hstop hpre_3 hAF hBuf (cnt regs m - 1) _ _
      ⟨⟨⟨rfl, rfl, kI 32 (by omega) _ ha32, kI 16 (by omega) _ ha16, kI 24 (by omega) _ ha24, by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, BitVec.toNat_sub_of_le (BitVec.le_def.2 hpre_19), toNat_add_ofNat (by omega), hdiv]
        omega, by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, l1, hn]
        have := (vecLen m (regs .x10)).isLt
        omega, rfl, rfl⟩, 0, by omega, by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)], by
        simp only [Tactic.rf]
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.shiftLeft_eq, l1]
        have := (vecLen m (regs .x10)).isLt
        omega, hMI⟩, hKW, hD⟩

end Rv64mc.Proof.Layout.ExtendTrustedF

/-- info: 'Rv64mc.Proof.Layout.ExtendTrustedF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.ExtendTrustedF.totalF
