import Rv64mc.Proof.Whir.VerifyWhirT.RoundG

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The challenge pushed onto `alphas`** (steps 222 to 230): its two words stored at `ptr + 16 len` (within the
    buffer, which has room) and the length raised; the rounds' header, `sp + 0x120`, `RdW` and `LvM` kept. -/
theorem pm {env : Env} {ret top : Word} {regs : Reg → Word} {m M Z : MachineState} {lv r : Nat} {v1 v2 w : Word}
    (h : SM env ret top regs m lv r M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlt : vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64))
    (hw : w = vecLen M (top + 18446744073709551296#64) + 1#64)
    (hZ : Z = ((M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      v2).setMem (top + 18446744073709551312#64) w) :
    vecLen Z (top + 18446744073709551296#64) =
        BitVec.ofNat 64 ((vecLen M (top + 18446744073709551296#64)).toNat + 1) ∧
      r < (vecCap Z (top + 18446744073709551344#64)).toNat ∧
      vecLen Z (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧
      Z.getMem (top + 18446744073709551200#64) =
        BitVec.ofNat 64 ((vecCap Z (top + 18446744073709551344#64)).toNat - r) ∧
      RdW top lv Z ∧ LvM env ret top regs m lv Z ∧
      ((M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      v2).getMem (top + 18446744073709551344#64) = vecCap Z (top + 18446744073709551344#64) ∧
      ((M.setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64))
      v1).setMem (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64)
      v2).getMem (top + 18446744073709551360#64) = vecLen Z (top + 18446744073709551344#64) := by
  subst hZ
  set a := M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) with ha
  set Y := (M.setMem a v1).setMem (a + 8#64) v2 with hY
  set Z := Y.setMem (top + 18446744073709551312#64) w with hZ
  have hlay := env.layout
  obtain ⟨hr, hlr, w128, w120, w130, ⟨w90, we8⟩, hLv⟩ := h
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  have hn0 := hB.1.1.1
  obtain ⟨-, ⟨-, -, hbA, hcA⟩, hlA⟩ := hLv.aV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbA
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hcA
  have hlt' := BitVec.lt_def.1 hlt
  set n := (vecLen M (top + 18446744073709551296#64)).toNat with hn
  set P := vecPtr M (top + 18446744073709551296#64) with hP
  set C := (vecCap M (top + 18446744073709551296#64)).toNat with hC
  have hfA := hLv.aF
  unfold FreshV at hfA

  have hC0 : C ≠ 0 := by omega
  have hfr : (env.next m).toNat ≤ P.toNat := hfA.resolve_left fun e => hC0 (by rw [hC, e]; rfl)
  obtain ⟨-, hlive, -⟩ := hbA.resolve_left (by rw [← hC]; exact hC0)
  unfold Env.Live at hlive

  have ea : a.toNat = P.toNat + 16 * n := by
    show (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64)).toNat = _
    rw [hLv.aP, w128, ← hP, toNat_add_ofNat (by omega)]
  have ea8 : (a + 8#64).toNat = P.toNat + 16 * n + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), ea]
  have e312 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := by tn
  obtain ⟨b1, n1⟩ := base_fresh hB hO0 hlim (a := a) (v := v1) (by omega) (by omega)
  obtain ⟨b2, n2⟩ := base_fresh b1 hO0 hlim (a := a + 8#64) (v := v2) (by omega) (by rw [n1]; omega)
  obtain ⟨b3, n3⟩ := base_slot b2 hO0 hlim hnx (a := top + 18446744073709551312#64) (v := w) (by tn) (by tn)
  have hnZ : env.next Z = env.next M := n3.trans (n2.trans n1)
  have kZ : ∀ x : Word, x.toNat < a.toNat ∨ P.toNat + 16 * C ≤ x.toNat → x ≠ top + 18446744073709551312#64 →
      Z.getMem x = M.getMem x := fun x hx hne => by
    show ((((M.setMem a v1).setMem (a + 8#64) v2).setMem (top + 18446744073709551312#64) w)).getMem x = _
    rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551312 →
      Z.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact kZ _ (.inr (by rw [e]; omega)) (Tactic.ne_of_toNat (by rw [e, e312]; omega))
  have kY : ∀ c : Word, 18446744073709550912 ≤ c.toNat →
      Y.getMem (top + c) = M.getMem (top + c) := fun c h1 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    show ((M.setMem a v1).setMem (a + 8#64) v2).getMem (top + c) = _
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hd : ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551344#64 ∨
      c = 18446744073709551296#64) →
      vecCap Z (top + c) = vecCap M (top + c) ∧ vecPtr Z (top + c) = vecPtr M (top + c) ∧
        Z.getMem (top + c) = M.getMem (top + c) ∧ Z.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) := by
    intro c hc
    obtain ⟨-, -, cM', pM', -⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cY', pY', -⟩ := Runtime.SavedT.hdr_at top c Z
    have k0 : Z.getMem (top + c) = M.getMem (top + c) := by
      rcases hc with rfl | rfl | rfl <;> exact kF _ (by decide) (by decide)
    have k8 : Z.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) := by
      rcases hc with rfl | rfl | rfl <;> exact kF _ (by decide) (by decide)
    rw [cY', cM', pY', pM']
    exact ⟨k0, k8, k0, k8⟩
  obtain ⟨cG, pG, g0, g8⟩ := hd _ (.inl rfl)
  obtain ⟨cR, pR, r0, r8⟩ := hd _ (.inr (.inl rfl))
  obtain ⟨cA, pA, a0, a8⟩ := hd _ (.inr (.inr rfl))
  have g16 := kF (18446744073709551320#64 + 16#64) (by decide) (by decide)
  have r16 := kF (18446744073709551344#64 + 16#64) (by decide) (by decide)
  obtain ⟨-, -, -, -, lZ⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Z
  simp only [BitVec.reduceAdd] at lZ
  have hlen : vecLen Z (top + 18446744073709551296#64) = BitVec.ofNat 64 (n + 1) := by
    rw [lZ]
    show ((((M.setMem a v1).setMem (a + 8#64) v2).setMem (top + 18446744073709551312#64) w)).getMem _ = _
    rw [MachineState.getMem_setMem_eq, hw]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← hn]
  have hglue : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hb))
    · unfold Env.Live at hb; exact .inr (by omega)
  have hag := hLv.ag
  unfold ApartV Apart at hag
  rw [← hP, ← hC] at hag
  have hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → Z.getMem b = M.getMem b := fun b h1 h2 => by
    have hb : b.toNat < (env.next M).toNat := by
      rcases hglue with h | h
      · rw [h] at h2; simp at h2; omega
      · omega
    refine kZ b ?_ (Tactic.ne_of_toNat (by rw [e312]; omega))
    rcases hag with h | h | h
    · exact absurd (by rw [hC, h]; rfl) hC0
    · rw [h] at h2; simp at h2; omega
    · omega
  have aV : VecT env Z (top + 18446744073709551296#64) 16 := by
    refine ⟨hLv.aV.1, hLv.aV.2.1.keep ?_ ?_ (by rw [hnZ]), ?_⟩
    · obtain ⟨e1, -, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
      rw [e1]; exact a0
    · obtain ⟨-, e2, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
      rw [e2]; exact a8
    · rw [hlen, cA, BitVec.toNat_ofNat]; omega
  have hL' := lvm_mk hLv b3 (by rw [hnZ]) (by omega) (fun x h1 h2 => kZ x (.inr (by omega))
      (Tactic.ne_of_toNat (by rw [e312]; exact Nat.ne_of_lt (h2.trans_le (Nat.sub_le_sub_left (by decide) _)))))
    g0 g8 g16 hg aV (by rw [kF _ (by decide) (by decide), pA]; exact hLv.aP)
    (by unfold FreshV; rw [cA, pA]; exact hLv.aF) (by unfold ApartV; rw [cA, pA, cG, pG]; exact hLv.ag)
    (vecT_of3 hLv.rV (by rw [hnZ]) r0 r8 r16) (by unfold FreshV; rw [cR, pR]; exact hLv.rF)
    (by unfold ApartV; rw [cR, pR, cG, pG]; exact hLv.rg)
  obtain ⟨-, -, cRM, -, lRM⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, cRZ, -, lRZ⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Z
  simp only [BitVec.reduceAdd] at lRM lRZ
  have klR : vecLen Z (top + 18446744073709551344#64) = vecLen M (top + 18446744073709551344#64) := by
    rw [lRZ, lRM, kF _ (by decide) (by decide)]
  refine ⟨hlen, by rw [cR]; exact hr, by rw [klR]; exact hlr, by rw [kF _ (by decide) (by decide), cR]; exact w120,
    ⟨by rw [kF _ (by decide) (by decide)]; exact w90, by rw [cR, kF _ (by decide) (by decide)]; exact we8⟩, hL', ?_,
    ?_⟩
  · rw [kY _ (by decide), cR, cRM]
  · rw [kY _ (by decide), klR, lRM]

/-- The challenge's two words at `ptr + 16 len` of `alphas` (steps 225, 226), which has room: in a window and
    aligned. -/
theorem el_goals {env : Env} {ret top : Word} {regs : Reg → Word} {m M m0 : MachineState} {lv r : Nat}
    (h : SM env ret top regs m lv r M) (hW : Windows env top m0)
    (hlt : vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64)) :
    inWindow (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64)) 8 = true ∧
    (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64)).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64) 8 = true ∧
    (M.getMem (top + 18446744073709551168#64) + M.getMem (top + 18446744073709551208#64) + 8#64).toNat % 8 = 0 := by
  have hLv := h.2.2.2.2.2.2
  have hnM := hLv.base.1.1.2.1
  rw [hLv.aP, h.2.2.1]
  obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hLv.aV
  obtain ⟨-, ⟨-, -, hbA, -⟩, -⟩ := hLv.aV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hbA
  have hlt' := BitVec.lt_def.1 hlt
  have hw := hbA.inWin hnM
  rcases hbA with hb0 | ⟨-, -, ha⟩
  · omega
  rcases hw with hw | hw
  · omega
  have hl := hw
  unfold InWin at hl
  have e : (vecPtr M (top + 18446744073709551296#64) +
      BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat)).toNat =
      (vecPtr M (top + 18446744073709551296#64)).toNat + 16 * (vecLen M (top + 18446744073709551296#64)).toNat :=
    toNat_add_ofNat (by have := env.layout; omega)
  have e8 : (vecPtr M (top + 18446744073709551296#64) +
      BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat) + 8#64).toNat =
      (vecPtr M (top + 18446744073709551296#64)).toNat + 16 * (vecLen M (top + 18446744073709551296#64)).toNat + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by have := env.layout; omega), e]
  exact ⟨(hw.sub (w := 8) (by rw [e]; omega) (by rw [e]; omega)).inWindow hW, by rw [e]; omega,
    (hw.sub (w := 8) (by rw [e8]; omega) (by rw [e8]; omega)).inWindow hW, by rw [e8]; omega⟩

/-- **After the challenge's push** (step 231): `alphas`' new length `n + 1` in `x27`, `16 n` in `x9`, the rounds'
    length and capacity in `x23`, `x10`, the rounds' facts, `sp + 0x120`, `RdW`, `LvM`. -/
def PInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ n : Nat, R .x2 = top + 18446744073709550912#64 ∧ R .x27 = BitVec.ofNat 64 (n + 1) ∧
    vecLen M (top + 18446744073709551296#64) = BitVec.ofNat 64 (n + 1) ∧ R .x9 = BitVec.ofNat 64 (16 * n) ∧
    R .x23 = vecLen M (top + 18446744073709551344#64) ∧ R .x10 = vecCap M (top + 18446744073709551344#64) ∧
    r < (vecCap M (top + 18446744073709551344#64)).toNat ∧
    vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧
    M.getMem (top + 18446744073709551200#64) =
      BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    RdW top lv M ∧ LvM env ret top regs m lv M

set_option rv_sym.heap true in
theorem pa_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (h16 : top.toNat % 16 = 0)
    (hok : ∀ R M, PInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ R .x27 = vecLen M (top + 18446744073709551296#64) ∧
      vecLen M (top + 18446744073709551296#64) < vecCap M (top + 18446744073709551296#64) ∧
      SM env ret top regs m lv r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 444, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h27, hlt, hS⟩
  have hB := hS.2.2.2.2.2.2.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hX := PLift.up (And.intro hS (And.intro h27 hlt))
  clear hS h27 hlt
  rv_symT hp stop [462] with [hL, hstk]
  all_goals
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hP.down.2.1
    have hlim := hstk
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    obtain ⟨hS, h27, hlt⟩ := hX.down
    have E := el_goals hS hW hlt
  rotate_right
  · gen_mem
    obtain ⟨hlen, hr, hlr, w120, hRd, hL', k1, k2⟩ := pm (v1 := R .x8) (v2 := R .x21) hS hO0 hlim hnx hlt
      (w := R .x27 + 1#64) (by rw [h27]) hXe.symm
    refine hok _ _ ⟨(vecLen M (top + 18446744073709551296#64)).toNat, rfl, ?_, hlen, hS.2.2.1, k2, k1, hr, hlr, w120,
      hRd, hL'⟩
    show R .x27 + 1#64 = _
    rw [h27]
    apply BitVec.eq_of_toNat_eq
    have := (vecLen M (top + 18446744073709551296#64)).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2 | (have E2 := E.2.1; rw [BitVec.toNat_add] at E2; omega)

end Rv64mc.Proof.Whir.VerifyWhirT
