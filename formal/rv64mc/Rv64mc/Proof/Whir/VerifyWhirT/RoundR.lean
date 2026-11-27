/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundR

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`, eighth part: the round pushed onto the
  rounds (template steps 109 to 129, program counters 218 to 260), cut at step 127 (pc 254) before the reload of
  the transcript's address, so that the reload reads a memory variable; then to the loop's head (pc 260) with
  `RInv (r + 1)`, or past the loop (pc 482) with `AInv` when the rounds are full.

  ## Main definitions

  * `UInv`: the state at step 127, the memory as the six stores over a memory with `LvM`

  ## Main results

  * `rnd_addr`, `rl_goals`: the round's four words in a window and aligned
  * `pq`: `LvM`, `RdW` and the rounds' new length across the six stores
  * `pr_ok`: steps 109 to 126; `ps_ok`: steps 127 to 129
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundQ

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

/-- `r <<< 5`, as a number. -/
theorem shl5 {r : Nat} (h : 32 * r < 2 ^ 64) : (BitVec.ofNat 64 r <<< 5).toNat = 32 * r := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- A length raised by one. -/
theorem succ64 (r : Nat) : BitVec.ofNat 64 r + 1#64 = BitVec.ofNat 64 (r + 1) :=
  BitVec.ofNat_add_ofNat ..

/-- The rounds left lowered by one. -/
theorem dec64 {C r : Nat} (hr : r < C) (hC : C < 2 ^ 64) :
    (BitVec.ofNat 64 (C - r) + 18446744073709551615#64).toNat = C - r - 1 := by
  rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat,
    show C - r + 18446744073709551615 = C - r - 1 + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- `alphas`' byte length raised by one element. -/
theorem x9e (n : Nat) :
    BitVec.ofNat 64 (16 * n) + 16#64 = BitVec.ofNat 64 (16 * (BitVec.ofNat 64 (n + 1)).toNat) := by
  rw [BitVec.toNat_ofNat, BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one]

/-- **The round's slot** `ptr + 32 r` of the rounds' buffer, below their capacity: its address, the pointer's word,
    the buffer aligned, fresh since the entry, live, of fewer than `2^63` bytes. -/
theorem rnd_addr {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {lv r : Nat}
    (hLv : LvM env ret top regs m lv M) (hr : r < (vecCap M (top + 18446744073709551344#64)).toNat) :
    (M.getMem (top + 18446744073709551352#64) + BitVec.ofNat 64 r <<< 5).toNat =
        (vecPtr M (top + 18446744073709551344#64)).toNat + 32 * r ∧
      M.getMem (top + 18446744073709551352#64) = vecPtr M (top + 18446744073709551344#64) ∧
      (vecPtr M (top + 18446744073709551344#64)).toNat % 8 = 0 ∧
      (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551344#64)).toNat ∧
      (vecPtr M (top + 18446744073709551344#64)).toNat + (vecCap M (top + 18446744073709551344#64)).toNat * 32 ≤
        (env.next M).toNat ∧ (vecCap M (top + 18446744073709551344#64)).toNat * 32 < 2 ^ 63 := by
  obtain ⟨-, ⟨-, -, hb, hc⟩, -⟩ := hLv.rV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
  obtain ⟨-, -, -, pM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  simp only [BitVec.reduceAdd] at pM
  obtain ⟨-, hlive, ha⟩ := hb.resolve_left (by omega)
  unfold Env.Live at hlive
  have hf := hLv.rF
  unfold FreshV at hf
  have hfr := hf.resolve_left fun e => by rw [e] at hr; simp at hr
  have hs := shl5 (r := r) (by omega)
  have := (env.next M).isLt
  rw [← pM]
  refine ⟨?_, rfl, ha, hfr, hlive, hc⟩
  rw [BitVec.toNat_add, hs]
  omega

/-- The round's four words (steps 120 to 123) at `ptr + 32 r` of the rounds' buffer, below their capacity: in a
    window and aligned. -/
theorem rl_goals {env : Env} {ret top : Word} {regs : Reg → Word} {m M m0 : MachineState} {lv r : Nat} {x : Word}
    (hLv : LvM env ret top regs m lv M) (hW : Windows env top m0)
    (hr : r < (vecCap M (top + 18446744073709551344#64)).toNat) (hx : x = BitVec.ofNat 64 r) :
    inWindow (M.getMem (top + 18446744073709551352#64) + x <<< 5) 8 = true ∧
    (M.getMem (top + 18446744073709551352#64) + x <<< 5).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) 8 = true ∧
    (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) 8 = true ∧
    (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) 8 = true ∧
    (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64).toNat % 8 = 0 := by
  subst hx
  obtain ⟨e, -, ha, -, -, hc⟩ := rnd_addr hLv hr
  have hnM := hLv.base.1.1.2.1
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.rV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  have hw := (hb.inWin hnM).resolve_left (by omega)
  generalize M.getMem (top + 18446744073709551352#64) + BitVec.ofNat 64 r <<< 5 = q at e ⊢
  have w : ∀ k : Nat, k ≤ 24 → k % 8 = 0 → ∀ y : Word, y.toNat = q.toNat + k →
      inWindow y 8 = true ∧ y.toNat % 8 = 0 := fun k hk hk8 y hy =>
    ⟨(hw.sub (w := 8) (by omega) (by omega)).inWindow hW, by omega⟩
  have e8 : (q + 8#64).toNat = q.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := (q + 8#64).isLt; unfold InWin at hw; omega
  have e16 : (q + 16#64).toNat = q.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold InWin at hw; omega
  have e24 : (q + 24#64).toNat = q.toNat + 24 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold InWin at hw; omega
  obtain ⟨a1, a2⟩ := w 0 (by decide) (by decide) q rfl
  obtain ⟨b1, b2⟩ := w 8 (by decide) (by decide) _ e8
  obtain ⟨c1, c2⟩ := w 16 (by decide) (by decide) _ e16
  obtain ⟨d1, d2⟩ := w 24 (by decide) (by decide) _ e24
  exact ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩

/-- **The round pushed** (steps 119 to 125): the scratch word `sp + 0x138`, the round's four words at `ptr + 32 r`
    of the rounds' buffer (which has room) and the rounds' length raised to `r + 1`; `LvM`, `RdW` kept. -/
theorem pq {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    {a v0 v1 v2 v3 x : Word} (hLv : LvM env ret top regs m lv M) (hRd : RdW top lv M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hr : r < (vecCap M (top + 18446744073709551344#64)).toNat) (hx : x = BitVec.ofNat 64 r)
    (hX : X = (((((M.setMem (top + 18446744073709551224#64) a).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5) v0).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) v1).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) v2).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) v3).setMem
      (top + 18446744073709551360#64) (x + 1#64)) :
    vecLen X (top + 18446744073709551344#64) = BitVec.ofNat 64 (r + 1) ∧
      vecCap X (top + 18446744073709551344#64) = vecCap M (top + 18446744073709551344#64) ∧
      vecPtr X (top + 18446744073709551344#64) = vecPtr M (top + 18446744073709551344#64) ∧
      vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) ∧
      RdW top lv X ∧ LvM env ret top regs m lv X := by
  subst hx
  have hlay := env.layout
  have hB := hLv.base
  have hnM := hB.1.1.2.1
  obtain ⟨e, -, -, hfr, hl, hc⟩ := rnd_addr hLv hr
  generalize M.getMem (top + 18446744073709551352#64) + BitVec.ofNat 64 r <<< 5 = q at e hX
  have e8 : (q + 8#64).toNat = q.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (q + 16#64).toNat = q.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e24 : (q + 24#64).toNat = q.toNat + 24 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e224 : (top + 18446744073709551224#64).toNat = top.toNat - 392 := by tn
  have e360 : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
  obtain ⟨b0, n0⟩ := base_slot hB hO0 hlim hnx (a := top + 18446744073709551224#64) (v := a) (by tn) (by tn)
  obtain ⟨b1, n1⟩ := base_fresh b0 hO0 hlim (a := q) (v := v0) (by omega) (by rw [n0]; omega)
  obtain ⟨b2, n2⟩ := base_fresh b1 hO0 hlim (a := q + 8#64) (v := v1) (by omega) (by rw [n1, n0]; omega)
  obtain ⟨b3, n3⟩ := base_fresh b2 hO0 hlim (a := q + 16#64) (v := v2) (by omega) (by rw [n2, n1, n0]; omega)
  obtain ⟨b4, n4⟩ := base_fresh b3 hO0 hlim (a := q + 24#64) (v := v3) (by omega) (by rw [n3, n2, n1, n0]; omega)
  obtain ⟨b5, n5⟩ := base_slot b4 hO0 hlim hnx (a := top + 18446744073709551360#64)
    (v := BitVec.ofNat 64 r + 1#64) (by tn) (by tn)
  have hBX : BaseM env ret top regs m X := by rw [hX]; exact b5
  have hnX : env.next X = env.next M := by rw [hX]; exact n5.trans (n4.trans (n3.trans (n2.trans (n1.trans n0))))
  have kZ : ∀ y : Word, (y.toNat < q.toNat ∨ q.toNat + 32 ≤ y.toNat) → y ≠ top + 18446744073709551224#64 →
      y ≠ top + 18446744073709551360#64 → X.getMem y = M.getMem y := fun y hy h1 h2 => by
    rw [hX, MachineState.getMem_setMem_ne h2,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_ne h1]
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat ≠ 18446744073709551224 →
      c.toNat ≠ 18446744073709551360 → X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e' : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact kZ _ (.inr (by rw [e']; omega)) (Tactic.ne_of_toNat (by rw [e', e224]; omega))
      (Tactic.ne_of_toNat (by rw [e', e360]; omega))
  have hd : ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551296#64) →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
        X.getMem (top + c) = M.getMem (top + c) ∧ X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) ∧
        X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := by
    intro c hc
    obtain ⟨-, -, cM', pM', -⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX', pX', -⟩ := Runtime.SavedT.hdr_at top c X
    have k0 : X.getMem (top + c) = M.getMem (top + c) := by
      rcases hc with rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
    have k8 : X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) := by
      rcases hc with rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
    have k16 : X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := by
      rcases hc with rfl | rfl <;> exact kF _ (by decide) (by decide) (by decide)
    rw [cX', cM', pX', pM']
    exact ⟨k0, k8, k0, k8, k16⟩
  obtain ⟨cG, pG, g0, g8, g16⟩ := hd _ (.inl rfl)
  obtain ⟨cA, pA, a0, a8, a16⟩ := hd _ (.inr rfl)
  have r0 := kF 18446744073709551344#64 (by decide) (by decide) (by decide)
  have r8 := kF (18446744073709551344#64 + 8#64) (by decide) (by decide) (by decide)
  obtain ⟨-, -, cRM, pRM, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, cRX, pRX, lRX⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  have cR : vecCap X (top + 18446744073709551344#64) = vecCap M (top + 18446744073709551344#64) := by
    rw [cRX, cRM, r0]
  have pR : vecPtr X (top + 18446744073709551344#64) = vecPtr M (top + 18446744073709551344#64) := by
    rw [pRX, pRM, r8]
  simp only [BitVec.reduceAdd] at lRX
  have hlen : vecLen X (top + 18446744073709551344#64) = BitVec.ofNat 64 (r + 1) := by
    rw [lRX, hX, MachineState.getMem_setMem_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨-, -, -, -, lAM⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, -, -, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  have lA : vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
    rw [lAX, lAM, a16]
  have hglue : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hb))
    · unfold Env.Live at hb; exact .inr (by omega)
  have hrg := hLv.rg
  unfold ApartV Apart at hrg
  have hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b := fun b h1 h2 => by
    have hb : b.toNat < (env.next M).toNat := by
      rcases hglue with h | h
      · rw [h] at h2; simp at h2; omega
      · omega
    refine kZ b ?_ (Tactic.ne_of_toNat (by rw [e224]; omega)) (Tactic.ne_of_toNat (by rw [e360]; omega))
    rcases hrg with h | h | h
    · rw [h] at hr; simp at hr
    · rw [h] at h2; simp at h2; omega
    · omega
  have rV : VecT env X (top + 18446744073709551344#64) 32 := by
    refine ⟨hLv.rV.1, hLv.rV.2.1.keep ?_ ?_ (by rw [hnX]), ?_⟩
    · obtain ⟨e1, -, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
      rw [e1]; exact r0
    · obtain ⟨-, e2, -, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
      rw [e2]; exact r8
    · rw [hlen, cR, BitVec.toNat_ofNat]; omega
  have hL' := lvm_mk hLv hBX (by rw [hnX]) (by omega) (fun y h1 h2 => kZ y (.inr (by omega))
      (Tactic.ne_of_toNat (by rw [e224]; exact Nat.ne_of_lt (h2.trans_le (Nat.sub_le_sub_left (by decide) _))))
      (Tactic.ne_of_toNat (by rw [e360]; exact Nat.ne_of_lt (h2.trans_le (Nat.sub_le_sub_left (by decide) _)))))
    g0 g8 g16 hg (vecT_of3 hLv.aV (by rw [hnX]) a0 a8 a16)
    (by rw [kF _ (by decide) (by decide) (by decide), pA]; exact hLv.aP)
    (by unfold FreshV; rw [cA, pA]; exact hLv.aF) (by unfold ApartV; rw [cA, pA, cG, pG]; exact hLv.ag)
    rV (by unfold FreshV; rw [cR, pR]; exact hLv.rF) (by unfold ApartV; rw [cR, pR, cG, pG]; exact hLv.rg)
  refine ⟨hlen, cR, pR, lA, ⟨by rw [kF _ (by decide) (by decide) (by decide)]; exact hRd.1, ?_⟩, hL'⟩
  rw [cR, kF _ (by decide) (by decide) (by decide)]; exact hRd.2

/-- **The round pushed** (step 127, pc 254): the memory as the six stores over a memory with `LvM`; `x9` the
    challenge's end in `alphas`, `x13` the rounds' pointer, `x22` their new length, `x18` the rounds left. -/
def UInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  ∃ (M : MachineState) (n : Nat) (a v0 v1 v2 v3 x k9 k18 : Word), R .x2 = top + 18446744073709550912#64 ∧
    R .x27 = BitVec.ofNat 64 (n + 1) ∧ vecLen M (top + 18446744073709551296#64) = BitVec.ofNat 64 (n + 1) ∧
    R .x9 = k9 + 16#64 ∧ k9 = BitVec.ofNat 64 (16 * n) ∧ R .x13 = M.getMem (top + 18446744073709551352#64) ∧
    x = BitVec.ofNat 64 r ∧ R .x22 = x + 1#64 ∧ R .x18 = k18 + 18446744073709551615#64 ∧
    k18 = BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    r < (vecCap M (top + 18446744073709551344#64)).toNat ∧
    vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧ RdW top lv M ∧ LvM env ret top regs m lv M ∧
    X = (((((M.setMem (top + 18446744073709551224#64) a).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5) v0).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 8#64) v1).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 16#64) v2).setMem
      (M.getMem (top + 18446744073709551352#64) + x <<< 5 + 24#64) v3).setMem
      (top + 18446744073709551360#64) (x + 1#64)

set_option rv_sym.heap true in
/-- **The round's four words stored** (steps 109 to 126) at `ptr + 32 r` of the rounds, their length raised. -/
theorem pr_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {lv r : Nat}
    (hok : ∀ R X, UInv env ret top regs m lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, TInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨n, h2, h27, hlen, h9, h23, hr, h18, hlr, hRd, hLv⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  clear hB
  rv_introT h2
  have hY := PLift.up (And.intro hLv hRd)
  clear hLv hRd
  rv_symT hp stop [254] with [hstk]
  all_goals have E := rl_goals hY.down.1 hW hr h23
  rotate_right
  · gen_mem
    apply hok
    exact ⟨M, n, _, _, _, _, _, R .x23, R .x9, R .x18, rfl, h27, hlen, rfl, h9, rfl, h23, rfl, rfl, h18, hr, hlr,
      hY.down.2, hY.down.1, hXe.symm⟩
  all_goals
    first
      | with_reducible exact E.1 | with_reducible exact E.2.1 | with_reducible exact E.2.2.1
      | with_reducible exact E.2.2.2.1 | with_reducible exact E.2.2.2.2.1 | with_reducible exact E.2.2.2.2.2.1
      | with_reducible exact E.2.2.2.2.2.2.1 | with_reducible exact E.2.2.2.2.2.2.2

set_option rv_sym.heap true in
/-- **The round done** (steps 127 to 129): the transcript's address reloaded; to the loop's head with `RInv (r + 1)`,
    or past the loop with `AInv` when the rounds are full. -/
theorem ps_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (hrl : ∀ R M, RInv env ret top regs m lv (r + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, UInv env ret top regs m lv r R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, X⟩ := by
  intro R X ⟨M, n, a, v0, v1, v2, v3, x, k9, k18, h2, h27, hlen, h9, hk9, h13, hx, h22, h18, hk18, hr, hlr, hRd,
    hLv, hX⟩
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  clear hpre
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hLv.base.1.1.1 hLv.base.1.1.2.1
  obtain ⟨lR, cR, pR, lA, hRdX, hLvX⟩ := pq hLv hRd hO0 hstk hnx hr hx hX
  obtain ⟨-, e13, -, -, -, hc32⟩ := rnd_addr hLv hr
  have hC := (vecCap M (top + 18446744073709551344#64)).isLt
  have e : (R .x18).toNat = (vecCap M (top + 18446744073709551344#64)).toNat - r - 1 := by
    rw [h18, hk18, dec64 hr hC]
  have hx8 := hLvX.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hLvX.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  clear hB hLv hRd hX
  rv_introT h2
  have hY := PLift.up (And.intro hLvX hRdX)
  clear hLvX hRdX
  rv_symT hp stop [260, 482] with [hstk]
  · apply haf
    refine ⟨rfl, rfl, h27.trans (lA.trans hlen).symm, h13.trans (e13.trans pR.symm),
      by rw [h22, hx, lR]; exact succ64 r, ?_, hY.down.2, hY.down.1⟩
    rw [lR, cR]
    rw [hc] at e
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [BitVec.toNat_ofNat] at e
    omega
  · apply hrl
    have hne : (R .x18).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    refine ⟨rfl, hx8, rfl, h27.trans (lA.trans hlen).symm, by rw [h9, hk9, lA, hlen]; exact x9e n,
      by rw [cR]; omega, ?_, lR, hY.down.2, hY.down.1⟩
    rw [cR]
    apply BitVec.eq_of_toNat_eq
    show (R .x18).toNat = _
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end Rv64mc.Proof.Whir.VerifyWhirT
