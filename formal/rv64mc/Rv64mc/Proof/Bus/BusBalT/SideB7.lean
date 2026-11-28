/-
  Rv64mc.Proof.Bus.BusBalT.SideB7

  The block's inner loop (template labels 715 to 727): for each coordinate `i`, `add_scaled` of its terms, weighted
  by the weights' entry `i`, into the constant form (label 725, `pre725`, `cmem_add`); `panic_bounds_check` (label
  917) when the weights run out. The measure is the coordinates left; the bound `x21` ends the loop after the last
  coordinate.

  ## Main definitions

  * `AS7Pre`

  ## Main results

  * `crd_form`, `win_w`, `win_c`, `cur_c`, `dec22`, `il_loop`
-/

import Rv64mc.Proof.Bus.BusBalT.SideB6

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT TermsT)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- `add_scaled`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def AS7Pre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.AddScaledT.PreT env regs m

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **Coordinate `c` of block `j`**: the coordinates' buffer in the heap, below `NEXT` at the entry, aligned; the
    coordinate a `Form` in `M`, its terms below `NEXT` at the entry. -/
theorem crd_form {k j Nc c : Nat} {M1 M : MachineState} {t1 t2 t3 cnt : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : CnMem env ret top regs m k M1 t1 t2 t3 cnt j Nc M)
    (hk : k < 3) (hc : c < (NCm top k M1 j m).toNat) :
    0x10000000 ≤ (CPm top k M1 j m).toNat ∧
      (CPm top k M1 j m).toNat + 24 * (NCm top k M1 j m).toNat ≤ (env.next m).toNat ∧
      (CPm top k M1 j m).toNat % 8 = 0 ∧ FormT env M (CPm top k M1 j m + BitVec.ofNat 64 (24 * c)) ∧
      ((vecLen M (CPm top k M1 j m + BitVec.ofNat 64 (24 * c))).toNat = 0 ∨
        (vecPtr M (CPm top k M1 j m + BitVec.ofNat 64 (24 * c))).toNat +
          40 * (vecLen M (CPm top k M1 j m + BitVec.ofNat 64 (24 * c))).toNat ≤ (env.next m).toNat) := by
  obtain ⟨-, -, hV, hF, -⟩ := crd_ok hC hlim h hk
  have hb : BufT env m (NCm top k M1 j m) (CPm top k M1 j m) 24 := by
    have h0 := (Layout.FormReprT.vecT_buf hV).1
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at h0
    exact h0
  have hnx := (env.next m).isLt
  rcases hb with h0 | ⟨b1, b2, b3⟩
  · exact absurd h0 (by omega)
  unfold Env.Live at b2
  have hkeep : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb =>
    base_m hC hlim h.1.1 hb
  have hF' := FormsT.keep_below hF (.inr (by omega)) h.1.1.1.1.1 hkeep c hc
  have e : (CPm top k M1 j m + BitVec.ofNat 64 (24 * c)).toNat = (CPm top k M1 j m).toNat + 24 * c :=
    toNat_add_ofNat (by omega)
  have e8 : (CPm top k M1 j m + BitVec.ofNat 64 (24 * c) + 8#64).toNat = (CPm top k M1 j m).toNat + 24 * c + 8 := by
    rw [toNat_add_ofNat (by omega), e]
  have e16 : (CPm top k M1 j m + BitVec.ofNat 64 (24 * c) + 16#64).toNat =
      (CPm top k M1 j m).toNat + 24 * c + 16 := by rw [toNat_add_ofNat (by omega), e]
  have ep : vecPtr M (CPm top k M1 j m + BitVec.ofNat 64 (24 * c)) =
      vecPtr m (CPm top k M1 j m + BitVec.ofNat 64 (24 * c)) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hkeep _ (by rw [e8]; omega)
  have el : vecLen M (CPm top k M1 j m + BitVec.ofNat 64 (24 * c)) =
      vecLen m (CPm top k M1 j m + BitVec.ofNat 64 (24 * c)) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; exact hkeep _ (by rw [e16]; omega)
  refine ⟨b1, by omega, b3, hF', ?_⟩
  rw [ep, el]
  exact (hF c hc).foot.imp id fun h => h.2.1

/-- The weights' entry `c` (cursor `a + 8 + 16 c`): both words in a window, aligned. -/
theorem win_w {a : Word} {w c : Nat} (hw : inWindow a (16 * w) = true) (ha : a.toNat % 8 = 0) (hc : c < w) :
    inWindow (a + 8#64 + BitVec.ofNat 64 (16 * c) + 18446744073709551608#64) 8 = true ∧
      (a + 8#64 + BitVec.ofNat 64 (16 * c) + 18446744073709551608#64).toNat % 8 = 0 ∧
      inWindow (a + 8#64 + BitVec.ofNat 64 (16 * c)) 8 = true ∧
      (a + 8#64 + BitVec.ofNat 64 (16 * c)).toNat % 8 = 0 := by
  rw [inWindow_iff] at hw
  have hb : a.toNat + 16 * w ≤ 0xc0000000 := by omega
  have e1 : (a + 8#64 + BitVec.ofNat 64 (16 * c)).toNat = a.toNat + 8 + 16 * c := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e2 : (a + 8#64 + BitVec.ofNat 64 (16 * c) + 18446744073709551608#64).toNat = a.toNat + 16 * c := by
    rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
  rw [inWindow_iff, inWindow_iff, e1, e2]
  omega

/-- The coordinate `c`'s pointer and length words (cursor `q + 16 + 24 c`): in the heap's window, aligned. -/
theorem win_c {q : Word} {n c : Nat} (h1 : 0x10000000 ≤ q.toNat) (h2 : q.toNat + 24 * n ≤ 0x78000000)
    (h3 : q.toNat % 8 = 0) (hc : c < n) :
    inWindow (q + 16#64 + BitVec.ofNat 64 (24 * c) + 18446744073709551608#64) 8 = true ∧
      (q + 16#64 + BitVec.ofNat 64 (24 * c) + 18446744073709551608#64).toNat % 8 = 0 ∧
      inWindow (q + 16#64 + BitVec.ofNat 64 (24 * c)) 8 = true ∧
      (q + 16#64 + BitVec.ofNat 64 (24 * c)).toNat % 8 = 0 := by
  have e1 : (q + 16#64 + BitVec.ofNat 64 (24 * c)).toNat = q.toNat + 16 + 24 * c := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e2 : (q + 16#64 + BitVec.ofNat 64 (24 * c) + 18446744073709551608#64).toNat = q.toNat + 8 + 24 * c := by
    rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
  rw [inWindow_iff, inWindow_iff, e1, e2]
  omega

/-- The coordinates' cursor as the coordinate's header: `q + 16 + 24 c - 8` and `q + 16 + 24 c`. -/
theorem cur_c (q : Word) (c : Nat) :
    q + 16#64 + BitVec.ofNat 64 (24 * c) + 18446744073709551608#64 = q + BitVec.ofNat 64 (24 * c) + 8#64 ∧
      q + 16#64 + BitVec.ofNat 64 (24 * c) = q + BitVec.ofNat 64 (24 * c) + 16#64 := by
  constructor <;> apply BitVec.eq_of_toNat_eq <;> tn

/-- The weights' count left, decremented: nonzero, so `c` is below the weights' length. -/
theorem dec22 {w : Word} {W c : Nat} (h : w.toNat = W + 1 - c) (hc : c ≤ W) (hW : W + 1 < 2 ^ 64)
    (hne : ¬ w + 18446744073709551615#64 = 0#64) : c < W ∧ (w + 18446744073709551615#64).toNat = W - c := by
  have e : (w + 18446744073709551615#64).toNat = W - c := by
    have := hW
    rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]; omega
  refine ⟨?_, e⟩
  by_contra hcw
  exact hne (BitVec.eq_of_toNat_eq (by rw [e]; simp only [BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The inner loop** (labels 715 to 727). -/
theorem il_loop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nB : Nat} (hnS : 1152 + nS ≤ need) (hnB : 1152 + nB ≤ need)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 cnt : Word) (j : Nat)
    (hnext : ∀ R M, BFInv env ret top regs m k M1 t1 t2 t3 cnt j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1454, ret, top⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ c, c + d = (NCm top k M1 j m).toNat ∧ ILInv env ret top regs m k M1 t1 t2 t3 cnt j c R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1430, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hadd' : HoldsT env p L.addScaled.idx nS (AS7Pre env) (Layout.AddScaledFreshT.PostT env)
      Layout.AddScaledT.OutT AbortStop := by unfold AS7Pre; exact hadd
  refine Total.loop (I := rvIsa) _ fun d R M ⟨c, hcd, hI⟩ ih => ?_
  obtain ⟨h2, h8, hk3, h24, h9, h20, h22, h26, h23, h21, hcn, hcw, Nc, hM⟩ := hI
  have hB := hM.1.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x24 = BitVec.ofNat 64 j ∧
      R .x9 = BitVec.ofNat 64 k ∧ R .x20 = BB top k M1 j ∧
      R .x26 = RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) ∧
      R .x23 = CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) := ⟨h2, h8, h24, h9, h20, h26, h23⟩
  obtain ⟨q1, q2, q3, hFc, hTc⟩ := crd_form hC hlim hM hk3 hcn
  have hww := wts_ok hM hk3
  have hwl := inWindow_iff.mp hww.1
  have hhe := hW.heapEnd_le
  have hY := PLift.up (And.intro (win_w hww.1 hww.2 (c := c)) (And.intro
    (win_c q1 (by omega) q3 hcn) (And.intro hFc (And.intro hTc hwl))))
  have hX := PLift.up hM
  clear hB h2 h8 h24 h9 h20 h26 h23 hM q1 q2 q3 hFc hTc hww hwl
  generalize hQd : RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) = Qw at hR
  generalize hCd : CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) = Cw at hR
  generalize hBd : BB top k M1 j = B at hR
  generalize hr22 : R .x22 = w22 at h22
  generalize hr21 : R .x21 = w21 at h21
  rv_introT hR
  rv_symT hp stop [1430, 1454] with [hL, hlim, hnS, hnB] using [hadd', hpb]
  all_goals
    obtain ⟨hqw, hcw', hFc, hTc, hwl⟩ := hY.down
    subst hQd hCd hBd
    have hW1 : (RW top k 56 M1).toNat + 1 < 2 ^ 64 := by omega
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).1
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).2.1
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).2.2.1
  · exact (hqw (dec22 h22 hcw hW1 (by rw [← hr22]; exact hc)).1).2.2.2
  · exact hcw'.1
  · exact hcw'.2.1
  · exact hcw'.2.2.1
  · exact hcw'.2.2.2
  · unfold AS7Pre
    obtain ⟨c1, c2⟩ := cur_c (CPm top k M1 j m) c
    refine pre725 hW hlim hX.down (Layout.FormReprT.vecT_buf hFc.1).1 hFc.2
      (hTc.imp id fun h => by have := hX.down.2.2.2.2.2.2.1; omega) ?_ ?_ ?_ ?_ <;>
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
    · rw [c1, Runtime.VecHdrT.vecPtr_eq]
    · rw [c2, Runtime.VecHdrT.vecLen_eq]
  all_goals
    have hout : ∀ a, Layout.AddScaledT.OutT
        (updReg
          (Tactic.rf (R Reg.x0) L.s43.hi (top + 18446744073709550464#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6)
            (R Reg.x7) (regs Reg.x10) (BitVec.ofNat 64 k) (top + 18446744073709551440#64)
            (MachineState.getMem M (CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) + 18446744073709551608#64))
            (MachineState.getMem M (CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c)))
            (MachineState.getMem M (RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) + 18446744073709551608#64))
            (MachineState.getMem M (RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c))) (R Reg.x15) (R Reg.x16)
            (R Reg.x17) (R Reg.x18) (R Reg.x19) (BB top k M1 j) (R Reg.x21) (R Reg.x22 + 18446744073709551615#64)
            (CPm top k M1 j m + 16#64 + BitVec.ofNat 64 (24 * c) + 24#64) (BitVec.ofNat 64 j) (R Reg.x25)
            (RW top k 48 M1 + 8#64 + BitVec.ofNat 64 (16 * c) + 16#64) (R Reg.x27) (R Reg.x28) (R Reg.x29)
            (R Reg.x30) (R Reg.x31))
          Reg.x1 (L.base + 2904#64)) M a →
        InRange (CC top) 24 a ∨ InRange (vecPtr M (CC top)) (40 * (vecCap M (CC top)).toNat) a := fun a h => by
      simpa only [Layout.AddScaledT.OutT, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] using h
    have hM2 := cmem_add hC hW hlim hX.down hret2_14 hret2_25 hret2_15 hout keep2_1
      ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hret2_22⟩ hret2_23 hret2_24
    obtain ⟨hcW, e22⟩ := dec22 h22 hcw hW1 (by rw [← hr22]; exact hc_1)
  · have hc1 : c + 1 < (NCm top k M1 j m).toNat := by
      by_contra hn
      exact hc (by rw [hr22, hr21]; exact BitVec.eq_of_toNat_eq (by rw [e22, h21]; omega))
    refine ih (d - 1) _ _ (by omega) ⟨c + 1, by omega, ⟨rfl, rfl, hk3, rfl, rfl, rfl, ?_, ?_, ?_, ?_, hc1,
      by omega, Nc, hM2⟩⟩
    · simp only [Tactic.rf_get_x22]; rw [hr22, e22]; omega
    · simp only [Tactic.rf_get_x26]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x23]; apply BitVec.eq_of_toNat_eq; tn
    · simp only [Tactic.rf_get_x21]; rw [hr21]; exact h21
  · exact hnext _ _ ⟨rfl, rfl, hk3, rfl, rfl, rfl, Nc, hM2⟩

end Rv64mc.Proof.Bus.BusBalT
