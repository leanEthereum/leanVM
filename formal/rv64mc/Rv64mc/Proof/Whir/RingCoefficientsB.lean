/-
  Rv64mc.Proof.Whir.RingCoefficientsB

  `verifier::ring_switch::ring_coefficients(f, g)` never aborts where the heap at entry holds `rcBudget` (`specB`):
  `RingCoefficientsT`'s contract with no stopping set under `PreB`. The coefficients' block of capacity `64` takes
  `1031`, `powers`' copy of `g` `16 g.len + 7`, and each of the eight passes' `reserve(g.len)` at most its stated
  budget, which `pass` bounds: the capacity stays at most `64 + 2 len` (`reserve` grows only when `len + g.len`
  exceeds the capacity, and then to at most `max(2 cap, len + g.len, 8)`), and the length before a pass is at most
  `7 g.len`. The passes (`outerB`) and the loops after each `reserve` (`Parts`' `prodsB`, `frobsB`) carry `Nx`, the
  heap after `NEXT` holding the passes left.

  ## Main definitions

  * `rcBudget`, `PreB`, `specB`, `CopyW`

  ## Main results

  * `outerB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.RingCoefficientsB.Parts
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Whir.RingCoefficientsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReserveSpecBW)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.RingCoefficientsT
open Rv64mc.Gen.Verifier.RingSwitch.RingCoefficients (Link tmpl)

/-- `ring_coefficients`' heap: the coefficients' first block (`64` `E`s), `powers` (`g.len` `E`s, `a3`), eight
    passes. -/
def rcBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  1038 + 16 * (regs .x13).toNat + 8 * pass (regs .x13).toNat

/-- The precondition with no abort: `PreT`, `Fits`, `f` `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env rcBudget regs m ∧ Placed env m (regs .x11) 128

/-- **`ring_coefficients` with no abort**, to `RingCoefficientsT`'s postcondition, writing at most the slot. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (SretOut Layouts.Vec.byteSize)

/-- `memcpy` with its heap use (`NEXT` kept), the destination `Placed` (`BoolB0.memcpyW`). -/
def CopyW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need
    (fun regs m => CopyPreT false env regs m ∧ ((regs .x12).toNat = 0 ∨ Placed env m (regs .x10) (regs .x12).toNat))
    (fun regs m r' m' => CopyPostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) CopyOut

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A pass's `reserve(g.len)` fits** the heap `Nx` leaves. -/
theorem fits_res {env : Env} {top : Word} {M : MachineState} {R : Reg → Word} {n k : Nat} (hk1 : 1 ≤ k)
    (hk8 : k ≤ 8) (hR10 : R .x10 = top + 18446744073709551488#64) (hR11 : (R .x11).toNat = n)
    (hx : Nx env top n k ((8 - k) * n) M)
    (h504 : (M.getMem (top + 18446744073709551504#64)).toNat = (8 - k) * n) :
    (env.next M).toNat + reserveBudget 16 R M + (k - 1) * pass n ≤ env.heapEnd.toNat := by
  obtain ⟨hx1, hx2⟩ := hx
  unfold reserveBudget
  rw [hR10, hR11, (hdr top M).2.2.1, (hdr top M).2.2.2.2]
  have h7 : (8 - k) * n ≤ 7 * n := Nat.mul_le_mul_right _ (by omega)
  have hkP : (k - 1) * pass n + pass n = k * pass n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
  have hpn : pass n = 576 * n + 2183 := rfl
  omega

theorem fits_resF {env : Env} {top : Word} {M : MachineState} {R : Reg → Word} {n k : Nat} (hk1 : 1 ≤ k)
    (hk8 : k ≤ 8) (hR10 : R .x10 = top + 18446744073709551488#64) (hR11 : (R .x11).toNat = n)
    (hx : Nx env top n k ((8 - k) * n) M)
    (h504 : (M.getMem (top + 18446744073709551504#64)).toNat = (8 - k) * n) : Fits env (reserveBudget 16) R M := by
  have := fits_res hk1 hk8 hR10 hR11 hx h504
  unfold Fits; omega

/-- **After a pass's `reserve(g.len)`**: `Nx` with one pass fewer, the capacity bounded by the length after the
    pass. -/
theorem nx_res {env : Env} {top : Word} {M m1 : MachineState} {R : Reg → Word} {n k : Nat} {P : Prop}
    (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hR10 : R .x10 = top + 18446744073709551488#64) (hR11 : (R .x11).toNat = n)
    (hx : Nx env top n k ((8 - k) * n) M)
    (h504 : (M.getMem (top + 18446744073709551504#64)).toNat = (8 - k) * n)
    (hb : (env.next m1).toNat ≤ (env.next M).toNat + reserveBudget 16 R M)
    (hroom : n ≤ (vecCap M (top + 18446744073709551488#64)).toNat -
        (vecLen M (top + 18446744073709551488#64)).toNat →
      vecCap m1 (top + 18446744073709551488#64) = vecCap M (top + 18446744073709551488#64) ∧ P)
    (hd : (vecCap m1 (top + 18446744073709551488#64)).toNat ≤ 2 * (vecCap M (top + 18446744073709551488#64)).toNat ∨
      (vecCap m1 (top + 18446744073709551488#64)).toNat ≤ (vecLen M (top + 18446744073709551488#64)).toNat + n ∨
      (vecCap m1 (top + 18446744073709551488#64)).toNat ≤ 8) :
    Nx env top n (k - 1) ((9 - k) * n) m1 := by
  have hf := fits_res hk1 hk8 hR10 hR11 hx h504
  have hx2 := hx.2
  rw [(hdr top m1).2.2.1, (hdr top M).2.2.1, (hdr top M).2.2.2.2] at hroom hd
  have e9 : (9 - k) * n = (8 - k) * n + n := by
    rw [show 9 - k = (8 - k) + 1 by omega, Nat.add_mul, Nat.one_mul]
  refine ⟨by omega, ?_⟩
  by_cases hr : n ≤ (M.getMem (top + 18446744073709551488#64)).toNat - (M.getMem (top + 18446744073709551504#64)).toNat
  · rw [(hroom hr).1]; omega
  · omega

set_option rv_sym.heap true in
/-- **The passes with no abort**: `outer` with `Nx` carried; `reserve(g.len)` within one `pass`. -/
theorem outerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 144 + needR ≤ need) (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {q : Word} (hn16 : 16 * (regs .x13).toNat < 2 ^ 32) (hwf : InWin env (regs .x11) 128)
    (haf : (regs .x11).toNat % 8 = 0)
    (hfin : ∀ R M, FinInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩)
    (hin : ∀ k, (∀ R M, 2 ≤ k → OInv env ret top regs m q (k - 1) R M ∧
          Nx env top (regs .x13).toNat (k - 1) ((8 - (k - 1)) * (regs .x13).toNat) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, MInv env ret top regs m q k j R M ∧
          Nx env top (regs .x13).toNat (k - 1) ((9 - k) * (regs .x13).toNat) M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInv env ret top regs m q k R M ∧ Nx env top (regs .x13).toNat k ((8 - k) * (regs .x13).toNat) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => OInv env ret top regs m q k R M ∧
    Nx env top (regs .x13).toNat k ((8 - k) * (regs .x13).toNat) M) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, h22, h23, h25, -, hk1, hk8, h480, h504, hP, hM, hB⟩, hx1, hx2⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := id hB
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hwl := hwf.lt
  obtain ⟨bc, bp, -, -, -⟩ := hdr top M
  have e9 : (9 - k) * (regs .x13).toNat = (8 - k) * (regs .x13).toNat + (regs .x13).toNat := by
    rw [show 9 - k = (8 - k) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rv_introT hI
  have hfa : (regs .x11 + R .x22).toNat = (regs .x11).toNat + 16 * (8 - k) := by
    rw [BitVec.toNat_add, h22]; omega
  have hd0 := hwf.dword hW haf hfa (by omega) (by omega)
  have hd8 := hwf.dword_add (k := 8) hW haf hfa (by omega) (by omega)
  rv_symT hp stop [96, 126, 172] through [92] with [hL, hlim] using [hres]
  -- `reserve`'s precondition
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  · rw [bc, bp]; exact .inr (by unfold Env.Live; omega)
  · rw [bc]; exact hb2
  · rw [bc, bp]; exact .inr ⟨hb4, by unfold Env.Live; omega, hb6⟩
  · rw [bc]; exact hb2
  · exact fits_resF hk1 hk8 rfl rfl ⟨hx1, hx2⟩ h504
  all_goals
    obtain ⟨hM1, hB1, hP1, hroom, g504, rd1⟩ := res_ok (n := (regs .x13).toNat) hlim hM hB hP hret1_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep1_1 hret1_27 hret1_15 hret1_16 hret1_17 hret1_18 hret1_22 hret1_23
    have r : ∀ c : Word, ∀ d, c.toNat + d = 2 ^ 64 → d ≤ 144 → d ≠ 128 → d ≠ 120 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c d hc' hd h1 h2 => by
      have e : (top + c).toNat = top.toNat - d := by rw [BitVec.toNat_add]; omega
      exact rd1 c (by omega) (by omega) (by omega)
    have hN1 := nx_res (hb := hret1_26) (hroom := hret1_17) (hd := hret1_25) hk1 hk8
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) ⟨hx1, hx2⟩ h504
    clear hret1_25 hret1_26
  -- `g` empty, the last pass: the exit
  · have h := congrArg BitVec.toNat hc
    rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat] at h
    have hn0 : (regs .x13).toNat = 0 := by rw [hc_1]; rfl
    refine hfin _ _ ⟨rfl, ?_, ?_, hM1, hB1⟩
    · rw [r _ 136 rfl (by omega) (by omega) (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega) (by omega) (by omega), h504, hn0, Nat.mul_zero, Nat.mul_zero]
  -- `g` empty: the next pass
  · have hn0 : (regs .x13).toNat = 0 := by rw [hc_1]; rfl
    have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat (by omega), BitVec.toNat_ofNat]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, ?_, h23, h25, rfl, by omega, by omega, ?_, ?_, hP1, hM1,
      hB1⟩, by rw [show 8 - (k - 1) = 9 - k by omega]; exact hN1⟩
    all_goals try simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [r _ 136 rfl (by omega) (by omega) (by omega)]; exact h480
    · rw [r _ 112 rfl (by omega) (by omega) (by omega), h504, hn0, Nat.mul_zero, Nat.mul_zero]
  -- the products' loop
  · have hn0 : (regs .x13).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hP.resolve_left hn0
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := id hB1
    clear hx1 hx2
    have hl : (m1.getMem (top + 18446744073709551504#64)).toNat = (8 - k) * (regs .x13).toNat := by rw [g504, h504]
    have hs4 := shl4 (x := m1.getMem (top + 18446744073709551504#64)) (by omega)
    refine hin k (fun R' M' h2 h' => ih (k - 1) R' M' (by omega) h') (regs .x13).toNat _ _ ⟨⟨⟨rfl, rfl, rfl, rfl,
      h22, h23, h25, rfl, hk1, hk8, ?_, ?_, hP1, hM1, hB1⟩, ?_, by omega, Nat.le_refl _, ?_, ?_, ?_⟩, hN1⟩
    all_goals try simp only [Tactic.rf]
    · rw [r _ 136 rfl (by omega) (by omega) (by omega)]; exact h480
    · rw [g504]; exact h504
    · rw [BitVec.toNat_add, hl]; omega
    · rw [toNat_add_ofNat (by omega)]
    · rw [toNat_add_ofNat (by rw [BitVec.toNat_add, hs4]; omega), BitVec.toNat_add, hs4]; omega
    · omega

set_option rv_sym.heap true in
/-- **`ring_coefficients` never aborts where the heap holds `rcBudget`**: the coefficients' block and `powers`'
    under `Fits`, the copy, then the passes with every pass's room. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needH needU needF needM : Nat} (hnR : 144 + needR ≤ need) (hnA : 144 + needA ≤ need)
    (hnH : 144 + needH ≤ need) (hnU : 144 + needU ≤ need) (hnF : 144 + needF ≤ need) (hnM : 144 + needM ≤ need)
    (hres : ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH) (hmul : MulW env p L.mul.idx needU)
    (hfr : FrobW env p L.frobenius8.idx needF) (hcp : CopyW env p L.memcpy.idx needM) :
    specB env p i need := by
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)]
  have hn16 : 16 * (regs .x13).toNat < 2 ^ 32 := by
    rcases hpre_12 with h | ⟨h, -⟩
    · omega
    · unfold InWin at h; have := hpre_16.heapEnd_le; omega
  have hfin := fin_ok env p i L hp (by omega) hk hpre_3 hpre_15 hpre_16 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
  have hout := fun q => outerB env p i L hp hL hnR hres hpre_3 hpre_15 hpre_16 (q := q) hn16 hpre_10 hpre_11 hfin
    fun k hl => prodsB env p i L hp hL hnU hmul hpre_3 hpre_15 hpre_16 hn16
      (frobsB env p i L hp hL hnF hfr hpre_3 hpre_15 hpre_16 hn16 hfin hl)
  clear hfin
  have hF : (env.next m).toNat + rcBudget regs m ≤ env.heapEnd.toNat := hpre_13
  unfold rcBudget at hF
  have hpn : pass (regs .x13).toNat = 576 * (regs .x13).toNat + 2183 := rfl
  rv_symT hp stop [96] with [hL, (by omega : env.stackLimit.toNat + 144 ≤ top.toNat)] using [hal, hhe, hcp]
  -- the coefficients' block fits
  · unfold Fits allocBudget
    simp (disch := tn) only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, Env.next_setMem_stack]
    simp only [BitVec.toNat_ofNat]; omega
  all_goals
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hs4 : (regs .x13 <<< 4).toNat = 16 * (regs .x13).toNat := shl4 (by omega)
    have hlay := env.layout
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have hge := hpre_16.next_ge
    have hb1 := hret1_19
    unfold allocBudget at hb1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hb1
  -- `g` empty: `powers` dangling
  · have h0 : (regs .x13).toNat = 0 := by have := congrArg BitVec.toNat hc; simpa using this
    obtain ⟨r488, r496, rn⟩ := hdr_stores (c := 64#64) (q := r1 .x10) (s := regs .x10) (X := m1) hlim
    refine hout 8#64 8 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inl h0,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try rv_closeT
    rw [r488, r496, rn]
    have := hret1_18
    simp only [BitVec.toNat_ofNat] at this ⊢
    omega
  all_goals
    have hn0 : (regs .x13).toNat ≠ 0 := fun h => ‹¬ regs .x13 = 0#64› (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    obtain ⟨hg, hgo, hgl⟩ := hpre_12.resolve_left hn0
    have hgw := hg.lt
    rw [hpre_2] at hgo
  -- `alloc`'s and `memcpy`'s preconditions
  · rw [hs4]; omega
  · unfold allocBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4]
    omega
  · rw [hs4]; exact hgw
  · intro _ b h1 h2
    unfold InRange at h1 h2
    rw [hs4] at h1 h2
    have h3 := hret3_14.2.1
    have h16 := hret3_16
    have h18 := hret3_18
    rw [hs4] at h18
    omega
  · have h3 := hret3_14.2.1
    have h16 := hret3_16
    have h18 := hret3_18
    rw [hs4] at h18 ⊢
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), hg.inWindow hpre_16, ?_⟩
    rcases hgo with h | h
    · exact .inl (by omega)
    · have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
      exact .inr (by omega)
  -- `powers` copied from `g`
  · have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
    have h3 := hret3_14.2.1
    have h18 := hret3_18
    rw [hs4] at h18
    have rd5 : ∀ c : Word, top.toNat - 144 ≤ (top + c).toNat → m5.getMem (top + c) = m3.getMem (top + c) :=
      fun c h => keep5_1 _ (Tactic.le_of_toNat (by omega)) fun ho => by
        simp only [CopyOut, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ho
        rw [toNat_alignToDword, hs4] at ho
        omega
    refine hout (r3 .x10) 8 _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, .inr ⟨?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [rd5]
    all_goals try rv_closeT
    · simp only [Tactic.rf]; rw [BitVec.toNat_add, hs4]; omega
    · simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_add, hs4, BitVec.toNat_ofNat]; omega
    · have h5 := hret5_19
      have hb3 := hret3_19
      unfold allocBudget at hb3
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4] at hb3
      omega

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + rcBudget`: the slot and `g` `Owned`, `f` `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + rcBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hws, has, hos, hwf, haf, hg⟩, hf, hpf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hpl : ∀ {a : Word} {n : Nat}, env.Owned m (regs .x2) a n → Placed env m a n := fun ho =>
    ho.1.imp id fun h => by rw [ht] at h; omega
  refine ⟨⟨Runtime.WinB.InWin.lower hws (hpl hos) hn hge, has, hos, Runtime.WinB.InWin.lower hwf hpf hn hge, haf,
    ?_⟩, ?_, hpf⟩
  · rcases hg with h0 | ⟨hw, ho⟩
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw (hpl ho) hn hge, ho⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`ring_coefficients`' heap use**: `NEXT` at most `rcBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + rcBudget regs m)
      (SretOut Layouts.Vec.byteSize) :=
  HoldsT.within (Pre := PreB) (B := rcBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.RingCoefficientsB

/-- info: 'Rv64mc.Proof.Whir.RingCoefficientsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingCoefficientsB.total
