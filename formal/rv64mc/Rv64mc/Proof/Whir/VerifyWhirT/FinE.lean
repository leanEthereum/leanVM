/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinE

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7a5, the final level after its `merkle` (template steps
  711 to 721, program counters 1422 to 1442): the `Err` branch to the exit, the folded scalars' pointer spilled at
  `sp + 0x110`, the transcript's `checked` byte, and the start of the checked query loop: to the loop's head
  (step 722, `FQInv`) or past the loop (step 757, `CInv`).

  ## Main definitions

  * `SlicesT`, `FQInv`, `CInv`

  ## Main results

  * `slices_keep`, `slicesT_of`, `f5_ok`, `fin7a`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinD

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (SliceKT)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`k` opened rows at `s`** (16-byte slices, `merkle`'s result): their headers in a window, 8-byte aligned and
    allocated, each a `SliceKT`. -/
def SlicesT (env : Env) (M : MachineState) (s : Word) (k : Nat) : Prop :=
  k = 0 ∨ (InWin env s (16 * k) ∧ s.toNat % 8 = 0 ∧ env.Live M s (16 * k) ∧
    ∀ j < k, SliceKT env M (s + BitVec.ofNat 64 (16 * j)))

/-- **The rows kept** by a memory agreeing on their headers, `NEXT` no lower. -/
theorem slices_keep {env : Env} {M X : MachineState} {s : Word} {k : Nat} (h : SlicesT env M s k)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ a : Word, s.toNat ≤ a.toNat → a.toNat < s.toNat + 16 * k → X.getMem a = M.getMem a) :
    SlicesT env X s k := by
  rcases h with h | ⟨hw, ha, hl, hS⟩
  · exact .inl h
  refine .inr ?_
  have hlt := hw
  unfold InWin at hlt
  have := env.layout
  refine ⟨hw, ha, by unfold Env.Live at hl ⊢; omega, fun j hj => ?_⟩
  have e : (s + BitVec.ofNat 64 (16 * j)).toNat = s.toNat + 16 * j := toNat_add_ofNat (by omega)
  have k0 := hk (s + BitVec.ofNat 64 (16 * j)) (by omega) (by omega)
  have k8 := hk (s + BitVec.ofNat 64 (16 * j) + 8#64) (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega)
  have hj' := hS j hj
  unfold SliceKT at hj' ⊢
  rw [k0, k8]
  exact hj'.imp id fun ⟨h1, h2⟩ => ⟨by unfold Env.Live at h1 ⊢; omega, h2⟩

/-- A shift left of a word is a product modulo `2^64`. -/
theorem shl_w (x : Word) (s : Nat) : x <<< s = BitVec.ofNat 64 (2 ^ s * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

/-- **`merkle`'s rows**, from its result's `VecT` and each row's `SliceKT`. -/
theorem slicesT_of {env : Env} {M : MachineState} {a : Word} (hv : VecT env M a 16)
    (hs : ∀ j < (vecLen M a).toNat, SliceKT env M (vecPtr M a + BitVec.ofNat 64 (16 * j)))
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : SlicesT env M (vecPtr M a) (vecLen M a).toNat := by
  by_cases h0 : (vecLen M a).toNat = 0
  · exact .inl h0
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hv
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [← e1, ← e2] at hb
  rcases hb with hb | ⟨b1, b2, b3⟩
  · omega
  refine .inr ⟨?_, b3, by unfold Env.Live at b2 ⊢; have := Nat.mul_le_mul_right 16 hl; omega, hs⟩
  rcases Runtime.VecReprT.BufT.inWin (.inr ⟨b1, b2, b3⟩) hnx with h | hw
  · omega
  · exact inWin_mono hw (by have := Nat.mul_le_mul_right 16 hl; omega)

/-- A word `c` bytes below `t`, `416 < c ≤ 432`, lies in the final level's first spills. -/
theorem spill_at {t s c : Nat} (e : s + c = t) (h1 : 416 < c) (h2 : c ≤ 432) : t - 432 ≤ s ∧ s < t - 416 := by
  omega

/-- **The checked query loop's head** (step 722), `n` queries left (`n > 0`) and `k` opened rows: the stack pointer,
    the rounds' pointer `x26` and length `x22`, the queries' cursor `x11` and byte count `x24`, the rows' cursor `x9`
    and byte count `x27`; the folded scalars (`sp + 0x110`, `0x118`) `SliceE`; `alphas`' length at `sp + 0x130`;
    `FinM`. -/
def FQInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x26 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧ 0 < n ∧
    R .x24 = BitVec.ofNat 64 (8 * n) ∧ InWin env (R .x11) (8 * n) ∧ (R .x11).toNat % 8 = 0 ∧
    R .x27 = BitVec.ofNat 64 (16 * k) ∧ 16 * k < 2 ^ 64 ∧ SlicesT env M (R .x9) k ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M

/-- **Past the checked query loop** (step 757): the stack pointer; the folded scalars `SliceE`; `alphas`' length at
    `sp + 0x130`; `FinM`. -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M

set_option rv_sym.heap true in
/-- **The final level's rows** (steps 711 to 721): `merkle`'s `Err` to the exit, the folded scalars' pointer spilled,
    the `checked` byte: past the loop (`CInv`) when unchecked or no query, else the loop's head (`FQInv`). -/
theorem f5_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlp : ∀ R M n k, FQInv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F4Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1422, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h19, h20, h26, h22, hS, hq, h130, hF, hV⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hT5 := hB.2.1.2.1
  clear hpre
  have hR := And.intro h2 (And.intro h19 h20)
  rv_introT hR
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hq (And.intro h130 (And.intro h26
    (And.intro h22 hV))))))
  clear hF hS hq h130 h26 h22 hV hB
  rv_symT hp stop [1250, 1444, 1514] with [hstk]
  all_goals
    obtain ⟨hF, hS, hq, h130, h26, h22, hV⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnM := hB.1.1.2.1
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals
    obtain ⟨hF1, n1⟩ := fin_slot (a := top + 18446744073709551184#64) (v := R Reg.x23) hF hO0 hstk (by tn) (by tn)
      (.inr (.inl ⟨by tn, by tn⟩))
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) →
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem a = M.getMem a := fun a _ _ h3 _ =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (spill_at (by rw [e]; exact e1184)
        (by decide) (by decide)))
    obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (by omega) hk _ (.inl rfl)
    obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (by omega) hk _ (.inr (.inr rfl))
    have k1192 : (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551192#64) =
        M.getMem (top + 18446744073709551192#64) := by simp (disch := decide) only [getMem_setMem_off]
    have k1216 : (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551216#64) =
        M.getMem (top + 18446744073709551216#64) := by simp (disch := decide) only [getMem_setMem_off]
  all_goals try
    apply hpast
    exact ⟨rfl, by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩
  obtain ⟨hv, hsl⟩ := hV hc_1
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  have e8 : (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 := by decide
  have e16 : (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 := by decide
  rw [BitVec.add_assoc, BitVec.add_assoc, ← pS, ← lS] at hsl
  rw [e8] at pS
  rw [e16] at lS
  have hSl := slicesT_of hv hsl hnM
  have hstl : env.heapEnd.toNat ≤ env.stackLimit.toNat := by omega
  have hSl' := slices_keep (X := M.setMem (top + 18446744073709551184#64) (R Reg.x23)) hSl (by rw [n1])
    fun a h1 h2 => by
      rcases hSl with h0 | ⟨-, -, hl, -⟩
      · omega
      · unfold Env.Live at hl
        exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  rw [pS] at hSl'
  have hcap := hv.2.1.2.2.2
  have hlc := hv.2.2
  have hn : (R Reg.x24).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have hq' := hq.resolve_left hn
  apply hlp _ _ (R Reg.x24).toNat (vecLen M (top + 18446744073709551400#64)).toNat
  refine ⟨rfl, h26.trans pR.symm, h22.trans lR.symm, Nat.pos_of_ne_zero hn, by rw [shl_w]; rfl, hq'.1, hq'.2,
    by rw [← lS, shl_w (vecLen M (top + 18446744073709551400#64)) 4]; rfl, ?_, hSl',
    by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩
  have e1 : vecCap M (top + 18446744073709551400#64) =
      M.getMem (rvCapAt (top + 18446744073709551400#64)) := rfl
  rw [← e1] at hcap
  omega

/-- **Part 7a**: the final level from `BInv` (pc 1298) to the checked query loop's head (`FQInv`, pc 1444), past it
    (`CInv`, pc 1514), the exit (pc 1250) or an abort. -/
theorem fin7a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needS needP needM : Nat} (hnN : 704 + needN ≤ need) (hnG : 704 + needG ≤ need)
    (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need) (hnM : 704 + needM ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsq : SampleQueriesT.specT env p L.sampleQueries.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hmk : Transcript.MerkleT.specT env p L.merkle.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlp : ∀ R M n k, FQInv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ :=
  f1_ok env p i L hp hL hnN hns hstop hstk h16 hW hre hpre
    (f2_ok env p i L hp hL hnG hgc hstop hstk h16 hW hre hpre hexit
      (f3_ok env p i L hp hL hnS hnP hsq hpb hstop hstk h16 hW hre hpre hexit
        (f4_ok env p i L hp hL hnM hmk hstop hstk h16 hW hre hpre hexit
          (f5_ok env p i L hp hL (by omega) h16 hW hre hpre hexit hlp hpast))))

end Rv64mc.Proof.Whir.VerifyWhirT
