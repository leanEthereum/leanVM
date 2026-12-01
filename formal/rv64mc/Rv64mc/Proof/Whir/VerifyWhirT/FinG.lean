/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinG

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7b2, the checked query loop after `lanes_of`: how the
  final level's facts cross a call that writes only into blocks allocated since a bound `N` (`base_call_f`,
  `fin_call_f`), and `fold_row` over the row (template steps 731 to 736, program counters 1462 to 1472).

  ## Main definitions

  * `L2Inv`

  ## Main results

  * `base_call_f`, `fin_call_f`, `sliceR_of_vecT`, `f7_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinF
import Rv64mc.Proof.Whir.FoldRowT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (SliceKT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` across a call** from `sp` writing at most words allocated since the entry, below `NEXT` at the call;
    every frame word read as before. -/
theorem base_call_f {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (env.next m).toNat ≤ a.toNat ∧ a.toNat < (env.next M).toNat)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    BaseM env ret top regs m X := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hT := tr_frame hB hO0 (by tn) (by omega) hf fun a ha => by have := hout a ha; omega
  obtain ⟨hM, -, hO, hP0⟩ := hB
  have hsp : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  refine ⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => Tactic.mw_fresh ?_) (fun a h1 h2 =>
    hk a (Tactic.le_of_toNat (by omega)) fun h => ?_), hT.1, OwnedT.of_next hO hf.1 hT.2, hT.2.trans hP0⟩
  · have := hout a ha; have := hf.1; omega
  · have := hout a h; omega

/-- **`FinM` across a call** from `sp` writing at most words of `[N, NEXT)` at the call, `N` at or above the entry's
    `NEXT` and `glued`'s buffer; every frame word read as before. -/
theorem fin_call_f {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv N : Nat}
    {out' : Word → Prop} (hF : FinM env ret top regs m lv M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → N ≤ a.toNat ∧ a.toNat < (env.next M).toNat) (hN : (env.next m).toNat ≤ N)
    (hgN : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤ N)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a) :
    FinM env ret top regs m lv X ∧ ∀ a : Word, top.toNat - 704 ≤ a.toNat → X.getMem a = M.getMem a := by
  have hlay := env.layout
  have hnM := hF.1.base.1.1.2.1
  have b1 := base_call_f hF.1.base hO0 hlim hf hc hs (fun a ha => by have := hout a ha; omega) hk
  have rd : ∀ a : Word, top.toNat - 704 ≤ a.toNat → X.getMem a = M.getMem a := fun a h1 =>
    hk a (Tactic.le_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) fun ho => by
      have := hout a ho; omega
  refine ⟨fin_keep hF b1 hf.1 (by omega) (fun a h1 _ _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1))
    fun b h1 h2 => ?_, rd⟩
  have hgl := hF.1.g.1.2.1.2.2.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hgl
  rcases hgl with h | ⟨-, h, -⟩
  · omega
  · unfold Env.Live at h
    refine hf.getMem_below_next hnM (by omega) fun ho => ?_
    have := hout b ho
    rcases hgN with h' | h'
    · rw [h'] at h2; simp only [BitVec.toNat_ofNat] at h2; omega
    · omega

/-- A vector of 32-byte elements gives its buffer in a window and 8-byte aligned, unless empty. -/
theorem sliceR_of_vecT {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 32)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (vecLen M a).toNat = 0 ∨ (InWin env (vecPtr M a) (32 * (vecLen M a).toNat) ∧ (vecPtr M a).toNat % 8 = 0) := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [← e1, ← e2] at hb
  by_cases h0 : (vecLen M a).toNat = 0
  · exact .inl h0
  · rcases hb with hb | hb
    · omega
    · refine .inr ⟨?_, hb.2.2⟩
      rcases Runtime.VecReprT.BufT.inWin (.inr hb) hnx with h0' | hw
      · omega
      · exact inWin_mono hw (by have := Nat.mul_le_mul_right 32 hl; omega)

/-- **After `fold_row`** (step 737), `n` queries and `k` rows left (both positive): the stack pointer, the rows'
    cursor `x9` and byte count `x27`, the queries' cursor `x23` and byte count `x24`, the rounds' pointer `x26` and
    length `x22`; the rows `SlicesT`; the folded scalars `SliceE`; `alphas`' length at `sp + 0x130`; `FinM`. -/
def L2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x26 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧ 0 < n ∧
    R .x24 = BitVec.ofNat 64 (8 * n) ∧ InWin env (R .x23) (8 * n) ∧ (R .x23).toNat % 8 = 0 ∧ 0 < k ∧
    R .x27 = BitVec.ofNat 64 (16 * k) ∧ 16 * k < 2 ^ 64 ∧ SlicesT env M (R .x9) k ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M

set_option rv_sym.heap true in
/-- **`fold_row`** (steps 731 to 736) over the row at `sp + 0x1e8` and the rounds, to `L2Inv`. -/
theorem f7_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 704 + needF ≤ need)
    (hfr : FoldRowT.specT env p L.foldRow.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv n k N : Nat}
    (hok : ∀ R M, L2Inv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1474, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L1Inv env ret top regs m lv n k N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1462, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hsN, hmN, hgN, hS, h130, hF, hV, hfr'⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hP := PLift.up hpre
  clear hpre
  have hrw := sliceR_of_vecT hF.1.rV hnM
  rw [← h26, ← h22] at hrw
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22
    (And.intro hSl (And.intro hsN (And.intro hmN (And.intro hgN hfr')))))))))
  clear hF hS h130 h26 h22 hSl hsN hmN hgN hfr' hB
  rv_symT hp stop [1474] with [hL, hlim] using [hfr]
  · exact hV.2.2
  obtain ⟨hF, hS, h130, h26, h22, hSl, hsN, hmN, hgN, hfr'⟩ := hX.down
  have hB := hF.1.base
  have hlay := env.layout
  have hrow : ∀ a, Spec.Whir.FoldRow.Out (updReg (Tactic.rf (R Reg.x0) L.s44.hi (top + 18446744073709550912#64)
      (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (top + 18446744073709551400#64)
      (R Reg.x19) (R Reg.x26) (R Reg.x22) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (R Reg.x19)
      (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28)
      (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 2948#64)) M a →
      N ≤ a.toNat ∧ a.toNat < (env.next M).toNat := fun a ha => by
    simp only [Spec.Whir.FoldRow.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.E.byteSize] at ha
    obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := hV
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    · unfold Env.Live at hb
      rcases hfr' with h0 | h0
      · rw [h0] at hl; simp only [BitVec.toNat_ofNat] at hl; omega
      · exact ⟨by omega, by have := Nat.mul_le_mul_left 16 hl; omega⟩
  obtain ⟨hF1, rd⟩ := fin_call_f hF hO0 hlim hret1_14 hret1_16 hret1_15 hrow hmN hgN keep1_1
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 _ _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1)
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
  have hSl1 := slices_call hSl hret1_14 hB.1.1.2.1 fun a ha h => by have := hrow a ha; omega
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega)
  apply hok
  exact ⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
