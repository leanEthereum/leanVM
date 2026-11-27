/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinF

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7b1, the checked query loop of the final level (head at
  template step 722, program counter 1444): the loop's exit past it (step 757), the row's slice and the query loaded,
  and `lanes_of` (the closure 86) into the slot `sp + 0x1e8` (steps 722 to 730, program counters 1444 to 1460).

  ## Main definitions

  * `L1Inv`

  ## Main results

  * `slices_call`, `row_ld`, `f6_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinE
import Rv64mc.Proof.Whir.LanesOfT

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

/-- **The rows kept by a call** whose `out` misses their headers. -/
theorem slices_call {env : Env} {M X : MachineState} {s sp : Word} {k : Nat} {out' : Word → Prop}
    (h : SlicesT env M s k) (hf : env.Frame sp out' M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out' a → ¬ (s.toNat ≤ a.toNat ∧ a.toNat < s.toNat + 16 * k)) : SlicesT env X s k := by
  refine slices_keep h hf.1 fun a h1 h2 => ?_
  rcases h with h0 | ⟨-, -, hl, -⟩
  · omega
  · unfold Env.Live at hl
    exact hf.getMem_below_next hnx (by omega) fun ho => hout a ho ⟨h1, h2⟩

/-- **The first row's header** (`k > 0`): its two words in a window and aligned, its words `SliceW`. -/
theorem row_ld {env : Env} {top : Word} {m M : MachineState} {s : Word} {k : Nat} (h : SlicesT env M s k)
    (hk : 0 < k) (hW : Windows env top m) :
    inWindow s 8 = true ∧ s.toNat % 8 = 0 ∧ inWindow (s + 8#64) 8 = true ∧ (s + 8#64).toNat % 8 = 0 ∧
      ExtRowT.SliceW env M (M.getMem s) (M.getMem (s + 8#64)) := by
  rcases h with h0 | ⟨hw, ha, -, hS⟩
  · omega
  have hlt := hw
  unfold InWin at hlt
  have := env.layout
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have h0 := hS 0 hk
  rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨(hw.sub (x := s) (w := 8) (Nat.le_refl _) (by omega)).inWindow hW, ha,
    (hw.sub (x := s + 8#64) (w := 8) (by omega) (by omega)).inWindow hW, by omega, ?_⟩
  unfold SliceKT at h0
  exact h0

/-- **A query** (`n > 0`): its word in a window and aligned. -/
theorem q_word {env : Env} {top : Word} {m : MachineState} {c : Word} {n : Nat} (h : InWin env c (8 * n))
    (hc : c.toNat % 8 = 0) (hn : 0 < n) (hW : Windows env top m) : inWindow c 8 = true ∧ c.toNat % 8 = 0 :=
  ⟨(h.sub (x := c) (w := 8) (Nat.le_refl _) (by omega)).inWindow hW, hc⟩

/-- **After `lanes_of`** (step 731), `n` queries and `k` rows left (both positive), `N` a bound of what the loop
    keeps on the heap: the stack pointer, the rows' cursor `x9` and byte count `x27`, the queries' cursor `x23` and
    byte count `x24`, the rounds' pointer `x26` and length `x22`; the rows `SlicesT`, below `N`; `glued`'s buffer
    and the entry's `NEXT` below `N`; the folded scalars `SliceE`; `alphas`' length at `sp + 0x130`; `FinM`; the row
    at `sp + 0x1e8` a vector of `E`s, its buffer at or above `N` unless empty. -/
def L1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv n k N : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x26 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧ 0 < n ∧
    R .x24 = BitVec.ofNat 64 (8 * n) ∧ InWin env (R .x23) (8 * n) ∧ (R .x23).toNat % 8 = 0 ∧ 0 < k ∧
    R .x27 = BitVec.ofNat 64 (16 * k) ∧ 16 * k < 2 ^ 64 ∧ SlicesT env M (R .x9) k ∧
    (R .x9).toNat + 16 * k ≤ N ∧ (env.next m).toNat ≤ N ∧
    (vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤ N) ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M ∧ VecT env M (top + 18446744073709551400#64) 16 ∧
    (vecCap M (top + 18446744073709551400#64) = 0#64 ∨ N ≤ (vecPtr M (top + 18446744073709551400#64)).toNat)

set_option rv_sym.heap true in
/-- **The loop's head and `lanes_of`** (steps 722 to 730): past the loop when no row is left (`CInv`), else the
    row's slice and the query loaded and `lanes_of` into `sp + 0x1e8`, to `L1Inv` with `N` the heap's `NEXT` at the
    head. -/
theorem f6_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needL : Nat} (hnL : 704 + needL ≤ need)
    (hlo : LanesOfT.specT env p L.closure0.idx needL)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv n k : Nat}
    (hpast : ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M N, L1Inv env ret top regs m lv n k N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1462, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, FQInv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h26, h22, hn, h24, hqw, hqa, h27, h16k, hSl, hS, h130, hF⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro h26 (And.intro h22
    (And.intro hSl (And.intro hqw (And.intro hqa (And.intro h24 h27)))))))))
  clear hF hS h130 h26 h22 hSl hqw hqa h24 h27 hB
  rv_symT hp stop [1514, 1462] with [hL, hlim] using [hlo]
  all_goals
    obtain ⟨hF, hS, h130, h26, h22, hSl, hqw, hqa, h24, h27⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · apply hpast; exact ⟨rfl, hS, h130, hF⟩
  all_goals
    have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => hc (by rw [h27, h0])
    have H := row_ld hSl hk hW
    have Hq := q_word hqw hqa hn hW
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact Hq.1
  · exact Hq.2
  · exact H.2.2.2.2
  have V1 : VecT env m1 (top + 18446744073709551400#64) 16 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have e400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  have hout : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (R Reg.x0) L.s43.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551400#64) (R Reg.x18) (M.getMem (R Reg.x9)) (M.getMem (R Reg.x9 + 8#64)) (R Reg.x14)
      (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (M.getMem (R Reg.x11)) (R Reg.x20) (R Reg.x21) (R Reg.x22)
      (R Reg.x11) (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
      Reg.x1 (L.base + 2924#64)) M a → top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize] at ha
    exact slot_in e400 ha.1 (by omega)
  have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_24 hret1_15 (fun a ha => .inl (hout a ha))
    keep1_1 hT.1 hT.2
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
  obtain ⟨cG, pG, -⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
  have hnM := hB.1.1.2.1
  have hSl1 := slices_call hSl hret1_14 hnM fun a ha h => by
    have := hout a ha
    rcases hSl with h0 | ⟨-, -, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega
  have hsN : (R .x9).toNat + 16 * k ≤ (env.next M).toNat := by
    rcases hSl with h0 | ⟨-, -, hl, -⟩
    · omega
    · exact hl
  have hgN : vecCap m1 (top + 18446744073709551320#64) = 0#64 ∨ (vecPtr m1 (top + 18446744073709551320#64)).toNat +
      80 * (vecCap m1 (top + 18446744073709551320#64)).toNat ≤ (env.next M).toNat := by
    have hgl := hF.1.g.1.2.1.2.2.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hgl
    rw [cG, pG]
    rcases hgl with h | ⟨-, h, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq h)
    · unfold Env.Live at h; exact .inr (by rw [Nat.mul_comm]; exact h)
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  apply hok _ _ (env.next M).toNat
  exact ⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn, h24, hqw, hqa, hk, h27, h16k, hSl1, hsN, hn0, hgN,
    by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1, V1, hret1_23⟩

end Rv64mc.Proof.Whir.VerifyWhirT
