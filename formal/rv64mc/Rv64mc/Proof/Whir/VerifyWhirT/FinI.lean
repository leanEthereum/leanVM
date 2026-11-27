/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinI

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7b4, the checked query loop after `Subspace::at`:
  `novel_eval` of the folded scalars at the query's points, the comparison with `fold_row`'s value (`WhirFinalQuery`
  to the exit), the cursors advanced, back to the loop's head or past the loop (template steps 744 to 756, program
  counters 1488 to 1512).

  ## Main results

  * `slices_tail`, `cur_tail`, `f9_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinH
import Rv64mc.Proof.Whir.NovelEvalT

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

/-- **The rows after the first.** -/
theorem slices_tail {env : Env} {M : MachineState} {s : Word} {k : Nat} (h : SlicesT env M s k) (hk : 0 < k) :
    SlicesT env M (s + 16#64) (k - 1) := by
  rcases h with h0 | ⟨hw, ha, hl, hS⟩
  · omega
  have hlt := hw
  unfold InWin at hlt
  have := env.layout
  have e : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  by_cases h1 : k - 1 = 0
  · exact .inl h1
  refine .inr ⟨hw.sub (by omega) (by omega), by omega, by unfold Env.Live at hl ⊢; omega, fun j hj => ?_⟩
  have := hS (j + 1) (by omega)
  rwa [show s + BitVec.ofNat 64 (16 * (j + 1)) = s + 16#64 + BitVec.ofNat 64 (16 * j) by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega] at this

/-- **A cursor advanced** over `n > 0` elements of `w` bytes: its byte count decremented, the rest in a window and
    aligned. -/
theorem cur_tail {env : Env} {c : Word} {n w : Nat} (h : InWin env c (w * n)) (hc : c.toNat % 8 = 0) (hn : 0 < n)
    (hw : w % 8 = 0) : InWin env (c + BitVec.ofNat 64 w) (w * (n - 1)) ∧ (c + BitVec.ofNat 64 w).toNat % 8 = 0 ∧
      w * n < 2 ^ 64 := by
  have hlt := h
  unfold InWin at hlt
  have := env.layout
  have hwn : w ≤ w * n := Nat.le_mul_of_pos_right _ hn
  have e : (c + BitVec.ofNat 64 w).toNat = c.toNat + w := toNat_add_ofNat (by omega)
  have e2 : w * (n - 1) = w * n - w := by rw [Nat.mul_sub_one]
  refine ⟨h.sub (by omega) (by omega), by omega, by omega⟩

/-- A byte count decremented: `8 n - 8`, `16 k - 16` as the code computes them. -/
theorem dec_w {a c : Nat} (hc : c ≤ a) (ha : a < 2 ^ 64) (hc' : c < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - c) = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ofNat_add_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show a + (2 ^ 64 - c) = (a - c) + 2 ^ 64 by omega, Nat.add_mod_right]

set_option rv_sym.heap true in
/-- **The query checked** (steps 744 to 756): `novel_eval`, the comparison (`WhirFinalQuery` to the exit), the cursors
    advanced, back to the head (`FQInv`) with one query and one row fewer, or past the loop (`CInv`). -/
theorem f9_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needV : Nat} (hnV : 704 + needV ≤ need)
    (hne : NovelEvalT.specT env p L.novelEval.idx needV)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv n k : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlp : ∀ R M, FQInv env ret top regs m lv (n - 1) (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R M, CInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L3Inv env ret top regs m lv n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1488, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h26, h22, hn, h24, hqw, hqa, hk, h27, h16k, hSl, hS, h130, hF⟩, hV⟩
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
  have hwk : NovelBasisT.SliceK env (M.getMem (top + 18446744073709551408#64))
      (M.getMem (top + 18446744073709551416#64)) := by
    obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    have := sliceU_of_vecT hV hnM
    rwa [pS, lS, show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide,
      show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at this
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro h130 (And.intro h26 (And.intro h22 (And.intro hSl
    (And.intro hqw (And.intro hqa (And.intro h24 h27))))))))
  clear hF h130 h26 h22 hSl hqw hqa h24 h27 hB hV
  rv_symT hp stop [1250, 1444, 1514] with [hL, hlim] using [hne]
  all_goals
    obtain ⟨hF, h130, h26, h22, hSl, hqw, hqa, h24, h27⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun a ha => False.elim ha
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_16 hret1_15 (fun a ha => False.elim ha)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
  all_goals try (apply hexit; exact ⟨rfl, hF1.1.base⟩)
  all_goals
    have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inl rfl)
    obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inr rfl))
    have hSl1 := slices_call hSl hret1_14 hB.1.1.2.1 fun a ha => False.elim ha
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have k1216 := rd (top + 18446744073709551216#64) (by omega) (by omega)
  · obtain ⟨cw, ca, c8⟩ := cur_tail (w := 8) hqw hqa hn (by decide)
    have hs16 : (16 * k) - 16 = 16 * (k - 1) := by rw [Nat.mul_sub_one]
    have hn8 : 8 * n - 8 = 8 * (n - 1) := by rw [Nat.mul_sub_one]
    have d24 : R .x24 + 18446744073709551608#64 = BitVec.ofNat 64 (8 * (n - 1)) := by
      rw [h24, show (18446744073709551608#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl,
        dec_w (by omega) c8 (by decide), hn8]
    have d27 : R .x27 + 18446744073709551600#64 = BitVec.ofNat 64 (16 * (k - 1)) := by
      rw [h27, show (18446744073709551600#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 16) from rfl,
        dec_w (by omega) h16k (by decide), hs16]
    have hn1 : 0 < n - 1 := Nat.pos_of_ne_zero fun h0 => hc (by rw [d24, h0])
    apply hlp
    exact ⟨rfl, h26.trans pR.symm, h22.trans lR.symm, hn1, d24, cw, ca, d27, by omega, slices_tail hSl1 hk,
      by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩
  · apply hpast
    exact ⟨rfl, by rw [k1184, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
