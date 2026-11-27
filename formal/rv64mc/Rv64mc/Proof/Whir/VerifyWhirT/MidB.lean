/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidB

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a2: after `next_scalars(2)` (template steps 265 to
  278, program counters 530 to 558): its `Err` to the exit, the length checks (a panic below two), the two scalars
  loaded, `Digest::from_halves` into `sp + 0x1c8` (the next root), to `N2`.

  ## Main definitions

  * `N2`

  ## Main results

  * `ld4_m`, `fh_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidA
import Rv64mc.Proof.Hash.DigestFromHalvesT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- The first two elements of a vector of `E`s with at least two: each word of the first `32` bytes in a window
    and aligned. -/
theorem ld4_m {env : Env} {M m : MachineState} {a top : Word} (hv : VecT env M a 16)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (h2 : 2 ≤ (vecLen M a).toNat) (hW : Windows env top m) (k : Nat)
    (hk : k < 4) : inWindow (vecPtr M a + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (vecPtr M a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
  obtain ⟨hb, hl, -⟩ := Layout.FormReprT.vecT_buf hv
  have hw := hb.inWin hn
  rcases hb with hb | ⟨-, -, ha⟩
  · omega
  rcases hw with hw | hw
  · omega
  have hlt := hw
  unfold InWin at hlt
  have e : (vecPtr M a + BitVec.ofNat 64 (8 * k)).toNat = (vecPtr M a).toNat + 8 * k :=
    toNat_add_ofNat (by have := env.layout; omega)
  exact ⟨(hw.sub (x := vecPtr M a + BitVec.ofNat 64 (8 * k)) (w := 8) (by rw [e]; omega)
    (by rw [e]; omega)).inWindow hW, by rw [e]; omega⟩

/-- The four words step 272 to 275 load from the vector `next_scalars(2)` returned, once the length checks have
    passed. -/
theorem ld_goals_m {env : Env} {M m : MachineState} {top : Word}
    (hV : M.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551400#64) 16)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m)
    (c1 : ¬ M.getMem (top + 18446744073709551400#64) = 18446744073709551615#64)
    (c2 : ¬ M.getMem (top + 18446744073709551416#64) = 1#64)
    (c3 : ¬ M.getMem (top + 18446744073709551416#64) = 0#64) :
    inWindow (M.getMem (top + 18446744073709551408#64)) 8 = true ∧
    (M.getMem (top + 18446744073709551408#64)).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551408#64) + 8#64) 8 = true ∧
    (M.getMem (top + 18446744073709551408#64) + 8#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551408#64) + 16#64) 8 = true ∧
    (M.getMem (top + 18446744073709551408#64) + 16#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551408#64) + 24#64) 8 = true ∧
    (M.getMem (top + 18446744073709551408#64) + 24#64).toNat % 8 = 0 := by
  have hv := hV c1
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have h2 : 2 ≤ (vecLen M (top + 18446744073709551400#64)).toNat := by
    rw [le]
    have e1 : (M.getMem (top + 18446744073709551416#64)).toNat ≠ 1 := fun h =>
      c2 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have e0 : (M.getMem (top + 18446744073709551416#64)).toNat ≠ 0 := fun h =>
      c3 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    omega
  have L := fun k hk => ld4_m hv hn h2 hW k hk
  rw [pe] at L
  have L0 := L 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at L0
  exact ⟨L0.1, L0.2, (L 1 (by omega)).1, (L 1 (by omega)).2, (L 2 (by omega)).1, (L 2 (by omega)).2,
    (L 3 (by omega)).1, (L 3 (by omega)).2⟩

/-- **After `Digest::from_halves`** (step 279): `PC`, `RdW`, `NM`. -/
def N2 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ RdW top lv X ∧ NM env ret top regs m lv X

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The next root** (steps 265 to 278): `next_scalars`' `Err` to the exit, the length checks (a panic below two),
    the two scalars loaded, `Digest::from_halves` into `sp + 0x1c8`. -/
theorem fh_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF needP : Nat} (hnF : 704 + needF ≤ need) (hnP : 704 + needP ≤ need)
    (hfh : Hash.DigestFromHalvesT.specT env p L.fromHalves.idx needF)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N2 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N1 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN, hV⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h19
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 hV)))))
  clear hN hRd h26 h22 h27 hV hB
  rv_symT hp stop [1250, 558] with [hL, hlim] using [hfh, hpb]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV⟩ := hX.down
    have hB := hN.lv.base
    have hlay := env.layout
  · exact hexit _ _ ⟨rfl, hB⟩
  all_goals have H := ld_goals_m hV hnM hW hc_1 hc_2 hc
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2
  have e368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hT := tr_frame hB hO0 (by tn) (by omega) hret3_14 fun a ha => by
    simp only [Spec.Hash.DigestFromHalves.Out, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte, toNat_alignToDword, e368, Layouts.Digest.byteSize] at ha
    omega
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call hN hRd hO0 hlim htr hro hret3_14 hret3_18 hret3_15
    (fun a ha => .inl (by
      simp only [Spec.Hash.DigestFromHalves.Out, DwordsOf, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte, toNat_alignToDword, e368, Layouts.Digest.byteSize] at ha
      omega)) keep3_1 hT.1 hT.2
  exact hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, hRd1, hN1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
