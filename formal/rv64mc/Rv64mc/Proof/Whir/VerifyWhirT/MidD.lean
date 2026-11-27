/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidD

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a4: after `next_scalars(fold_count)` (template steps
  285 to 295, program counters 570 to 592): its pointer and length spilled at `sp + 0xa0`, `sp + 0x98`, its `Err`
  to the exit, `read_ood(mu)` into the slot `sp + 0x1e8`, to `N4`.

  ## Main definitions

  * `HS`: the spilled coefficients a slice; `N4`

  ## Main results

  * `ro_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidC
import Rv64mc.Proof.Whir.ReadOodT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- The coefficients `next_scalars(fold_count)` returned, spilled at `sp + 0xa0` (pointer) and `sp + 0x98` (length),
    as `novel_eval` asks them: empty, or `16 len` bytes in a window, aligned. -/
def HS (env : Env) (top : Word) (X : MachineState) : Prop :=
  (X.getMem (top + 18446744073709551064#64)).toNat = 0 ∨
    InWin env (X.getMem (top + 18446744073709551072#64)) (16 * (X.getMem (top + 18446744073709551064#64)).toNat) ∧
      (X.getMem (top + 18446744073709551072#64)).toNat % 8 = 0

/-- **After `read_ood`** (step 296): `PC`, the transcript `x18`, `RdW`, `NM`, `HS`, the slot `sp + 0x1e8` holding the
    ood point (a vector of `E`s) unless `Err`. -/
def N4 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ R .x18 = regs .x10 ∧ RdW top lv X ∧ NM env ret top regs m lv X ∧ HS env top X ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env X (top + 18446744073709551400#64) 16)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The ood point** (steps 285 to 295): the coefficients spilled, `next_scalars`' `Err` to the exit, `read_ood`. -/
theorem ro_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 704 + needR ≤ need)
    (hro : ReadOodT.specT env p L.readOod.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N4 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 592, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N3 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 570, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hV⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27 hV)))))
  clear hN hRd h26 h22 h27 hV
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 592] with [hL, hlim] using [hro]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709551072#64) (v := M.getMem (top + 18446744073709551408#64)) hN
      hRd hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
    obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551064#64) (v := M.getMem (top + 18446744073709551416#64)) n1
      r1 hO0 hlim (by decide) (by decide) (.inr (.inl (by decide))) (by decide) (by decide)
  · exact hexit _ _ ⟨rfl, n2.lv.base⟩
  · have e3 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 552 ∨ top.toNat ≤ x.toNat →
        ((M.setMem (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (top + 18446744073709551064#64) (M.getMem (top + 18446744073709551416#64))).getMem x = M.getMem x :=
      fun x hx => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e3 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e3 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call n2 r2 hO0 hlim htr hrt hret1_14 hret1_31 hret1_15 (fun a ha => by
    simp only [Spec.Whir.Transcript.TOut, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      InRange, Layouts.ResultVecEE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep1_1 hT1 hret1_29
  have hv := hV hc
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hsl := sl_of_vecT (by omega) hv hnM
  rw [pe, le] at hsl
  have k98 : m1.getMem (top + 18446744073709551064#64) = M.getMem (top + 18446744073709551416#64) := by
    rw [FH _ (by decide) (by decide), MachineState.getMem_setMem_eq]
  have ka0 : m1.getMem (top + 18446744073709551072#64) = M.getMem (top + 18446744073709551408#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have kpc : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64) → m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kpc _ (.inl rfl)) (kpc _ (.inr (.inl rfl)))
    (kpc _ (.inr (.inr rfl))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, hret1_30⟩
  unfold HS
  rw [k98, ka0]
  exact hsl

end Rv64mc.Proof.Whir.VerifyWhirT
