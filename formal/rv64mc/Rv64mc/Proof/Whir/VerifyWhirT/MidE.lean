/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidE

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a5: after `read_ood` (template steps 296 to 309,
  program counters 592 to 620): its `Err` to the exit, the ood point's pointer and length spilled at `sp + 0x50`,
  `sp + 0x58` and its answer at `sp + 0x48`, `sp + 0x40`, `grind_check(17)`, to `N5`.

  ## Main definitions

  * `OP`: the spilled ood point `OwnSlice`; `N5`

  ## Main results

  * `own_of_vecT`, `gc1_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidD
import Rv64mc.Proof.Transcript.GrindCheckT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- A vector of `E`s' elements `OwnSlice`. -/
theorem own_of_vecT {env : Env} {M : MachineState} {top a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : OwnSlice env M top (vecPtr M a) (vecLen M a).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  exact Multilinear.OwnSliceT.OwnSlice.of_bufT hb hl hnx

/-- The ood point, spilled at `sp + 0x50` (pointer) and `sp + 0x58` (length), `OwnSlice` (what the `Ood` glued
    claim's `GElemT` asks). -/
def OP (env : Env) (top : Word) (X : MachineState) : Prop :=
  OwnSlice env X top (X.getMem (top + 18446744073709550992#64)) (X.getMem (top + 18446744073709551000#64)).toNat

/-- **After `grind_check(17)`** (step 310): `PC`, the transcript `x18`, the ood point's capacity `x20`, `RdW`, `NM`,
    `HS`, `OP`. -/
def N5 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ R .x18 = regs .x10 ∧ RdW top lv X ∧ NM env ret top regs m lv X ∧ HS env top X ∧ OP env top X

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The ood answer spilled** (steps 296 to 309): `read_ood`'s `Err` to the exit, the four spills,
    `grind_check(17)`, its `Err` to the exit. -/
theorem gc1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N5 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N4 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 592, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hV⟩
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
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hV hS))))))
  clear hN hRd h26 h22 h27 hV hS
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 620] with [hL, hlim] using [hgc]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hV, hS⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  · have e4 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 640 ∨ top.toNat ≤ x.toNat →
        ((((M.setMem (top + 18446744073709550992#64) (M.getMem (top + 18446744073709551408#64))).setMem
          (top + 18446744073709551000#64) (M.getMem (top + 18446744073709551416#64))).setMem
          (top + 18446744073709550984#64) (M.getMem (top + 18446744073709551424#64))).setMem
          (top + 18446744073709550976#64) (M.getMem (top + 18446744073709551432#64))).getMem x = M.getMem x :=
      fun x hx => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e4 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e4 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e4 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709550992#64) (v := M.getMem (top + 18446744073709551408#64)) hN
    hRd hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  obtain ⟨n2, r2, x2⟩ := nm_st (c := 18446744073709551000#64) (v := M.getMem (top + 18446744073709551416#64)) n1
    r1 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  obtain ⟨n3, r3, x3⟩ := nm_st (c := 18446744073709550984#64) (v := M.getMem (top + 18446744073709551424#64)) n2
    r2 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  obtain ⟨n4, r4, x4⟩ := nm_st (c := 18446744073709550976#64) (v := M.getMem (top + 18446744073709551432#64)) n3
    r3 hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call n4 r4 hO0 hlim htr hrt hret1_14 hret1_30 hret1_15 (fun a ha => by
    have o2' := o2
    simp only [Layouts.Transcript.byteSize] at o2'
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h
    · exact .inr ⟨by omega, by omega⟩
    · subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep1_1 hT1 hret1_29
  have hv := hV hc
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hos := own_of_vecT (top := top) hv hnM
  rw [pe, le] at hos
  have k50 : m1.getMem (top + 18446744073709550992#64) = M.getMem (top + 18446744073709551408#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
  have k58 : m1.getMem (top + 18446744073709551000#64) = M.getMem (top + 18446744073709551416#64) := by
    rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      MachineState.getMem_setMem_eq]
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        getMem_setMem_off (by decide), getMem_setMem_off (by decide)]
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, ?_⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr rfl))))]
    exact hS
  · unfold OP
    rw [k50, k58]
    refine ownSlice_mono hos ?_
    have := hret1_14.1
    rw [x4, x3, x2, x1] at this
    exact this

end Rv64mc.Proof.Whir.VerifyWhirT
