/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidF

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a6: after `grind_check(17)` (template steps 310 to
  324, program counters 620 to 650): its `Err` to the exit, the ood point's capacity spilled at `sp + 0x38`, the
  level's bound check (a panic past the queries' count), the level's query count loaded from the static queries
  table, `sample_queries` into the slot `sp + 0x1e8`, to `N6`.

  ## Main definitions

  * `N6`

  ## Main results

  * `sq_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidE
import Rv64mc.Proof.Whir.SampleQueriesT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **After `sample_queries`** (step 325): `PC`, the transcript `x18`, `RdW`, `NM`, `HS`, `OP`, the slot `sp + 0x1e8`
    a vector of words (the queries) unless `Err`. -/
def N6 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ R .x18 = regs .x10 ∧ RdW top lv X ∧ NM env ret top regs m lv X ∧ HS env top X ∧ OP env top X ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env X (top + 18446744073709551400#64) 8)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The queries sampled** (steps 310 to 324): `grind_check`'s `Err` to the exit, the spill, the bound check, the
    count, `sample_queries`. -/
theorem sq_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needP : Nat} (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hsq : SampleQueriesT.specT env p L.sampleQueries.idx needS)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N6 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N5 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 620, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hOP⟩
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
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS hOP))))))
  clear hN hRd h26 h22 h27 hS hOP
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4
  rv_symT hp stop [1250, 650] with [hL, hlim] using [hsq, hpb]
  all_goals rw [hw8] at *
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  all_goals
    obtain ⟨-, hlv, hqc, -, -, -, -, ⟨qs, -, hql, hd⟩, -⟩ := hN.lv.w
    have hlt : lv < (qs.map (BitVec.ofNat 64)).length := by
      rw [List.length_map]; rw [← hqc, hql] at hlv; simp only [BitVec.toNat_ofNat] at hlv; omega
    have hq := hW.data_ok _ (hd lv hlt)
  · rw [hRd.1]; exact hq.1
  · rw [hRd.1]; exact hq.2
  · have e1 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 648 ∨ top.toNat ≤ x.toNat →
        (M.setMem (top + 18446744073709550968#64) (R Reg.x20)).getMem x = M.getMem x :=
      fun x hx => by rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e1 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e1 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e1 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  obtain ⟨n1, r1, x1⟩ := nm_st (c := 18446744073709550968#64) (v := R Reg.x20) hN hRd hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  have hT2 : TranscriptAtT env m2 (regs .x10) :=
    ⟨⟨hret2_16, hret2_17, hret2_18, hret2_19⟩, hret2_20, hret2_21, hret2_22, hret2_23, hret2_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call n1 r1 hO0 hlim htr hrt hret2_14 hret2_31 hret2_15 (fun a ha => by
    simp only [Spec.Whir.Transcript.TOut, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      InRange, Layouts.ResultVecU64.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret2_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep2_1 hT2 hret2_29
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64) →
      m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [FH _ (by decide) (by decide), getMem_setMem_off (by decide)]
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hRd1, hN1, ?_, ?_, fun h => (hret2_30 h).1⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))]
    refine ownSlice_mono hOP ?_
    have := hret2_14.1
    rw [x1] at this
    exact this

end Rv64mc.Proof.Whir.VerifyWhirT
