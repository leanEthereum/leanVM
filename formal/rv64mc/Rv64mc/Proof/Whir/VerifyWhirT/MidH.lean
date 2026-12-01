/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidH

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a8: `Transcript::merkle` (template steps 343 to 351,
  program counters 686 to 704) against the current root into the slot `sp + 0x1e8`, to `N8`.

  ## Main definitions

  * `N8`

  ## Main results

  * `mk_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidG

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT SliceKT)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After `merkle`** (step 352): `PC`, the queries' slice `(x20, x23)`, `RdW`, `NM`, `HS`, `OP`, `WS`, the queries'
    capacity at `sp + 0x30` not the niche, the slot
    `sp + 0x1e8` (the opened rows) unless `Err` a vector of 16-byte `(ptr, len)` slices, each a `SliceKT`. -/
def N8 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ InducedWeightT.SliceN env (R .x20) (R .x23) 8 ∧ RdW top lv X ∧ NM env ret top regs m lv X ∧
    HS env top X ∧ OP env top X ∧ WS env top X ∧ X.getMem (top + 18446744073709550960#64) ≠ 18446744073709551615#64 ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env X (top + 18446744073709551400#64) 16 ∧
        ∀ k < (X.getMem (top + 18446744073709551400#64 + 16#64)).toNat,
          SliceKT env X (X.getMem (top + 18446744073709551400#64 + 8#64) + BitVec.ofNat 64 (16 * k)))

set_option rv_sym.heap true in
/-- **The opening** (steps 343 to 351): `Transcript::merkle` of the level's queries against the root. -/
theorem mk_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hnK : 704 + needK ≤ need)
    (hmk : Transcript.MerkleT.specT env p L.merkle.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, N8 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 704, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N7 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 686, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, h18, hq, hRd, hN, hS, hOP, hWS, hT30⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hOp := base_openings hB hpre hre hnx (by omega)
  have hb8 : M.getMem (top + 18446744073709551096#64) = regs .x15 := hN.lv.w.2.2.2.2.2.2.2.2.2.1
  have hrw : InWin env (M.getMem (top + 18446744073709551096#64)) 32 := hb8 ▸ hpre.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  unfold InducedWeightT.SliceN at hq
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP (And.intro hWS hT30))))))))
  clear hN hRd h26 h22 h27 hS hOP hWS hT30
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [704] with [hL, hlim] using [hmk]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hWS, hT30⟩ := hX.down
    have hlay := env.layout
  · unfold OpeningsT at hOp; exact hOp
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call hN hRd hO0 hlim htr hrt hret1_14 hret1_31 hret1_15 (fun a ha => by
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.opening_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep1_1 hT1 hret1_29
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact FH _ (by decide) (by decide)
  have kx : ∀ c : Word, (c = 18446744073709551496#64 ∨ c = 18446744073709551504#64) →
      m1.getMem (top + c) = M.getMem (top + c) := by
    have hlay := env.layout
    have h26 := hret1_26
    simp only [Layouts.Transcript.byteSize] at h26
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
    intro c hc
    have ec : (top + c).toNat + 104 ≤ top.toNat ∧ top.toNat ≤ (top + c).toNat + 120 := by
      rcases hc with rfl | rfl <;> exact ⟨by tn, by tn⟩
    refine keep1_1 _ (Tactic.le_of_toNat (by rw [e912]; omega)) fun h => ?_
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.opening_offset, e400] at h
    rcases h with h | h
    · omega
    · have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega)] at this
      omega
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, hq, hRd1, hN1, ?_, ?_, ?_, ?_, hret1_30⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))]
    exact ownSlice_mono hOP hret1_14.1
  · unfold WS at hWS ⊢
    rw [kx _ (.inl rfl), kx _ (.inr rfl)]
    exact hWS
  · rw [FH _ (by decide) (by decide)]; exact hT30

end Rv64mc.Proof.Whir.VerifyWhirT
