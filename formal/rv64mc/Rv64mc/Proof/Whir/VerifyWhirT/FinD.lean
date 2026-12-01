/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinD

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7a4, the final level after its `sample_queries`
  (template steps 694 to 710, program counters 1388 to 1420): the `Err` branch to the exit, the claim and `alphas`'
  length spilled at `sp + 0x128` and `sp + 0x130`, `Transcript::merkle` into the slot `sp + 0x1e8` over the sampled
  queries.

  ## Main definitions

  * `F4Inv`

  ## Main results

  * `merkle_out`, `sliceU_of_vecT`, `f4_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinC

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

/-- **What `merkle` into the slot `sp + 0x1e8` writes** (`Merkle.Out`): frame words of `[top - 248, top - 104)` or
    the transcript. -/
theorem merkle_out {top tr a : Word} {r : Reg → Word} {M : MachineState}
    (hlim : 704 ≤ top.toNat) (h10 : r .x10 = top + 18446744073709551400#64) (h11 : r .x11 = tr)
    (htr : tr.toNat + Layouts.Transcript.byteSize < 2 ^ 64) (ha : Merkle.Out r M a) :
    (top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨ InRange tr Layouts.Transcript.byteSize a := by
  unfold Merkle.Out at ha
  rw [h10, h11] at ha
  have e : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  simp only [InRange, Layouts.ResultVecE.byteSize, Layouts.Transcript.byteSize,
    Layouts.Transcript.opening_offset] at ha htr ⊢
  rcases ha with h | h
  · exact .inl (slot_in e h.1 (by omega))
  · subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩

/-- A vector of words gives its elements in a window and 8-byte aligned, unless none. -/
theorem sliceU_of_vecT {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 8)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    (vecLen M a).toNat = 0 ∨ (InWin env (vecPtr M a) (8 * (vecLen M a).toNat) ∧ (vecPtr M a).toNat % 8 = 0) := by
  by_cases h0 : (vecLen M a).toNat = 0
  · exact .inl h0
  · exact .inr (buf_of_vecT h hnx h0)

/-- A word outside `[t - 408, t - 384)` is not a spill `s` of it. -/
theorem spill_ne {t a s c : Nat} (e : s + c = t) (hc1 : 384 < c) (hc2 : c ≤ 408)
    (h : ¬ (t - 408 ≤ a ∧ a < t - 384)) : a ≠ s := by
  omega

/-- **After the final level's `merkle`** (step 711): the stack pointer, the niche `x19`, the transcript `x20`, the
    rounds' pointer `x26` and length `x22`, the folded scalars `SliceE`; the queries `(x8, x24)` in a window and
    aligned unless none; `alphas`' length at `sp + 0x130`; `FinM`; the slot `sp + 0x1e8` a vector of slices, each a
    `SliceKT`, unless `Err`. -/
def F4Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧ R .x20 = regs .x10 ∧
    R .x26 = vecPtr M (top + 18446744073709551344#64) ∧ R .x22 = vecLen M (top + 18446744073709551344#64) ∧
    SliceE env (R .x23) (M.getMem (top + 18446744073709551192#64)) ∧
    ((R .x24).toNat = 0 ∨ (InWin env (R .x8) (8 * (R .x24).toNat) ∧ (R .x8).toNat % 8 = 0)) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧
    FinM env ret top regs m lv M ∧
    (M.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551400#64) 16 ∧
        ∀ k < (M.getMem (top + 18446744073709551400#64 + 16#64)).toNat,
          SliceKT env M (M.getMem (top + 18446744073709551400#64 + 8#64) + BitVec.ofNat 64 (16 * k)))

set_option rv_sym.heap true in
/-- **The final level's openings** (steps 694 to 710): `sample_queries`' `Err` to the exit, the spills, `merkle`
    over the queries into `sp + 0x1e8`, to `F4Inv`. -/
theorem f4_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 704 + needM ≤ need)
    (hmk : Transcript.MerkleT.specT env p L.merkle.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, F4Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1422, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F3Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1388, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h20, h27, h26, h22, hS, hF, hV⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hrw : InWin env (regs .x15) 32 := hpre.2.2.2.2.1
  have hx15 := hF.1.w.2.2.2.2.2.2.2.2.2.1
  have hOp := base_openings hB hpre hre (le_trans hn0 hnM) (by omega)
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h20
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h27 (And.intro h26 (And.intro h22 hV)))))
  clear hF hS h27 h26 h22 hV
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hx15] at hrw
  rv_symT hp stop [1250, 1422] with [hL, hlim] using [hmk]
  all_goals
    obtain ⟨hF, hS, h27, h26, h22, hV⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals
    have hs1 := fin_slot (a := top + 18446744073709551208#64) (v := R Reg.x21) hF hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inl ⟨by tn, by tn⟩)))
    have hs2 := fin_slot (a := top + 18446744073709551216#64) (v := R Reg.x27) hs1.1 hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inl ⟨by tn, by tn⟩)))
    have hq : (M.getMem (top + 18446744073709551416#64)).toNat = 0 ∨
        (InWin env (M.getMem (top + 18446744073709551408#64)) (8 * (M.getMem (top + 18446744073709551416#64)).toNat) ∧
          (M.getMem (top + 18446744073709551408#64)).toNat % 8 = 0) := by
      obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
      have := sliceU_of_vecT (hV hc) hnM
      rwa [pS, lS, show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide,
        show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at this
  · exact hs2.1.1.base.2.1.2.2.2.2.2
  · exact base_openings hs2.1.1.base hP.down hre hnx (by omega)
  · exact hq
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hF1, -, rd⟩ := fin_call hs2.1 hO0 hlim htr hro hret1_14 hret1_31 hret1_15
    (fun a ha => merkle_out (top := top) (by omega) rfl rfl hret1_26 ha) keep1_1 hT1 hret1_29
  have e1208 : (top + 18446744073709551208#64).toNat + 408 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 _ h4 => by
    rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (spill_ne e1216 (by decide) (by decide) h4)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (spill_ne e1208 (by decide) (by decide) h4))]
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inr (.inr rfl))
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1192 : m1.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551192#64) := by
    rw [rd _ (by omega) (by omega)]
    simp (disch := decide) only [getMem_setMem_off]
  have k1216 : m1.getMem (top + 18446744073709551216#64) = R .x27 := by
    rw [rd _ (by omega) (by omega)]
    simp (disch := decide) only [MachineState.getMem_setMem_eq]
  apply hok
  exact ⟨rfl, rfl, rfl, h26.trans pR.symm, h22.trans lR.symm, by rw [k1192]; exact hS, hq,
    by rw [k1216, h27, lA], hF1, hret1_30⟩

end Rv64mc.Proof.Whir.VerifyWhirT
