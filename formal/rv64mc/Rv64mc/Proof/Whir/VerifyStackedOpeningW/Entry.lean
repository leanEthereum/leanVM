/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.Entry

  `verify_stacked_opening` (66) with values from its entry to the copy loop's head (`entryF`), with at least one
  claim: `VerifyStackedOpeningB.total`'s run (the prologue, `alloc(16 n)` and `reserve(n)` with no abort), the
  frame from the entry, with no `out`, giving `Kp` at the loop's head; the path with no claim is refuted.

  ## Main results

  * `entryF`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Defs

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM base_of hdr_reads grow_stack slots)
open Rv64mc.Proof.Whir.VerifyStackedOpeningB (PreB svBudget rest66)
open Rv64mc.Proof.Whir.VerifyWhirB (AlW RsW)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

set_option rv_sym.heap true in
/-- **From the entry to the copy loop's head with values** (steps 0 to 46): `VerifyStackedOpeningB.total`'s run
    with at least one claim, the loop's head with nothing written since the entry but the stack and fresh blocks
    (`Kp.of_frameF`) and no value copied. -/
theorem entryF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH : Nat} (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need)
    (hnH : 128 + needH ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {cs : List (Model.StackWeightRust × E)}
    (hpre : HoldsT.pre env need (PreB env) ret top regs m) (hne : (regs .x15).toNat ≠ 0)
    (hloop : ∀ q R M, LInvF env ret top regs m cs q ((regs .x15).toNat - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, hP, h16⟩, hW⟩ := hpre
  have hsl : SliceN env (regs .x14) (regs .x15) 80 := hP.1.2.2.2.2.2.2.2.2.2.1
  have hfit := hP.2.2.2.1
  have hP' := PLift.up hP
  clear hP
  have hE : regs .x1 = ret ∧ regs .x2 = top := ⟨hra, hsp⟩
  rv_introT hE
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have hn : (regs .x15).toNat < 2 ^ 58 := by
    rcases hsl with h | ⟨h, -⟩
    · omega
    · have := h.lt; omega
  have hs4 : (regs .x15 <<< 4).toNat = 16 * (regs .x15).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  have hfL := PLift.up hfit
  clear hfit
  rv_symT hp stop [92, 118] with [hL, hlim, hs4] using [hal, hres, hhe]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
      Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    rv_closeT
  all_goals try (exfalso; first | exact hc hc_1 | exact hc_1 hc)
  all_goals have hf := hfL.down
  all_goals unfold Fits svBudget at hf
  all_goals have hpre := hP'.down
  all_goals have hO : OwnedT env m top (regs .x10) := hsp ▸ hpre.1.2.1
  all_goals try
    have h0 := congrArg BitVec.toNat hc
    have := hW.next_ge
    have := hret2_16
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0
    omega
  · -- no claims: refuted
    exact absurd hc fun h => hne (by rw [h]; rfl)
  · -- `alloc(16 n)`
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4]
    generalize rest66 regs = K at hf
    omega
  · -- `reserve(n)` on the block
    have h2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4] at h2
    simp only [Runtime.ReserveB.reserveBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      (hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2]
    simp only [BitVec.toNat_ofNat]
    generalize rest66 regs = K at hf
    omega
  -- a block from `alloc`: into the loop
  have hn0 : (regs .x15).toNat ≠ 0 := hne
  obtain ⟨hsw, hsa8⟩ : InWin env (regs .x14) (80 * (regs .x15).toNat) ∧ (regs .x14).toNat % 8 = 0 :=
    hsl.resolve_left hn0
  have hsw' := hsw.lt
  have hv := hret3_17 (by rw [(hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2]; simp)
  rw [(hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.1, (Runtime.SavedT.hdr_at _ _ m3).2.2.2.1,
    show (18446744073709551512#64 : Word) + 8#64 = 18446744073709551520#64 from rfl] at hv
  have hl := hret3_16
  rw [(hdr_reads _ _ _ _).2.2, (Runtime.SavedT.hdr_at _ _ m3).2.2.2.2,
    show (18446744073709551512#64 : Word) + 16#64 = 18446744073709551528#64 from rfl] at hl
  have hlay := env.layout
  have hsl0 := env.stackLimit.isLt
  have t1 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t2 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have t3 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn3 := hret3_14.1
  rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
    at hn3
  have hm2 := hret2_14.2.1
  have hb3 := hret3_26
  simp only [Runtime.ReserveB.reserveBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    (hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2] at hb3
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero] at hb3
  have h2 := hret2_19
  simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs4] at h2
  have hF : env.Frame top Tactic.F m m3 := by
    refine Multilinear.frame_call_own ?_ hret3_14 ?_ fun b hb => ?_
    · repeat (first | exact Tactic.frame_refl hnx | refine Tactic.frame_store ?_ ?_ ?_ |
        refine Tactic.frame_call ?_ hret2_14 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      all_goals (rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have h := grow_stack hlim ?_ hb
      · exact ⟨h.1, by omega⟩
      · rfl
  have hB : BaseM env ret top regs m m3 := base_of hF ?_ ?_ ?_ hpre.1.1 hO hnx (by omega)
  · refine hloop (r2 .x10) _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv.2, ?_, rfl, rfl, rfl, by omega, ?_, ?_,
        ?_, hB, hret2_16, by omega, hret2_17⟩, ?_⟩, Kp.of_frameF hF (by omega),
        fun j _ hj => absurd hj (by omega)⟩
    · show m3.getMem (top + 18446744073709551528#64) + regs .x15 = regs .x15
      rw [hl, BitVec.zero_add]
    · show (m3.getMem (top + 18446744073709551528#64) <<< 4 + m3.getMem (top + 18446744073709551520#64) +
        8#64).toNat = _
      rw [hl, hv.2, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, toNat_add_ofNat (by omega)]
      omega
    · show (regs .x14 + 72#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (m3.getMem (top + 18446744073709551528#64) <<< 4 + m3.getMem (top + 18446744073709551520#64) +
        8#64 + regs .x15 <<< 4).toNat = _
      rw [hl, hv.2, show (0#64 : Word) <<< 4 = 0#64 from rfl, BitVec.zero_add, BitVec.toNat_add,
        toNat_add_ofNat (by omega), hs4, Nat.mod_eq_of_lt (by omega)]
      omega
    · generalize rest66 regs = K at hf ⊢
      omega
  all_goals try rv_closeT
  · have hS2 : Runtime.SavedT.Saved top
        [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
          18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
          18446744073709551544#64, 18446744073709551536#64]
        [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24] m2 :=
      Runtime.SavedT.Saved.keep (by omega : 80 ≤ top.toNat)
      (fun a h1 h2 => keep2_1 a (Tactic.le_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))) slots
      (by simp only [Runtime.SavedT.Saved]
          simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true])
    refine Runtime.SavedT.Saved.keep (by omega : 80 ≤ top.toNat) (fun a h1 h2 => (keep3_1 a ?_ ?_).trans ?_)
      slots hS2
    · exact Tactic.le_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · intro hg; have := grow_stack hlim rfl hg; omega
    · have e : ∀ c : Word, c.toNat ≥ 2 ^ 64 - 104 → c.toNat < 2 ^ 64 - 80 → a ≠ top + c :=
        fun c hc1 hc2 he => by rw [he, BitVec.toNat_add] at h1; omega
      rw [MachineState.getMem_setMem_ne (e _ (by decide) (by decide)),
        MachineState.getMem_setMem_ne (e _ (by decide) (by decide)),
        MachineState.getMem_setMem_ne (e _ (by decide) (by decide))]

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
