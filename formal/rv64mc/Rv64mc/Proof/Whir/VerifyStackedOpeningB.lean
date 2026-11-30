/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningB

  `verify_stacked_opening` (`lib.rs`, function 66) never aborts (`specB`, `VerifyStackedOpeningB.Defs`) from `PreB`:
  `VerifyStackedOpeningT.PreT`, the stream `Placed`, with at most `512` claims their weights fitting a point of
  `log_n`, the heap holding `svBudget`. `total` steps the prologue, the values' block (`alloc(16 n)` with no abort,
  or the dangling `8` for no claims), its header and `reserve(n)` with no abort (no growth: capacity `n`, length
  `0`), then the copy loop (`Loop.loopB`) or, with no claims, `sample` (`Mid.midAB`), the rest `Mid.midBB`.

  ## Main results

  * `total`, `svBudget_lt`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningB.Loop
import Rv64mc.Proof.Whir.VerifyStackedOpeningB.Mid
import Rv64mc.Proof.Whir.VerifyWhirB.MidO

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM base_of hdr_reads grow_stack slots)
open Rv64mc.Proof.Whir.VerifyWhirB (AlW RsW SaW PwW)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

-- Raised: one executor run through `alloc`, `reserve` and `handle_error` on both of the block's paths, the budget
-- goals and both continuations in one declaration (`#count_heartbeats` measured, set at about 1.5x).
set_option maxHeartbeats 620000 in
set_option rv_sym.heap true in
/-- **`verify_stacked_opening` never aborts**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH nS nW nD nV : Nat} (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need)
    (hnH : 128 + needH ≤ need) (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need) (hnD : 128 + nD ≤ need)
    (hnV : 128 + nV ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH)
    (hsa : SaW env p L.sample.idx nS) (hpw : PwW env p L.powers.idx nW)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hvw : VerifyWhirB.specB env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV) :
    specB env p i need := by
  intro Q ret top rest regs m hpre hstop hk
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
  · -- `reserve(0)` on the dangling block
    simp only [Runtime.ReserveB.reserveBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      (hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2]
    rw [hc]
    simp only [BitVec.toNat_ofNat]
    generalize rest66 regs = K at hf
    omega
  · -- no claims: straight to `sample`
    have hB : BaseM env ret top regs m m1 := base_of ?_ ?_ ?_ ?_ hpre.1.1 hO hnx (by omega)
    · refine midAB env p i L hp hL hnS hnW hsa hpw hstk h16 hW hsp hpre.1
        (midBB env p i L hp hL hnD hnV hdot hvw hk hstk h16 hW hnx hsp hpre) _ _
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, by rw [hc]; decide, hB,
          .inl (by rw [hc]; rfl)⟩, ?_⟩
      · show m1.getMem (top + 18446744073709551528#64) = regs .x15
        have h := hret1_16
        rw [(hdr_reads _ _ _ _).2.2, (Runtime.SavedT.hdr_at _ _ m1).2.2.2.2] at h
        rw [hc]; exact h
      · show (0#64 : Word) = regs .x15
        rw [hc]
      · have hb := hret1_26
        simp only [Runtime.ReserveB.reserveBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
          (hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2] at hb
        rw [hc] at hb hf
        simp only [BitVec.toNat_ofNat] at hb hf
        generalize rest66 regs = K at hf ⊢
        omega
    all_goals try rv_closeT
    · refine Multilinear.frame_call_own ?_ hret1_14 ?_ fun b hb => ?_
      · repeat (first | exact Tactic.frame_refl hnx | refine Tactic.frame_store ?_ ?_ ?_)
        all_goals (rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · have h := grow_stack hlim ?_ hb
        · exact ⟨h.1, by omega⟩
        · rfl
    · refine Runtime.SavedT.Saved.keep (by omega : 80 ≤ top.toNat) (fun a h1 h2 => keep1_1 a ?_ ?_) slots ?_
      · exact Tactic.le_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      · intro hg; have := grow_stack hlim rfl hg; omega
      · simp only [Runtime.SavedT.Saved]
        simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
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
  have hn0 : (regs .x15).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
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
  have hB : BaseM env ret top regs m m3 := base_of ?_ ?_ ?_ ?_ hpre.1.1 hO hnx (by omega)
  · refine loopB env p i L hp hk hstk (by omega) h16 hW hsp hpre.1 hsw hsa8 (q := r2 .x10)
      (midAB env p i L hp hL hnS hnW hsa hpw hstk h16 hW hsp hpre.1
        (midBB env p i L hp hL hnD hnV hdot hvw hk hstk h16 hW hnx hsp hpre))
      ((regs .x15).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv.2, ?_, rfl, rfl, rfl, by omega, ?_, ?_, ?_,
        hB, hret2_16, by omega, hret2_17⟩, ?_⟩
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
  · refine Multilinear.frame_call_own ?_ hret3_14 ?_ fun b hb => ?_
    · repeat (first | exact Tactic.frame_refl hnx | refine Tactic.frame_store ?_ ?_ ?_ |
        refine Tactic.frame_call ?_ hret2_14 (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
      all_goals (rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have h := grow_stack hlim ?_ hb
      · exact ⟨h.1, by omega⟩
      · rfl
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
    · have e : ∀ c : Word, c.toNat ≥ 2 ^ 64 - 104 → c.toNat < 2 ^ 64 - 80 → a ≠ top + c := fun c hc1 hc2 he => by
        rw [he, BitVec.toNat_add] at h1; omega
      rw [MachineState.getMem_setMem_ne (e _ (by decide) (by decide)),
        MachineState.getMem_setMem_ne (e _ (by decide) (by decide)),
        MachineState.getMem_setMem_ne (e _ (by decide) (by decide))]

/-- **The budget is below `2^24`** with at most `512` claims (`vwN_lt` where `whir_queries` answers). -/
theorem svBudget_lt {regs : Reg → Word} {m : MachineState} (hn : (regs .x15).toNat ≤ 512) :
    svBudget regs m < 2 ^ 24 := by
  have hv : VerifyWhirB.vwN (regs .x12).toNat (regs .x15).toNat
      (VerifyWhirB.qsOf (regs .x12).toNat (regs .x13).toNat) < 2 ^ 23 := by
    cases hq : Model.whirQueriesRust (regs .x12).toNat (regs .x13).toNat with
    | none =>
      have e : VerifyWhirB.qsOf (regs .x12).toNat (regs .x13).toNat = [] := by simp [VerifyWhirB.qsOf, hq]
      rw [e]
      unfold VerifyWhirB.vwN
      have e2 : ∀ fs : List Nat, VerifyWhirB.levelsN (regs .x12).toNat (regs .x15).toNat 0 0 fs [] = 0 :=
        fun fs => by rcases fs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [VerifyWhirB.levelsN]
      rw [e2]
      simp [DeriveConfigB.dcBudget]
    | some qs =>
      obtain ⟨-, -, h1, h2, h3, h4⟩ := DeriveConfigW.of_queries hq
      exact VerifyWhirB.vwN_lt ⟨h1, h2⟩ ⟨h3, h4⟩ hn
  unfold svBudget rest66
  simp only [hn, ↓reduceIte, VerifyWhirB.pwN]
  generalize VerifyWhirB.vwN (regs .x12).toNat (regs .x15).toNat
    (VerifyWhirB.qsOf (regs .x12).toNat (regs .x13).toNat) = V at hv ⊢
  omega

variable {env : Env}

/-- **`PreB` at the heap end `hE = NEXT + svBudget`**: the transcript, its openings, the root (in a caller's frame),
    the claims (`Placed`) and their weights (owned). -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + svBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, htr, hOp, hrw, hra, hro, hA1, hA2, hsl, hcl⟩, hsp, hsc, hf, hpl⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO, htr,
    Transcript.MerkleB.OpeningsT.lower hOp hn hge, Runtime.WinB.InWin.lower hrw (.inr (by omega)) hn hge, hra, hro,
    hA1, hA2, ?_, fun j hj => ⟨EvaluateBasisB.weightT_lower (hcl j hj).1 hlim hn hge, (hcl j hj).2⟩⟩, hsp, hsc,
    ?_, hpl⟩
  · rcases hsl with h0 | ⟨hw, ha⟩
    · exact .inl h0
    · rcases hpl with h0 | hp
      · exact .inl h0
      · exact .inr ⟨Runtime.WinB.InWin.lower hw hp hn hge, ha⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`verify_stacked_opening`'s heap use**: `NEXT` at most `svBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => VerifyStackedOpeningT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + svBudget regs m) VerifyStackedOpeningT.Out :=
  HoldsT.within (Pre := PreB) (B := svBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.VerifyStackedOpeningB

/-- info: 'Rv64mc.Proof.Whir.VerifyStackedOpeningB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyStackedOpeningB.total
