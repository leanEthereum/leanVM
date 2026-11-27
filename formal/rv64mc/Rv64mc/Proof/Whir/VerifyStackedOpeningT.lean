/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningT

  `verify_stacked_opening` (`lib.rs`, function 66) is total (`specT`, `Defs.lean`): from `PreT` (the transcript, its
  proof's openings, the root and the claims as `verify_whir` (74) asks them, from its one caller `walk` (42)) it
  returns with the transcript `TranscriptAtT` and owned again and its proof's address kept, writing at most the
  transcript and the root besides its stack and what it allocates, or ends the run with `a0 = 2` where `alloc`
  (through `handle_error`), `sample`, `powers`, `dot` or `verify_whir` does. Safety only (class C).

  `total` steps the prologue, the values' block (`alloc`, or the dangling `8` for no claims), its header at
  `sp + 0x18` and `reserve(n)` (which keeps it: `hdr_reads`), then enters the copy loop (`Loop.loop`) or, with no
  claims, goes to `sample` (`Mid.mid`); `BaseM` at both from the frame (`base_of`).

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningT.Mid

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

-- Raised: one executor run through `alloc`, `handle_error` and `reserve` on both of the block's paths, and both
-- continuations' frame and slot proofs in the same declaration.
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **`verify_stacked_opening` is total**, with 128 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH nS nW nD nV : Nat} (hnA : 128 + needA ≤ need) (hnR : 128 + needR ≤ need)
    (hnH : 128 + needH ≤ need) (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need) (hnD : 128 + nD ≤ need)
    (hnV : 128 + nV ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH)
    (hsa : Transcript.SampleT.specT env p L.sample.idx nS) (hpw : Field.PowersT.SpecT env p L.powers.idx nW)
    (hdot : HoldsT env p L.dot.idx nD (Multilinear.DotSliceSafeT.PreO env) (fun _ _ _ _ => True)
      (Stop := AbortStop))
    (hvw : VerifyWhirT.specT env p L.verifyWhirVerifyStackedOpeningClosure1.idx nV) :
    specT env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, hP, h16⟩, hW⟩ := hpre
  have hsl : SliceN env (regs .x14) (regs .x15) 80 := hP.2.2.2.2.2.2.2.2.2.1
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
  rv_symT hp stop [92, 118] with [hL, hlim, hs4] using [hal', hres, hhe]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
      Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try
    fail_if_success show rvIsa.Total _ _ _ _ _
    rv_closeT
  all_goals try (exfalso; first | exact hc hc_1 | exact hc_1 hc)
  all_goals have hpre := hP'.down
  all_goals have hO : OwnedT env m top (regs .x10) := hsp ▸ hpre.2.1
  · -- no claims: straight to `sample`
    have hB : BaseM env ret top regs m m1 := base_of ?_ ?_ ?_ ?_ hpre.1 hO hnx (by omega)
    · refine mid env p i L hp hL hnS hnW hnD hnV hsa hpw hdot hvw hstop hk hstk h16 hW hnx hsp hpre _ _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, by rw [hc]; decide, hB, .inl (by rw [hc]; rfl)⟩
      · show m1.getMem (top + 18446744073709551528#64) = regs .x15
        have h := hret1_16
        rw [(hdr_reads _ _ _ _).2.2, (Runtime.SavedT.hdr_at _ _ m1).2.2.2.2] at h
        rw [hc]; exact h
      · show (0#64 : Word) = regs .x15
        rw [hc]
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
  · -- a block from `alloc`: into the loop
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
    have hB : BaseM env ret top regs m m3 := base_of ?_ ?_ ?_ ?_ hpre.1 hO hnx (by omega)
    · refine loop env p i L hp hk hstk (by omega) h16 hW hsp hpre hsw hsa8 (q := r2 .x10)
        (mid env p i L hp hL hnS hnW hnD hnV hsa hpw hdot hvw hstop hk hstk h16 hW hnx hsp hpre)
        ((regs .x15).toNat - 1) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hv.2, ?_, rfl, rfl, rfl, by omega, ?_, ?_, ?_,
          hB, hret2_16, by omega, hret2_17⟩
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

end Rv64mc.Proof.Whir.VerifyStackedOpeningT

/-- info: 'Rv64mc.Proof.Whir.VerifyStackedOpeningT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyStackedOpeningT.total
