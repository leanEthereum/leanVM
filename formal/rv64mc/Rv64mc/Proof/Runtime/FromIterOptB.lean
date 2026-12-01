/-
  Rv64mc.Proof.Runtime.FromIterOptB

  `<Vec<Option<E>> as SpecFromIterNested>::from_iter` over `xs.iter().map(Some)` never aborts where the heap at entry
  holds its budget (`FromIterPreB`): `Fits` bounds the source's `n` elements, so the capacity check passes and
  `handle_error` is not called; `alloc` is called under `Fits` (its heap use, `allocW`'s shape) and `reserve` through
  its contract with no abort (`ReserveB.ReserveSpecB`), the header holding `0` or `n` and length `0`. The proof is
  `FromIterOptT.total`'s.

  ## Main definitions

  * `fioBudget`, `FromIterPreB`, `FromIterSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Runtime.FromIterOptT
import Rv64mc.Proof.Runtime.FromElemOptB

namespace Rv64mc.Proof.Runtime.FromIterOptB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.FromElemT (data0)
open Rv64mc.Proof.Runtime.FromIterOptT (FromIterPreT FromIterPostT SrcT tail ovf2 hdr hdr_reads hdr_kept hdr_spare
  saved saved_frame hdr_frame grow_stack)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Gen.Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter
  (Link tmpl d_c8_131d94e1_words)

/-- `from_iter`'s budget, from the source's `n = (a2 - a1) / 16` elements: the block and `reserve`'s charge. -/
def fioBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  96 * (((regs .x12).toNat - (regs .x11).toNat) / 16) + 224

/-- `from_iter`'s precondition with no abort: `FromIterPreT`, `Fits`, and the source allocated before the entry or
    on the stack (`Placed`, for `HoldsT.within`). -/
def FromIterPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromIterPreT env regs m ∧ Fits env fioBudget regs m ∧
    Runtime.WinB.Placed env m (regs .x11) ((regs .x12).toNat - (regs .x11).toNat)

/-- **`Vec<Option<E>>`'s `spec_from_iter_nested` over `xs.iter().map(Some)` with no abort.** -/
def FromIterSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromIterPreB env) (FromIterPostT env) SretVecOut

set_option rv_sym.heap true in
/-- **`spec_from_iter_nested` for `Vec<Option<E>>` with no abort**, with 80 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_131d94e1, d_c8_131d94e1_words)])
    {need needA needR needH : Nat} (hnA : 80 + needA ≤ need) (hnR : 80 + needR ≤ need) (hnH : 80 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : FromIterSpecB env p i need := by
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [80] with [hL, hw] using [hac, hres, hhe]
  · exact (data0 hpre_16 hdata Nat.one_pos).1
  · exact (data0 hpre_16 hdata Nat.one_pos).2
  -- the capacity check's failure: not reached, `Fits` bounds the source
  all_goals try (show False
                 have hf := hpre_13
                 unfold Fits fioBudget at hf
                 have hEnd := hpre_16.heapEnd_le
                 have hd : (regs .x12 - regs .x11).toNat = (regs .x12).toNat - (regs .x11).toNat :=
                   BitVec.toNat_sub_of_le (BitVec.le_def.2 hpre_10)
                 rw [BitVec.lt_def, hd] at hc
                 simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hc
                 omega)
  all_goals have hov := ovf2 hpre_10 hpre_11 hc_1
  -- `alloc`'s `Fits`, `reserve`'s bytes and `Fits` (the header holds `0` or `n` and length `0`)
  all_goals try (have hf := hpre_13
                 unfold Fits fioBudget at hf
                 have hEnd := hpre_16.heapEnd_le
                 have hr1 := fun N c q => (hdr_reads N top c q).1
                 have hr3 := fun N c q => (hdr_reads N top c q).2.2
                 simp only [hdr] at hr1 hr3
                 simp only [allocBudget, reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len,
                   BitVec.add_zero, FromIterOptT.at16, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
                   hr1, hr3, hov.1, hov.2.1, show (0#64 : Word).toNat = 0 from rfl]
                 first
                   | omega
                   | (have h0 := congrArg BitVec.toNat hc
                      rw [hov.2.1] at h0
                      simp only [BitVec.toNat_ofNat] at h0
                      omega)
                   | (have hn2 := hret2_19
                      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.2.1]
                        at hn2
                      omega))
  on_goal 10 =>
    refine tail hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
      ⟨hpre_10, hpre_11, hpre_12⟩ hpre_16 hpre_15 hpre_16.next_ge hpre_16.heapEnd_le hov.1 hov.2.2 _ _
      ?_ ((regs .x12 - regs .x11) >>> 4) (r2 .x10)
      (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_26.trans hret2_20) ?_
  on_goal 5 =>
    refine tail hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9
      ⟨hpre_10, hpre_11, hpre_12⟩ hpre_16 hpre_15 hpre_16.next_ge hpre_16.heapEnd_le hov.1 hov.2.2 _ _
      ?_ ((regs .x12 - regs .x11 &&& 18446744073709551600#64) + (regs .x12 - regs .x11) >>> 4 <<< 3) 8#64
      (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_26 ?_
  all_goals try exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
    have hF0 : env.Frame top Tactic.F m (saved m top ret regs) := saved_frame hlim hpre_5
    have h24 := hov.2.1
  -- no bytes: the dangling pointer
  · have h0 := congrArg BitVec.toNat hc
    exact (hret1_17 (hdr_spare _ _ _ _ (by rw [hov.1]; omega))).1
  · have h0 := congrArg BitVec.toNat hc
    exact (hret1_17 (hdr_spare _ _ _ _ (by rw [hov.1]; omega))).2
  · have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    exact Multilinear.frame_call_own (hdr_frame hlim hF0) hret1_14 (by omega) fun b hb => grow_stack hlim rfl hb
  · have h0 := congrArg BitVec.toNat hc
    exact Or.inl ⟨by simp only [BitVec.toNat_ofNat] at h0; omega, hc⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · have s80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    exact Multilinear.frame_call_own (hdr_frame hlim (Tactic.frame_call hF0 hret2_14 (by omega))) hret3_14
      (by omega) fun b hb => grow_stack hlim rfl hb
  · have hpos : 0 < ((regs .x12).toNat - (regs .x11).toNat) / 16 :=
      Nat.pos_of_ne_zero fun h => hc_2 (BitVec.eq_of_toNat_eq (by rw [h24, h]; rfl))
    have hn3 := hret3_14.1
    have s56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    have s72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 :=
      Multilinear.slot_toNat (by decide) (by omega) (by decide)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, hpos, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [h24] at hret2_18
    omega


/-- `FromIterPreB` at the heap end `hE = NEXT + fioBudget`: the result's slot `Owned` (below `NEXT` or above the
    stack pointer), so `Placed`; the source `Placed` by the precondition. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (FromIterPreB env) ret top regs m)
    (hle : (env.next m).toNat + fioBudget regs m = hE.toNat) : FromIterPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, h1, h2, h3⟩, hf, hel⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, h1, h2,
    h3.imp id fun h => ⟨Runtime.WinB.InWin.lower h.1 hel hn hge, h.2⟩⟩, ?_, hel⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`from_iter`'s heap use**: `NEXT` at most `fioBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FromIterSpecB env p i need)
    (hl : ∀ hE, FromIterSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (FromIterPreB env)
      (fun regs m r' m' => FromIterPostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + fioBudget regs m) SretVecOut :=
  HoldsT.within (Pre := FromIterPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.FromIterOptB

/-- info: 'Rv64mc.Proof.Runtime.FromIterOptB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromIterOptB.total
