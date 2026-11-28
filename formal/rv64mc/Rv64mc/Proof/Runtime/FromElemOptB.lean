/-
  Rv64mc.Proof.Runtime.FromElemOptB

  `<Option<E> as SpecFromElem>::from_elem` (`vec![elem; n]`) never aborts where the heap at entry holds its budget
  (`FromElemOptSpecB`, `feoBudget = 96 n + 224`): its block of `24 n` bytes and `alloc`'s rounding, and what
  `reserve`'s stated budget charges (`ReserveB.reserveBudget`, `(3 n + 8) 24 + 7`, though `reserve` allocates
  nothing). `Fits` bounds `n` below `2^26`, so the capacity check against `isize::MAX / 24` passes (no
  `handle_error`). The proof is `FromElemOptT.total`'s, with `alloc` through its heap use and `reserve` through
  `ReserveSpecB`; `FromElemOptT.tail` and `loop`, which have no abort, are reused.

  ## Main definitions

  * `feoBudget`, `FromElemOptPreB`, `FromElemOptSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Runtime.FromElemOptT
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Runtime.FromElemOptB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.FromElemT (hdr_kept hdr_spare data0)
open Rv64mc.Proof.Runtime.FromElemOptT (FromElemOptPreT tail ovf)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (ReserveSpecB reserveBudget)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal (Link tmpl d_c8_d6dfd6bc_words)

/-- `from_elem::<Option<E>>`'s budget, from the count `n` (`a2`). -/
def feoBudget (regs : Reg → Word) (_m : MachineState) : Nat := 96 * (regs .x12).toNat + 224

/-- `from_elem`'s precondition with no abort: `FromElemOptPreT`, `Fits`, and the element allocated before the
    entry or on the stack (`Placed`, for `HoldsT.within`). -/
def FromElemOptPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromElemOptPreT env regs m ∧ Fits env feoBudget regs m ∧ Runtime.WinB.Placed env m (regs .x11) 24

/-- **`from_elem::<Option<E>>` with no abort.** -/
def FromElemOptSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromElemOptPreB env) (ClonePostT env 24) SretVecOut

set_option rv_sym.heap true in
/-- **`from_elem::<Option<E>>` with no abort**, with 64 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needR needH : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need) (hnH : 64 + needH ≤ need)
    (hac : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : ReserveSpecB env 8 24 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : FromElemOptSpecB env p i need := by
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [76] with [hL, hw] using [hac, hres, hhe]
  · exact (data0 hpre_15 hdata Nat.one_pos).1
  · exact (data0 hpre_15 hdata Nat.one_pos).2
  -- the capacity check's failure: not reached, `Fits` bounds `n`
  all_goals try (show False
                 have hf := hpre_12
                 unfold Fits feoBudget at hf
                 have hEnd := hpre_15.heapEnd_le
                 have hle : regs .x12 ≤ 384307168202282325#64 := BitVec.le_def.2 (by
                   rw [show (384307168202282325#64 : Word).toNat = 384307168202282325 from rfl]
                   omega)
                 rw [BitVec.lt_def] at hc
                 rw [BitVec.le_def] at hle
                 omega)
  all_goals have hov := ovf hc_1
  -- `alloc`'s `Fits` and `reserve`'s bytes and `Fits` (the header holds `0` or `n` and length `0`)
  all_goals try (simp only [allocBudget]
                 have hf := hpre_12
                 unfold Fits feoBudget at hf
                 simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1]
                 omega)
  all_goals try (have hf := hpre_12
                 unfold Fits feoBudget at hf
                 have hEnd := hpre_15.heapEnd_le
                 try simp only [show (0#64 : Word).toNat = 0 from rfl]
                 omega)
  all_goals try (simp only [reserveBudget]
                 have hf := hpre_12
                 unfold Fits feoBudget at hf
                 have hr552 := fun N c q => (Multilinear.SelectorPoint.hdr_reads N top c q).1
                 have hr568 := fun N c q => (Multilinear.SelectorPoint.hdr_reads N top c q).2.2
                 simp only [vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_zero,
                   Multilinear.SelectorPoint.at64_16, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
                   hr552, hr568, show (0#64 : Word).toNat = 0 from rfl]
                 first
                   | omega
                   | (have hn2 := hret2_19
                      simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hov.1]
                        at hn2
                      omega))
  all_goals try
    first
    | refine tail hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9 hpre_10
        hpre_11 hpre_15 hpre_14 hpre_15.next_ge hpre_15.heapEnd_le hov _ _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ 0#64 8#64
        (hdr_kept rfl (fun _ _ => rfl) keep1_1 ?_ ?_) ?_ hret1_15 hret1_26 ?_
    | refine tail hp (by omega) hk hpre_3 hpre_5 ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9 hpre_10
        hpre_11 hpre_15 hpre_14 hpre_15.next_ge hpre_15.heapEnd_le hov _ _
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (regs .x12) (r2 .x10)
        (hdr_kept rfl keep2_1 keep3_1 ?_ ?_) ?_ hret3_15 (hret3_26.trans hret2_20) ?_
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  all_goals
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64⟩ := Multilinear.SelectorPoint.slots hlim
    obtain ⟨hF0, -⟩ := Multilinear.SelectorPoint.prologue (ret := ret) (regs := regs) hlim hpre_5
    have hgo : ∀ {R : Reg → Word} {M : MachineState} {b : Word}, R .x10 = top + 18446744073709551552#64 →
        GrowOut R M b → env.stackLimit.toNat ≤ b.toNat ∧ b.toNat < top.toNat := fun hx hb => by
      have := Multilinear.SelectorPoint.grow_in hx (by omega) hb; unfold InRange at this; omega
  -- no bytes: the dangling pointer
  · have h0 : (regs .x12).toNat = 0 := by have := hov.1; rw [hc] at this; simp at this; omega
    exact (hret1_17 (hdr_spare _ _ _ _ (by omega))).1
  · have h0 : (regs .x12).toNat = 0 := by have := hov.1; rw [hc] at this; simp at this; omega
    exact (hret1_17 (hdr_spare _ _ _ _ (by omega))).2
  · exact Multilinear.frame_call_own (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store hF0
      (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) hret1_14 (by omega) fun b hb => hgo rfl hb
  · have := hov.1; rw [hc] at this; simp at this
    exact Or.inl ⟨by omega, trivial⟩
  -- a block from `alloc`
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).1
  · exact (hret3_17 (hdr_spare _ _ _ _ le_rfl)).2
  · exact Multilinear.frame_call_own (Tactic.frame_store (Tactic.frame_store (Tactic.frame_store
      (Tactic.frame_call hF0 hret2_14 (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega)
      (by omega)) hret3_14 (by omega) fun b hb => hgo rfl hb
  · have hpos : 0 < (regs .x12).toNat :=
      Nat.pos_of_ne_zero fun h => hc_2 (BitVec.eq_of_toNat_eq (by rw [hov.1, h]; rfl))
    have hn3 := hret3_14.1
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at hn3
    refine Or.inr ⟨trivial, hpos, ⟨hret2_16, ?_⟩, hret2_17⟩
    rw [hov.1] at hret2_18
    omega

/-- `FromElemOptPreB` at the heap end `hE = NEXT + feoBudget`: the result's slot `Owned` (below `NEXT` or above the
    stack pointer), so `Placed`; the element `Placed` by the precondition. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (FromElemOptPreB env) ret top regs m)
    (hle : (env.next m).toNat + feoBudget regs m = hE.toNat) : FromElemOptPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hw', ha'⟩, hf, hel⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, Runtime.WinB.InWin.lower hw' hel hn hge, ha'⟩, ?_, hel⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`from_elem::<Option<E>>`'s heap use**: `NEXT` at most `feoBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FromElemOptSpecB env p i need)
    (hl : ∀ hE, FromElemOptSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (FromElemOptPreB env)
      (fun regs m r' m' => ClonePostT env 24 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + feoBudget regs m) SretVecOut :=
  HoldsT.within (Pre := FromElemOptPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Runtime.FromElemOptB

/-- info: 'Rv64mc.Proof.Runtime.FromElemOptB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.FromElemOptB.total
