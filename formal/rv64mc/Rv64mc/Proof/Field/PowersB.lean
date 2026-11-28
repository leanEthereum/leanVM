/-
  Rv64mc.Proof.Field.PowersB

  `powers` never aborts on a heap holding its budget (`specB`): `PowersT`'s total contract with no stopping set,
  under `PreB`, `PowersT.PreT` and `Fits env powBudget`, `powBudget = 16 n + 7`: the block of `n` elements
  (`alloc`). `Fits` bounds `16 n` far below `2^63`, so the capacity-overflow `handle_error` is not reached; `alloc`
  is taken with its second contract and heap use (`AllocB.AllocSpecB` under `HoldsT.within`). The loop's
  `grow_one` is not reached (the capacity is `n`, `PowersT.loop` refutes the call), so the loop is `PowersT.loop`
  unchanged; the proof is `PowersT.total`'s.

  ## Main definitions

  * `powBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.PowersT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Multilinear.SelectorPointB

namespace Rv64mc.Proof.Field.PowersB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Field.PowersT (PreT PostT saved_frame pro_frame slots exit loop hdr hdr_congr)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Gen.Verifier.Field.Powers (Link tmpl)

/-- The block of `n` elements. -/
def powBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  16 * (regs .x13).toNat + 7

/-- The precondition with no abort: `PowersT.PreT` and `Fits` of `powBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env powBudget regs m

/-- **`powers` with no abort**: `PowersT.PostT`, writing at most the result's header. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut Layouts.Vec.byteSize)

set_option rv_sym.heap true in
/-- **`powers` never aborts under `Fits` of `powBudget`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 96 + needA ≤ need) (hnM : 96 + needM ≤ need) (hnH : 96 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hmul : EMulT.specT env p L.mul.idx needM)
    (hhe : Runtime.Aborts env p L.handleError.idx needH) : specB env p i need := by
  rv_autoT hp stop [118, 140] with [hL] using [hal, hmul, hhe]
  all_goals have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  any_goals have hov := SelectorPoint.ovf hc_1
  all_goals have hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize :=
    ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  all_goals obtain ⟨hF0, hS0⟩ := saved_frame (ret := ret) (regs := regs) hlim hpre_5 hpre_4
  · -- `n = 0`: the empty header copied
    obtain ⟨hF1, hS1, -⟩ := pro_frame (c := 0#64) (q := 8#64) (l := 0#64) hlim hF0 hS0
    refine exit hp (by omega) hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_12 hpre_11 hpre_12.next_ge hov.2 _ _
      ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => by rw [hc]; rfl, fun k hk => absurd hk (by rw [hc]; simp),
        Or.inl ⟨by rw [hc]; rfl, rfl⟩, hF1, hS1, rfl⟩
    all_goals rv_closeT
  · exfalso; have := hov.1; rw [hc_2] at this; exact hc (BitVec.eq_of_toNat_eq (by simp at this ⊢; omega))
  · omega
  · -- `alloc`'s `Fits`: the block of `n` elements
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have := hpre_10
    unfold Fits powBudget at this
    rw [hov.1]
    omega
  · exfalso; exact hc_2 (by rw [hc]; rfl)
  · -- the loop from its first pass
    have e96 := (slots hlim).2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hF1, hS1, hn1⟩ := pro_frame (c := regs .x13) (q := r1 .x10) (l := 0#64) hlim
      (Multilinear.frame_call_own hF0 hret1_14 (by omega) fun _ h => h.elim) hret1_15
    refine loop hp hL (by omega) hmul hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_12 hpre_11 hpre_12.next_ge
      hpre_12.heapEnd_le (M0 := hdr m1 top (regs .x13) (r1 .x10) 0#64) ⟨hret1_16, by rw [hn1, ← hret1_18, hov.1]⟩
      hret1_17 hov.2 ((regs .x13).toNat - 1) _ _ ⟨0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, hdr_congr keep1_1, fun k hk => absurd hk (Nat.not_lt_zero _), hF1, hS1, hret1_20, le_rfl⟩
    · have := Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h); simp; omega
    all_goals rv_closeT
    all_goals exact rfl
  · -- `handle_error`: `16 n` fits an `isize`, the heap holds `16 n`
    have := hpre_10
    unfold Fits powBudget at this
    have := hpre_12.heapEnd_le
    exact hc (SelectorPointB.no_ovf (by omega))

/-- `PreB` at the heap end `NEXT + powBudget`: the slot is the caller's, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + powBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  refine ⟨⟨ho, OwnSliceB.inWin_lower hw ho hlim hn (by omega), ha⟩, ?_⟩
  show (env.next m).toNat + powBudget regs m ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Field.PowersB

/-- info: 'Rv64mc.Proof.Field.PowersB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.PowersB.total
