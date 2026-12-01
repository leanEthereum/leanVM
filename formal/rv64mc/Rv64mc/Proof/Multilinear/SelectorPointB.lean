/-
  Rv64mc.Proof.Multilinear.SelectorPointB

  `selector_point` never aborts on a heap holding its budget (`specB`): `SelectorPointT`'s total contract with no
  stopping set, under `PreB`, `SelectorPointT.PreT` and `Fits env spBudget`, `spBudget = 64 n + 160`: the block of
  `n` elements (`alloc`, `16 n + 7`) and `Vec::reserve`'s budget for `n` more at capacity `n`
  (`ReserveB.reserveBudget`, `48 n + 135`). `Fits` bounds `16 n` far below `2^63`, so the capacity-overflow
  `handle_error` is not reached; `alloc` and `reserve` are taken with their second contracts and heap use
  (`AllocB.AllocSpecB` and `ReserveB.ReserveSpecBW`, `HoldsT.within`'s postconditions). The proof is
  `SelectorPointT.total`'s; the parts after `reserve` are `SelectorPointT`'s (no callee, no abort).

  ## Main definitions

  * `spBudget`, `PreB`, `specB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Multilinear.SelectorPointT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.ReserveB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Multilinear.SelectorPointB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.SelectorPoint (After Inv MemInv TailInv mem_step exit_fin fin after_of slots ovf
  prologue grow_in hdr_reads cnt_iff cnt_step)
open Rv64mc.Proof.Multilinear.SelectorPointT (PreT PostT tail ptr_kept)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.ReserveB (reserveBudget ReservePreB ReservePostB)
open Rv64mc.Gen.Verifier.Multilinear.SelectorPoint (Link tmpl)

/-- The block of `n` elements and `reserve`'s budget for them. -/
def spBudget (regs : Reg → Word) (_m : MachineState) : Nat :=
  64 * (regs .x12).toNat + 160

/-- The precondition with no abort: `SelectorPointT.PreT` and `Fits` of `spBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env spBudget regs m

/-- **`selector_point` with no abort**: `SelectorPointT.PostT`, writing at most the result's header. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) (Spec.Whir.SretOut Layouts.Vec.byteSize)

/-- The overflow check `16 n > isize::MAX` (`ovf`'s) fails for `n < 2^59`. -/
theorem no_ovf {x : Word} (h : x.toNat < 2 ^ 59) :
    BinOp.ult.eval 0#64 (x >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (x <<< 4) = 0#64 := by
  have h1 : x >>> 60 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat]
    omega
  have h2 : (x <<< 4).toNat = 16 * x.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
  have h3 : ¬ BitVec.ult 9223372036854775800#64 (x <<< 4) := by
    simp only [BitVec.ult, decide_eq_true_eq, h2]; simp only [BitVec.toNat_ofNat]; omega
  simp [BinOp.eval, h1, h3]

set_option rv_sym.heap true in
/-- **`selector_point` never aborts under `Fits` of `spBudget`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needR needH : Nat} (hnA : 64 + needA ≤ need) (hnR : 64 + needR ≤ need) (hnH : 64 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH) : specB env p i need := by
  rv_autoT hp stop [78] with [hL] using [hal, hres, hhe]
  all_goals have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  any_goals have hov := ovf hc_1
  all_goals obtain ⟨hF0, hn0, p8, p16, p24, p32, p40⟩ := prologue (ret := ret) (regs := regs) hlim hpre_5
  all_goals have hown : env.Owned m top (regs .x10) Layouts.Vec.byteSize :=
    ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
  all_goals obtain ⟨e8, e16, e24, e32, e40, e48, e56, e64⟩ := slots hlim
  on_goal 16 =>
    have hF2 := Tactic.frame_call hF0 hret2_14 (by omega)
    have k2 : ∀ a : Word, top.toNat - 64 ≤ a.toNat → m2.getMem a = _ := fun a ha =>
      keep2_1 a (by rw [BitVec.le_def]; omega)
    refine tail hp (by omega) hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_12 hpre_11 hpre_12.next_ge
      hpre_12.heapEnd_le _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        after_of hlim hF2 (by rw [k2 _ (by omega), p8]) (by rw [k2 _ (by omega), p16])
          (by rw [k2 _ (by omega), p24]) (by rw [k2 _ (by omega), p32]) (by rw [k2 _ (by omega), p40]) hret3_14
          (fun b h => grow_in rfl (by omega) h) hret3_15 hret3_16 hret3_17 (by omega)
          (Or.inr ⟨rfl, hret2_16, by rw [hov.1] at hret2_18; omega⟩)⟩
      (hret3_27.trans hret2_20) ?_
    rw [ptr_kept (hret3_17 (Runtime.FromElemT.hdr_spare _ _ _ _ le_rfl)).2]; exact hret2_17
  on_goal 7 =>
    refine tail hp (by omega) hk hpre_3 hpre_5 hown hpre_8 hpre_9 hpre_12 hpre_11 hpre_12.next_ge
      hpre_12.heapEnd_le _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        after_of hlim hF0 p8 p16 p24 p32 p40 hret1_14 (fun b h => grow_in rfl (by omega) h) hret1_15 hret1_16
          hret1_17 (by omega) (Or.inl ⟨?_, hc⟩)⟩ hret1_27 ?_
    · have := hov.1; rw [hc] at this; simp at this; omega
    · rw [ptr_kept (hret1_17 (Runtime.FromElemT.hdr_spare _ _ _ _ (by omega))).2]; rfl
  all_goals try simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, BitVec.add_zero,
    Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try rv_closeT
  -- `reserve`'s `Fits` with no element: the header's capacity and length `0`
  · simp only [reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_zero, SelectorPoint.at64_16,
      (hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have h0 := hov.1
    rw [hc] at h0
    simp only [BitVec.toNat_ofNat] at h0 ⊢
    have := hpre_10
    unfold spBudget at this
    omega
  -- `alloc`'s `Fits`: the block of `n` elements
  · simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have := hpre_10
    unfold spBudget at this
    rw [hov.1]
    omega
  -- `reserve`'s `Fits` after `alloc`: capacity and additional `n`, length `0`
  · simp only [reserveBudget, vecCap, vecLen, Layouts.Vec.cap, Layouts.Vec.len, BitVec.add_zero, SelectorPoint.at64_16,
      (hdr_reads _ _ _ _).1, (hdr_reads _ _ _ _).2.2, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    have := hpre_10
    unfold spBudget at this
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret2_19
    rw [hov.1] at hret2_19
    have : (0#64 : Word).toNat = 0 := rfl
    omega
  -- `handle_error`: `16 n` fits an `isize`, the heap holds `64 n`
  · have := hpre_10
    unfold spBudget at this
    have := hpre_12.heapEnd_le
    exact hc (no_ovf (by omega))


/-- `PreB` at the heap end `NEXT + spBudget`: the slot is the caller's, so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + spBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  refine ⟨⟨ho, OwnSliceB.inWin_lower hw ho hlim hn (by omega), ha⟩, ?_⟩
  show (env.next m).toNat + spBudget regs m ≤ _
  rw [Env.lowerHeap_heapEnd (by omega)]
  omega

end Rv64mc.Proof.Multilinear.SelectorPointB

/-- info: 'Rv64mc.Proof.Multilinear.SelectorPointB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.SelectorPointB.total
