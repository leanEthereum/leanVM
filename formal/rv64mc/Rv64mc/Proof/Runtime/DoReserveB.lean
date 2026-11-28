/-
  Rv64mc.Proof.Runtime.DoReserveB

  `RawVecInner::reserve::do_reserve_and_handle` never aborts (`DoReserveSpecB`) under `grow_amortized`'s
  precondition with no abort (`GrowAmortizedB.GrowPreB`): `grow_amortized` returns `Ok` there, so `handle_error` is
  not called. Its postcondition is `DoReserveSpecT`'s and the new capacity's bound (`GrowAmortizedB.CapBound`). The
  proof is `DoReserveT.total`'s, with `grow_amortized` through `GrowAmortizedSpecB`.

  ## Main definitions

  * `DoReservePostB`, `DoReserveSpecB`

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Runtime.DoReserveT
import Rv64mc.Proof.Runtime.GrowAmortizedB

namespace Rv64mc.Proof.Runtime.DoReserveB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (RawVecT)
open Rv64mc.Proof.Runtime.GrowAmortizedB (GrowPreB CapBound GrowAmortizedSpecB gaBudget)
open Rv64mc.Gen.Alloc.RawVec.RawVecInnerAny.Reserve.DoReserveAndHandleGlobal (Link tmpl)

/-- `do_reserve_and_handle`'s postcondition with no abort: `DoReserveSpecT`'s, and the new capacity bounded. -/
def DoReservePostB (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) :
    Prop :=
  (Grown env m m' (regs .x10) ((regs .x11).toNat + (regs .x12).toNat) (regs .x14).toNat ∧
    RawVecT env m' (regs .x10) (regs .x14).toNat) ∧
    CapBound (m.getMem (rvCapAt (regs .x10))).toNat ((regs .x11).toNat + (regs .x12).toNat)
      (m'.getMem (rvCapAt (regs .x10))).toNat

/-- **`do_reserve_and_handle` with no abort.** -/
def DoReserveSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GrowPreB env) (DoReservePostB env) GrowOut

set_option rv_sym.heap true in
/-- **`do_reserve_and_handle` with no abort**, with 16 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need nga : Nat} (hn : 16 + nga ≤ need) (hga : GrowAmortizedSpecB env p L.growAmortized.idx nga)
    (hhe : Aborts env p L.handleError.idx nga) : DoReserveSpecB env p i need := by
  rv_autoT hp with [hL] using [hga, hhe]
  all_goals
    have hlay := env.layout
    have hown : env.Owned m top (regs .x10) 16 := ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩
    have hlim : env.stackLimit.toNat + 16 ≤ top.toNat := by omega
    have hslot := GrowOne.slot_notin hown hpre_5 hlim
    obtain ⟨h8, h16, hb8, hcap1, hptr1, hout⟩ := GrowOneT.ra_store (ret := ret) hown hpre_5 hlim
    have hnx1 : env.next (m.setMem (top + 0xfffffffffffffff8#64) ret) = env.next m := Env.next_setMem_stack hb8
  -- `grow_amortized`'s precondition, after `ra`'s store
  · rw [hcap1, hptr1]; unfold Env.Live; rw [hnx1]; exact hpre_11
  · rw [hcap1]; exact hpre_12
  · rw [hcap1, hptr1]; exact VecReprT.BufT.mono hpre_15 (by rw [hnx1])
  · rw [hcap1]; exact hpre_12
  · rw [hcap1]; exact hpre_17
  · have := hpre_20
    unfold Fits gaBudget at this
    simp only [gaBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hcap1]
    exact this
  -- `handle_error`: not reached, `grow_amortized` returns `Ok`
  · exact hc rfl
  -- `ra`, read back
  · rw [hret1_14.getMem_above (by rw [h16]; omega) (by rw [h16, h8]; omega) hout]
    exact MachineState.getMem_setMem_eq
  -- the return
  · rw [hcap1] at hret1_22
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (Env.Frame.setMem_stack hpre_5 hb8 (by rw [h8]; omega)).trans hret1_14 (by rw [h16]; omega)
        fun a h => Or.inr (Or.inr (Or.inr h)), hret1_15,
      ⟨GrowOne.grown_of_store hown hpre_11 hslot hb8 hpre_5 (hret1_16 hret1_21), hret1_17, hret1_18, hret1_19,
        hret1_20⟩, hret1_22⟩

/-- **`do_reserve_and_handle`'s heap use**: `NEXT` at most `gaBudget` higher (`HoldsT.within`; its precondition is
    `grow_amortized`'s, which lowers by `GrowAmortizedB.preB_lower`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DoReserveSpecB env p i need)
    (hl : ∀ hE, DoReserveSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (GrowPreB env)
      (fun regs m r' m' => DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + gaBudget regs m) GrowOut :=
  HoldsT.within (Pre := GrowPreB) h hl fun _ _ _ _ _ h hE => GrowAmortizedB.preB_lower h hE

end Rv64mc.Proof.Runtime.DoReserveB

/-- info: 'Rv64mc.Proof.Runtime.DoReserveB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.DoReserveB.total
