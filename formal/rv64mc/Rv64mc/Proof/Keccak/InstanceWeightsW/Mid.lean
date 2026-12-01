/-
  Rv64mc.Proof.Keccak.InstanceWeightsW.Mid

  `instance_weights` between its loops with the values: `InstanceWeightsT.mid`'s run (the weights' block allocated
  and `reserve`d), `powers` kept in the frame through `alloc`, the header's stores and `reserve`, and no weight yet in
  the block.

  ## Main definitions

  * `BInvW`

  ## Main results

  * `res_keep`, `midW`
-/

import Rv64mc.Proof.Keccak.InstanceWeightsW.LoopA

namespace Rv64mc.Proof.Keccak.InstanceWeightsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Keccak.InstanceWeightsT
open Rv64mc.Gen.Verifier.Keccak.InstanceWeights (Link tmpl)

/-- `BInv` with `powers` done and the first `16 - j` weights in the block. -/
def BInvW (env : Env) (s : E) (ret top : Word) (regs : Reg → Word) (m : MachineState) (D q : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BInv env ret top regs m D q j R M ∧ PowW s 23 top M ∧ WtW s q (16 - j) M

/-- **Across `reserve` of the weights' header**: the frame below the header kept. -/
theorem res_keep {env : Env} {top : Word} {out : Word → Prop} {M m1 : MachineState}
    (hlim : env.stackLimit.toNat + 528 ≤ top.toNat)
    (hk : ∀ a : Word, top + 18446744073709551088#64 ≤ a → ¬ out a → m1.getMem a = M.getMem a)
    (hout : ∀ a, out a → a = top + 18446744073709551480#64 ∨ a = top + 18446744073709551488#64) :
    ∀ a : Word, top.toNat - 520 ≤ a.toNat → a.toNat < top.toNat - 136 → m1.getMem a = M.getMem a := by
  have hlay := env.layout
  intro a h1 h2
  have e528 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine hk a (BitVec.le_def.2 (by omega)) fun ho => ?_
  rcases hout a ho with rfl | rfl
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h2; omega

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **Between the loops with the values.** -/
theorem midW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH needR : Nat} (hnA : 528 + needA ≤ need) (hnH : 528 + needH ≤ need) (hnR : 528 + needR ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR) (s : E)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hb : ∀ q R M, BInvW env s ret top regs m (L.d_c64_a72ced70.hi + L.d_c64_a72ced70.lo) q 16 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 196, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvW env s ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 148, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hlay := env.layout
  obtain ⟨⟨-, -, -, hM⟩, hP⟩ := id hI
  have hlim : env.stackLimit.toNat + 528 ≤ top.toNat := by omega
  rv_introT hI
  rv_symT hp stop [196] with [hL, hlim] using [hac, hhe, hres]
  all_goals
    obtain ⟨bc, bp, -, -, -⟩ := hdr top M
    have hn1 := hret1_14.1
    have hn1' := hret1_14.2.1
    have hhe := hW.heapEnd_le
    have hge := hW.next_ge
    have hnM := hM.next_le
    have h18 := hret1_18
    simp only [BitVec.toNat_ofNat] at h18
  -- `reserve(16)`'s precondition
  iterate 4
    simp only [bc, bp, (hdr_stores hlim).1, (hdr_stores hlim).2.1]
    rotate_left
  rotate_left
  · exact .inr (by unfold Env.Live; rw [(hdr_stores hlim).2.2.2, show (16#64).toNat = 16 from rfl]; omega)
  · decide
  · exact .inr ⟨by omega, by
      unfold Env.Live; rw [(hdr_stores hlim).2.2.2, show (16#64).toNat = 16 from rfl]; omega, hret1_17⟩
  · decide
  -- the weights' loop head
  · obtain ⟨hM1, -, rd1⟩ := call_ok hlim hM hret1_14 keep1_1 hret1_19 hret1_15
    have hM2 : Mem env ret top regs m (((m1.setMem (top + 18446744073709551480#64) 16#64).setMem
        (top + 18446744073709551488#64) (r1 .x10)).setMem (top + 18446744073709551496#64) 0#64) :=
      (slot_ok hlim (slot_ok hlim (slot_ok hlim hM1 (by tn) (by tn) _).1 (by tn) (by tn) _).1 (by tn) (by tn) _).1
    have hk3 := res_keep hlim keep3_1 (fun a ha => by
      simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
      exact ha)
    have hP3 : PowW s 23 top m3 := hP.keep (fun a h1 h2 => by
      rw [hk3 a h1 h2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
        rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1)])
      (by omega)
    obtain ⟨hM3, hn3, g480, g488, g496⟩ := res_ok (n := 16) hlim hM2 hret3_14
      (fun a ha => by
        simp only [GrowOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, bc, bp] at ha
        exact ha) keep3_1 hret3_25 hret3_15 hret3_16 hret3_17
      (by rw [(hdr_stores hlim).1, (hdr_stores hlim).2.2.1]; decide)
    rw [(hdr_stores hlim).1] at g480
    rw [(hdr_stores hlim).2.1] at g488
    rw [(hdr_stores hlim).2.2.1] at g496
    rw [(hdr_stores hlim).2.2.2] at hn3
    rw [g496, g488]
    have hz : 0#64 <<< 4 + r1 .x10 = r1 .x10 := by rw [BitVec.zero_shiftLeft, BitVec.zero_add]
    refine hb (r1 .x10) _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp only [Tactic.rf], ?_, ?_, rfl, rfl,
      by omega, Nat.le_refl _, g480, g488, ⟨by omega, by omega, by omega, hret1_17⟩, hM3⟩, hP3, WtW.zero _ _ _⟩
    all_goals simp only [Tactic.rf, hz]
    · rw [toNat_add_ofNat (by omega)]
    · rw [toNat_add_ofNat (by omega)]

end Rv64mc.Proof.Keccak.InstanceWeightsW
