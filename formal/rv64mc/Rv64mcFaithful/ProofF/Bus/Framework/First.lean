/-
  Rv64mcFaithful.ProofF.Bus.Framework.First

  **`verify_bus_balance`'s closure 2: the first `dot`** (wave B2), labels 40 to 52: `[1, pc, gpow(0)]` stored at
  `sp`, `dot(&weights[..3], ..)` (F's `DotC`), to `second`.

  ## Main results

  * `first`
-/

import Rv64mcFaithful.ProofF.Bus.Framework.Second

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

set_option maxHeartbeats 280000 in -- one executor run: the load, the stores and the call
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 40 to 52**: past `weights[..3]`'s bound, the first `dot`, to `second`. -/
theorem first {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {ws mem : List E} {bw bm : List Hole} {mi bi bs pc mc bcnt : E} {Qw : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ ws mem bw bm mi bi bs pc mc bcnt Qw q)
    (h3 : 2 < ws.length) (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧ R .x18 = regs .x17 ∧
      R .x19 = regs .x16 ∧ R .x20 = regs .x15 ∧ R .x21 = regs .x13 ∧ R .x22 = regs .x14 ∧ R .x23 = regs .x12 ∧
      R .x24 = Qw ∧ R .x25 = cap regs m 0 ∧ R .x27 = regs .x27)
    (hS : St env live q top ret regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hpre_2 := F.x2
  have hstk := F.stk
  have hal := F.al
  obtain ⟨nD, hD, hnD⟩ := F.hDot
  obtain ⟨-, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, -, hWs, -, -, -, -, -, hPc, -, -⟩ := F.pre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hS.2.2.2.2.1.winFacts
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
  have hlay := env.layout
  obtain ⟨hW8, hW16, hWsl⟩ := vec_slice (sp := top) hS hsp hWs
  have hWR := hWs.1
  have hWw : ∀ o : Nat, o ≤ 16 → inWindow (cap regs m 0 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    obtain ⟨⟨g, hA⟩, -⟩ := hS
    simp only [GenF.Layouts.Vec.byteSize] at hWR
    rcases hWR.2 with h | ⟨b, hb, h1, h2⟩
    · rw [inWindow_iff, toNat_add_lt (by omega)]; rw [hpre_2] at h; right; constructor <;> omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      rw [inWindow_iff, toNat_add_lt (by omega)]; left; constructor <;> omega
  generalize hWd : cap regs m 0 = W at hW8 hW16 hWsl hR hWw hWR
  have hWl := hWsl.1
  generalize m.getMem (W + 8#64) = P at hW8 hWsl
  have hwl : ws.length < 2 ^ 60 := by
    have := hWsl.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  have hP3 := eslice_take hWsl (n := 3) (by omega)
  have hW8a : W.toNat % 8 = 0 := hWR.1
  obtain ⟨⟨g, hA⟩, hFr, hSv, hSt, hW, hcd⟩ := id hS
  rv_introT hR
  rv_symTH hp stop [106] with [hL, hnD, hstk] using [keepAbove (hD (ws.take 3) (arr1 pc))]
  all_goals try simp only [hW8]
  all_goals have e272 : (top + 18446744073709551344#64).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  all_goals have e264 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := toNat_neg rfl (by omega)
  all_goals have e256 : (top + 18446744073709551360#64).toNat = top.toNat - 256 := toNat_neg rfl (by omega)
  all_goals have e248 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := toNat_neg rfl (by omega)
  all_goals have e240 : (top + 18446744073709551376#64).toNat = top.toNat - 240 := toNat_neg rfl (by omega)
  all_goals have e232 : (top + 18446744073709551384#64).toNat = top.toNat - 232 := toNat_neg rfl (by omega)
  · exact hWw 8 (by omega)
  -- `weights[..3]`, kept by the stores
  · exact (eslice_keep hP3 (fun y hy => by rd [e272, e264, e256, e248, e240, e232]) (by rw [e272]; omega)).2.1.2
  · exact (eslice_keep (M' := M) hP3 (fun _ _ => rfl) (by rw [e272]; omega)).2.2
  -- the array
  · rfl
  · simp only [e272, arr1, List.length_map, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize]; omega
  · refine (arr_slice3 (env := env) (by rw [e272]; omega) (by rw [inWindow_iff, e272]; omega) (le_refl _)
      (by rw [e272]; omega) ?_ ?_ ?_ ?_ ?_ ?_).2.1.2 <;> rd [e272, e264, e256, e248, e240, e232]
    all_goals first | rw [limbs_one] | rw [limbs_gpow0] | rw [← hPc]
  · right
    simp only [arr1, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize, e272]
    refine ⟨by omega, by rw [inWindow_iff]; omega, .inr (le_refl _)⟩
  -- the callee's stop
  · intro fr st r' m' hs hacc
    exact F.hstop fr st r' m' ⟨hs.1, .inr (fail_dot1 hs.2)⟩ hacc
  -- the return
  · obtain ⟨a, ha', hv0, hv1⟩ := hret1_16
    refine second F ha' h3 _ m1 ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 ..,
      (Tactic.rf_get_x10 ..).trans hv0, (Tactic.rf_get_x11 ..).trans hv1, Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x24 ..,
      (Tactic.rf_get_x25 ..).trans hWd.symm, Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
      (St.keep hS hpre_2 (by omega) (fun y hy => ?_) hret1_15 (by rw [hret1_18]; simp only [code_setMem']))
    rw [hret1_14 y fun hw => hw.elim (fun h => hy ⟨h.1, by have := h.2; rw [e272] at this; omega⟩) id]
    rd [e272, e264, e256, e248, e240, e232]

end Rv64mc.ProofF.Bus.Framework

/-- info: 'Rv64mc.ProofF.Bus.Framework.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Framework.first
