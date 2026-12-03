/-
  Rv64mcFaithful.ProofF.Bus.Framework.Third

  **`verify_bus_balance`'s closure 2: the third `dot`** (wave B2), labels 87 to 107: `weights[..5]`'s bound
  (passed already), `bytecode_index` read, `[SEP_BYTECODE, bytecode_index, bytecode_count]` stored at `sp + 0x80`,
  `dot(&weights[..3], ..)` (F's `DotC`), to `exitT`.

  ## Main results

  * `third`
-/

import Rv64mcFaithful.ProofF.Bus.Framework.Exit

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

set_option maxHeartbeats 380000 in -- one executor run: the bound, the loads, the stores and the call
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 87 to 107**: from the second `dot`'s return, the third `dot`, to `exitT`. -/
theorem third {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {ws mem : List E} {bw bm : List Hole} {mi bi bs pc mc bcnt : E} {Qw : Word} {q : Nat}
    (F : Fx env p i L need Q ret top rest regs m live τ ws mem bw bm mi bi bs pc mc bcnt Qw q) {a b : E}
    (h1 : Model.dotRust (ws.take 3) (arr1 pc) = some a) (h2 : Model.dotRust (ws.take 5) (arr2 mem mi mc) = some b)
    (h4 : 4 < ws.length) (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551344#64 ∧ R .x8 = regs .x10 ∧ R .x9 = regs .x11 ∧
      R .x10 = (Model.limbs b).1 ∧ R .x11 = (Model.limbs b).2 ∧ R .x18 = regs .x17 ∧ R .x19 = regs .x16 ∧
      R .x21 = (Model.limbs a).1 ∧ R .x23 = (Model.limbs a).2 ∧ R .x24 = Qw ∧ R .x25 = cap regs m 0 ∧
      R .x26 = 2#64 ∧ R .x27 = regs .x27)
    (hS : St env live q top ret regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hpre_2 := F.x2
  have hstk := F.stk
  have hal := F.al
  have hSI := F.hSI
  obtain ⟨nD, hD, hnD⟩ := F.hDot
  obtain ⟨-, hpre_6, hpre_7, hpre_8, hpre_9, hpre_10, hpre_11, -, hWs, -, -, -, hBi, -, -, -, hBc⟩ := F.pre
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hS.2.2.2.2.1.winFacts
  have hlim : env.stackLimit.toNat + 272 ≤ top.toNat := by omega
  have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
  have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  have hlay := env.layout
  -- the captures and what they point to, read as at entry
  have hc3 : M.getMem (regs .x11 + 24#64) = cap regs m 3 := cap_keep hS hpre_2 (by omega) hx2' hpre_10 (by decide)
  obtain ⟨hW8, hW16, hWsl⟩ := vec_slice (sp := top) hS hsp hWs
  obtain ⟨hb0, hb1, hb8, hbw⟩ := e_keep hS hsp hBi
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
  generalize cap regs m 0 = W at hW8 hW16 hWsl hR hWw hWR
  generalize cap regs m 3 = BI at hc3 hb0 hb1 hb8 hbw
  have hWl := hWsl.1
  generalize m.getMem (W + 8#64) = P at hW8 hWsl
  rw [hWl] at hW16
  have hP3 := eslice_take hWsl (n := 3) (by omega)
  have hwl : ws.length < 2 ^ 60 := by
    have := hWsl.2.1.1; simp only [List.length_map, GenF.Layouts.E.byteSize] at this; omega
  have hW8a : W.toNat % 8 = 0 := hWR.1
  have hWb : W.toNat + 24 < 2 ^ 64 := by
    have hw16 := hWw 16 (by omega); rw [inWindow_iff] at hw16
    have e : (W + BitVec.ofNat 64 16).toNat = (W.toNat + 16) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [e] at hw16
    have hlt := W.isLt
    rcases hw16 with h | h <;> omega
  obtain ⟨⟨g, hA⟩, hFr, hSv, hSt, hW, hcd⟩ := id hS
  rv_introT hR
  rv_symTH hp stop [216] with [hL, hnD, hstk] using [keepAbove (hD (ws.take 3) (arr3 bi bcnt)), hSI]

  all_goals try simp only [hc3, hb0, hb1, hW8]
  all_goals have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  all_goals have e272 : (top + 18446744073709551344#64).toNat = top.toNat - 272 := toNat_neg rfl (by omega)
  all_goals have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  all_goals have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  all_goals have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  all_goals have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  all_goals have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  · exact hWw 16 (by omega)
  · intro fr st r' m' _ _
    exfalso
    rw [hW16, BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    simp at hc; omega
  · rw [inWindow_iff] at hbw ⊢; omega
  · rw [inWindow_iff] at hbw ⊢; rw [toNat_add_lt (by omega)]; omega
  · exact hWw 8 (by omega)

  · exact (eslice_keep hP3 (fun y hy => by rd [e144, e136, e128, e120, e112, e104]) (by rw [e272]; omega)).2.1.2
  · exact (eslice_keep (M' := M) hP3 (fun _ _ => rfl) (by rw [e272]; omega)).2.2
  -- the array
  · rfl
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x12, e144, arr3, List.length_map,
      List.length_cons, List.length_nil, GenF.Layouts.E.byteSize]; omega
  · refine (arr_slice3 (env := env) (by rw [e144]; omega) (by rw [inWindow_iff, e144]; omega) (le_refl _)
      (by rw [e144]; omega) ?_ ?_ ?_ ?_ ?_ ?_).2.1.2 <;> rd [e144, e136, e128, e120, e112, e104]
    · rw [limbs_sep]
    · rw [limbs_sep]
    · rw [← hBc]
    · rw [← hBc]
  · right
    simp only [arr3, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize, e144, e272]
    refine ⟨by omega, by rw [inWindow_iff]; omega, .inr (by omega)⟩
  -- the callee's stop
  · intro fr st r' m' hs hacc
    exact F.hstop fr st r' m' ⟨hs.1, .inr (fail_dot3 h1 h2 hs.2)⟩ hacc
  -- the return
  · simp only [hc3, hb0, hb1] at hret2_14 hret2_17 hret2_18
    obtain ⟨c, hc', hv0, hv1⟩ := hret2_16
    refine exitT F h1 h2 hc' _ m2 ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 ..,
      (Tactic.rf_get_x10 ..).trans hv0, (Tactic.rf_get_x11 ..).trans hv1, Tactic.rf_get_x18 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x24 .., Tactic.rf_get_x27 ..⟩
      (St.keep hS hpre_2 (by omega) (fun y hy => ?_) hret2_15 (by rw [hret2_18]; simp only [code_setMem']))
    rw [hret2_14 y fun hw => hw.elim (fun h => hy ⟨h.1, by have := h.2; rw [e272] at this; omega⟩) id]
    rd [e144, e136, e128, e120, e112, e104]

end Rv64mc.ProofF.Bus.Framework

/-- info: 'Rv64mc.ProofF.Bus.Framework.third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Framework.third
