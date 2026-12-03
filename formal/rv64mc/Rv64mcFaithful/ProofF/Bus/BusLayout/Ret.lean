/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Ret

  **`bus_layout`'s epilogue** (wave B2), labels 161 to the return: the saves restored, and `BusLayoutPost` on return
  (the framework's `Vec` owning `P`, the tables' owning `T`, the depth).

  ## Main results

  * `busLayoutRust_framework`, `busLayoutRust_tables`, `busLayoutRust_depth`, `epilogue`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Exit

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

theorem busLayoutRust_framework (fl : List Nat) (bl : List BusBlock) :
    (Model.busLayoutRust fl bl).framework = (pls fl bl).take fl.length := rfl

theorem busLayoutRust_tables (fl : List Nat) (bl : List BusBlock) :
    (Model.busLayoutRust fl bl).tables = (pls fl bl).drop fl.length := rfl

theorem busLayoutRust_depth (fl : List Nat) (bl : List BusBlock) :
    (Model.busLayoutRust fl bl).depth = (Model.stackOffsetsRust (sizes fl bl)).2 := rfl

set_option maxHeartbeats 76000 in -- one executor run over the epilogue, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 161 to the return**: the saves restored, `BusLayoutPost`. -/
theorem epilogue {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {P : Word} {bP : List Hole} {T : Word}
    {bT : List Hole} {R : Reg → Word} {M : MachineState}
    (hC : C161 env live τ top ret regs m fl bl P bP T bT R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 322, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hk := F.hk
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨hR, hMO, hBP, hBT, hPl, hTA, hRes⟩ := hC
  obtain ⟨⟨g, hA, hτ⟩, hFr, hSv, hSt, hW, hcd⟩ := hMO
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hlim96 : 96 ≤ top.toNat := by omega
  rv_introT hR
  rv_symTH hp with [hL]
  -- the saves restored
  · rw [Tactic.rf_get_x1]
    exact (Framework.mem0_read hlim96).1
  · obtain ⟨-, r8, r9, r18, r19, r20, r21, r22, r23, r24, r25, r26⟩ := Framework.mem0_read (m := m) (ret := ret)
      (regs := regs) hlim96
    exact ⟨rfl, by rw [Tactic.rf_get_x8, r8], by rw [Tactic.rf_get_x9, r9], by rw [Tactic.rf_get_x18, r18],
      by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x21, r21],
      by rw [Tactic.rf_get_x22, r22], by rw [Tactic.rf_get_x23, r23], by rw [Tactic.rf_get_x24, r24],
      by rw [Tactic.rf_get_x25, r25], by rw [Tactic.rf_get_x26, r26], by rw [Tactic.rf_get_x27]⟩
  -- the frame
  · exact hFr
  -- the post
  · obtain ⟨h0, h8, h16, h24, h32, h40, h48⟩ := hRes
    have hPend : P.toNat + 16 * (fl.length + bl.length) < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos (fl.length + bl.length) with h0 | h0
      · rw [h0]; have := P.isLt; omega
      · obtain ⟨bp, -, -, -, h3, -, -, h5, -⟩ := hBP.one (by omega); omega
    have hTend : T.toNat + 16 * bl.length < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos bl.length with h0 | h0
      · rw [h0]; have := T.isLt; omega
      · obtain ⟨bt, -, -, -, h3, -, -, h5, -⟩ := hBT.one (by omega); omega
    have hlen := pls_length fl bl
    refine ⟨g, bP ++ bT ++ live, Rv64mc.ProofF.BytecodeNew.AllocAt.perm hA (List.perm_append_comm.append_right live),
      ⟨fun b hb _ => by simp [hb], fun b hb hbl => ?_⟩, bP, bT, rfl, fun b hb => ?_,
      ⟨fl.length + bl.length, P, bP, List.replicate fl.length [], ?_, ?_, ?_, ?_, by omega, ?_, hBP.1, ?_,
        fun u hu hu' => ?_, by simp⟩,
      ⟨bl.length, T, bT, List.replicate bl.length [], ?_, ?_, ?_, ?_, by omega, ?_, hBT.1, ?_,
        fun u hu hu' => ?_, by simp⟩, ?_, ?_, ?_, ?_⟩
    · have := hA.1.2.2.1.stop_le_hi (b := b) (by simp at hb ⊢; tauto)
      omega
    · rcases List.mem_append.1 hb with hb | hb
      · exact (hBP.2 b hb).1
      · exact fun h => (hBT.2 b hb).1 (by simp [h])
    all_goals simp only [GenF.Layouts.BusLayout.framework, GenF.Layouts.BusLayout.tables,
      GenF.Layouts.BusLayout.depth, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
      GenF.Layouts.Placement.byteSize, busLayoutRust_framework, busLayoutRust_tables, busLayoutRust_depth,
      BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
    · exact h0
    · exact h8
    · rw [List.length_take, hlen, Nat.min_eq_left (by omega)]; exact h16
    · rw [List.length_take]; omega
    · omega
    · rw [List.length_replicate, List.length_take, hlen]; omega
    · have hu2 := hu
      rw [busLayoutRust_framework, List.length_take, hlen] at hu2
      refine ⟨?_, by simp⟩
      rw [List.getElem_take]
      exact hPl u (by omega) (by omega)
    · exact h24
    · exact h32
    · rw [List.length_drop, hlen, Nat.add_sub_cancel_left]; exact h40
    · rw [List.length_drop]; omega
    · omega
    · rw [List.length_replicate, List.length_drop, hlen]; omega
    · have hu2 := hu
      rw [busLayoutRust_tables, List.length_drop, hlen] at hu2
      refine ⟨?_, by simp⟩
      rw [List.getElem_drop]
      exact hTA u (by omega) (by omega)
    · simp only [Model.stackOffsetsRust, Model.log2CeilRust]; omega
    · exact h48
    · exact h0
    · exact h24

end Rv64mc.ProofF.Bus.BusLayout
