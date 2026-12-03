/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Copy

  **`bus_layout`'s framework copy** (wave B2), labels 37 to 42: `memcpy(S, framework_log_rows, 8 k)` (`MemcpyGH`),
  the `k` framework sizes read through the call (`KeptH`) and copied into the sizes' buffer.

  ## Main results

  * `BlkOk.one`: a nonempty buffer's one block.
  * `copy`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Cuts

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **A nonempty buffer's one block**: at `ptr`, new, inside the heap, at least `n` bytes. -/
theorem BlkOk.one {env : EnvH} {live : List Hole} {ptr : Word} {n : Nat} {bs : List Hole}
    (h : BlkOk env live ptr n bs) (hn : 0 < n) :
    ∃ b, bs = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize n ∧ n ≤ b.size ∧ b ∉ live ∧
      env.alloc.bottom ≤ ptr.toNat ∧ ptr.toNat + b.size ≤ env.alloc.top ∧ ptr.toNat % 8 = 0 := by
  obtain ⟨h1 | ⟨-, b, rfl, ha, hs⟩, h2⟩ := h
  · omega
  obtain ⟨hl, hlo, hhi, hal⟩ := h2 b (List.mem_singleton_self _)
  have := Rv64mc.ProofF.Layout.le_alignSize' n
  exact ⟨b, rfl, ha, hs, by omega, hl, by omega, by omega, by omega⟩

set_option maxHeartbeats 36000 in -- one executor run over the copy, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 37 to 42**: the framework's sizes copied into `S`. -/
theorem copy {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {R : Reg → Word}
    {M : MachineState} (hC : C37 env live τ top ret regs m fl bl S bS R M)
    (h42 : ∀ S bS R M, C42 env live τ top ret regs m fl bl S bS R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hx2 := F.x2
  obtain ⟨-, -, -, -, ⟨-, hl2, hl3, hl4⟩, hK1, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨nM, hM, hnM⟩ := F.hM
  obtain ⟨hR, hk0, hMm, hB⟩ := hC
  obtain ⟨b, rfl, hbS, hbz, hbn, hbl, hblo, hbhi, hS8⟩ := hB.one (by omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hMm.2.2.2.2.1.winFacts
  obtain ⟨hfa, hfw, hfs⟩ := hl4.resolve_left (by rintro rfl; simp at hk0)
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at hl2 hfw hfs hK1 hl3
  rw [inWindow_iff] at hfw
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e8k : (BitVec.ofNat 64 (8 * fl.length)).toNat = 8 * fl.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hapart := apart_of_kept hK1 (b := b) (by omega) (by omega)
    (fun c hc => disj_head hMm.1.choose_spec.1.1.2.2.1 hc) (s := 8 * fl.length) (by omega) (by omega) (by omega)
  have hSt := hMm.2.2.2.1
  have hW' := hMm.2.2.2.2.1.callee (top' := top + 18446744073709551488#64) (by rw [e128]; omega)
  unfold R42 at hR
  rv_introT hR
  rv_symTH hp stop [84] with [hL, hnM, hstk] using [hM]
  -- `memcpy`'s source
  · right
    have e1 : BitVec.ofNat 64 ((regs .x11).toNat / 8 * 8) = regs .x11 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
    rw [e1, inWindow_iff]
    refine ⟨by omega, ?_⟩
    rcases hfs with h | h
    · left; omega
    · right; rw [e128]; rw [hx2] at h; omega
  · rw [e8k]; right; right; omega
  -- the return
  · have hMm' := Mm.write hMm hx2 (by omega) (fun c hc => List.mem_append_right _ hc) (fun y hy => by
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [e128] at h2; exact .inl ⟨h1, by omega⟩
      · rw [e8k] at h2
        exact .inr ⟨b, List.mem_cons_self .., hbl, by simp only [Hole.Mem, Hole.stop]; omega⟩)
      hret1_14 hret1_15 hret1_18
    refine h42 S [b] _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x21 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
      Tactic.rf_get_x27 ..⟩, hMm', hB, fun t ht ht' => ?_⟩
    rw [getMem_copy (n := 8 * fl.length) (k := t) hS8 hfa (by omega) (by omega) (by omega)
      (fun j hj => hret1_16 j (by rw [e8k]; exact hj))]
    have ey : (regs .x11 + BitVec.ofNat 64 (8 * t)).toNat = (regs .x11).toNat + 8 * t := toNat_add_lt (by omega)
    rw [hMm.2.1 _ (kept_notW hK1 (by omega) (by omega)), (hl3 t ht).2, sizes_get_fl ht]

end Rv64mc.ProofF.Bus.BusLayout
