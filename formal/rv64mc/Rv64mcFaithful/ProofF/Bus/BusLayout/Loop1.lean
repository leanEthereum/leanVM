/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Loop1

  **`bus_layout`'s blocks' sizes** (wave B2), labels 42 to 55: with no block straight to `stack_offsets`; else the
  loop (labels 49 to 53) copying each block's `log_rows` (`BlocksLogRowsAt`, kept by the call: `KeptH`) after the
  framework's sizes in `S`, by `Total.loop` on the blocks left.

  ## Main results

  * `loop1`: the loop, from its head (`C49`) to `C55`.
  * `blocks`: from `C42` to the loop's head or `C55`.
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Copy

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **Two offsets added.** -/
theorem addC {S : Word} {a c d : Nat} (h : S.toNat + a + c < 2 ^ 64) (hd : a + c = d) :
    S + BitVec.ofNat 64 a + BitVec.ofNat 64 c = S + BitVec.ofNat 64 d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_add_lt (by omega), toNat_add_lt (by omega)]
  simp only [BitVec.toNat_ofNat]; omega

/-- **Equal offsets into a buffer** have equal numbers. -/
theorem off_eq {S : Word} {a b : Nat} (ha : S.toNat + a < 2 ^ 64) (hb : S.toNat + b < 2 ^ 64)
    (h : S + BitVec.ofNat 64 a = S + BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_add_lt ha, toNat_add_lt hb, Nat.add_left_cancel_iff] at this

/-- **Offsets into a buffer are distinct** where their numbers are. -/
theorem off_ne {S : Word} {a b : Nat} (ha : S.toNat + a < 2 ^ 64) (hb : S.toNat + b < 2 ^ 64) (h : a ≠ b) :
    S + BitVec.ofNat 64 a ≠ S + BitVec.ofNat 64 b := fun he => h (off_eq ha hb he)

set_option maxHeartbeats 60000 in -- one executor run over one iteration, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The loop** (labels 49 to 55), by `Total.loop` on the blocks left. -/
theorem loop1 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole}
    (h55 : ∀ R M, C55 env live τ top ret regs m fl bl S bS R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, C49 env live τ top ret regs m fl bl S bS j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hx2 := F.x2
  obtain ⟨-, -, -, -, -, -, -, ⟨hb1, hb2, hb3⟩, hK2, hRd, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize, GenF.Layouts.BusBlock.byteSize,
    GenF.Layouts.BusBlock.log_rows] at hb hb1 hb3 hK2 hRd
  intro j0 R0 M0 hC0
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = bl.length - j ∧ C49 env live τ top ret regs m fl bl S bS j R M)
    (fun k R M hI ih => ?_) _ R0 M0 ⟨j0, rfl, hC0⟩
  obtain ⟨j, rfl, hR, hj, hMm, hB, hSz⟩ := hI
  obtain ⟨b, rfl, hbS, hbz, hbn, hbl, hblo, hbhi, hS8⟩ := hB.one (by omega)
  have hbl0 : bl ≠ [] := by rintro rfl; simp at hj
  have hal := hb2.resolve_left hbl0
  obtain ⟨hrw, hrs⟩ := (hRd.resolve_left hbl0).resolve_left (by have := List.length_pos_of_ne_nil hbl0; omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hMm.2.2.2.2.1.winFacts
  have hlim := F.lim
  have hWS := hMm.2.2.2.2.1
  have ey : (regs .x13 + BitVec.ofNat 64 (24 + 48 * j)).toNat = (regs .x13).toNat + (24 + 48 * j) :=
    toNat_add_lt (by omega)
  have es : (S + BitVec.ofNat 64 (8 * (fl.length + j))).toNat = S.toNat + 8 * (fl.length + j) :=
    toNat_add_lt (by omega)
  have e1 : BitVec.ofNat 64 ((regs .x13).toNat / 8 * 8) = regs .x13 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
  rw [e1, inWindow_iff] at hrw
  have hv : M.getMem (regs .x13 + BitVec.ofNat 64 (24 + 48 * j)) = BitVec.ofNat 64 bl[j].logRows := by
    rw [hMm.2.1 _ (kept_notW hK2 (by rw [ey]; omega) (by rw [ey]; omega)), show 24 + 48 * j = 48 * j + 24 by omega]
    exact (hb3 j hj).2
  have hm : b.Mem (S + BitVec.ofNat 64 (8 * (fl.length + j))).toNat := by
    simp only [Hole.Mem, Hole.stop]; rw [es]; omega
  have hMm' := fun v => hMm.store (v := v) hx2 (by omega) (fun c hc => List.mem_cons_of_mem _ hc)
    (List.mem_cons_self ..) hbl hm
  have hSz' : SzAt (M.setMem (S + BitVec.ofNat 64 (8 * (fl.length + j))) (BitVec.ofNat 64 bl[j].logRows)) S fl bl
      (fl.length + (j + 1)) := fun t ht ht' => by
    by_cases he : t = fl.length + j
    · subst he; rw [MachineState.getMem_setMem_eq, sizes_get_bl hj]
    · rw [MachineState.getMem_setMem_ne (off_ne (by omega) (by omega) (by omega))]
      exact hSz t (by omega) ht'
  have ex : S + BitVec.ofNat 64 (8 * (fl.length + j)) + 8#64 = S + BitVec.ofNat 64 (8 * (fl.length + (j + 1))) :=
    addC (by omega) (by omega)
  have ez : regs .x13 + BitVec.ofNat 64 (24 + 48 * j) + 48#64 = regs .x13 + BitVec.ofNat 64 (24 + 48 * (j + 1)) :=
    addC (by omega) (by omega)
  rv_introT hR
  rv_symTH hp stop [110] with [hL] using []
  all_goals try (exact hWS.heap (by rw [es]; omega) (by rw [es]; omega))
  all_goals try (exact hWS.noCodeAt (hWS.heap (by rw [es]; omega) (by rw [es]; omega)) (by omega))
  -- the next block
  · rw [ex] at hc
    have hj1 : j + 1 < bl.length := by
      rcases Nat.lt_or_ge (j + 1) bl.length with h | h
      · exact h
      · exact absurd (by rw [show j + 1 = bl.length by omega]) hc
    refine ih _ _ _ (show bl.length - (j + 1) < bl.length - j by omega) ⟨j + 1, rfl, ⟨Tactic.rf_get_x2 ..,
      Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 ..,
      (Tactic.rf_get_x10 ..).trans ex, Tactic.rf_get_x11 .., (Tactic.rf_get_x20 ..).trans ez, Tactic.rf_get_x27 ..⟩,
      hj1, ?_, hB, ?_⟩
    · rw [hv]; exact hMm' _
    · rw [hv]; exact hSz'
  -- the last block
  · rw [ex] at hc
    have hj1 : j + 1 = bl.length := by have := off_eq (by omega) (by omega) hc; omega
    refine h55 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x23 .., Tactic.rf_get_x27 ..⟩, ?_, hB, ?_⟩
    · rw [hv]; exact hMm' _
    · rw [hv, ← hj1]; exact hSz'

set_option maxHeartbeats 5000 in -- one executor run over the loop's entry, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 42 to 49 or 55**: to the loop's head, or with no block to `stack_offsets`. -/
theorem blocks {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {R : Reg → Word}
    {M : MachineState} (hC : C42 env live τ top ret regs m fl bl S bS R M)
    (h55 : ∀ R M, C55 env live τ top ret regs m fl bl S bS R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 110, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  obtain ⟨-, -, -, -, ⟨h12, -⟩, -, h14, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  obtain ⟨hR, hMm, hB, hSz⟩ := hC
  have e0 : ∀ x, x < 2 ^ 64 → BitVec.ofNat 64 x = 0#64 → x = 0 := fun x hx h => by
    have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  unfold R42 at hR
  rv_introT hR
  rv_symTH hp stop [110] with [hL] using []
  -- no block
  · have hnb : bl.length = 0 := e0 _ (by omega) (by rw [← h14]; exact hc)
    refine h55 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      ?_, Tactic.rf_get_x23 .., Tactic.rf_get_x27 ..⟩, hMm, hB, by rw [hnb]; exact hSz⟩
    rw [Tactic.rf_get_x19, h12, hnb]; rfl
  -- a block: to the loop
  · have hnb : bl.length ≠ 0 := fun h => hc (by rw [h14, h])
    refine loop1 F h55 0 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., ?_, ?_, ?_, Tactic.rf_get_x27 ..⟩, by omega, hMm, hB, hSz⟩
    · rw [Tactic.rf_get_x10]; rfl
    · rw [Tactic.rf_get_x11]; congr 1
      apply BitVec.eq_of_toNat_eq
      rw [h14, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      simp only [BitVec.toNat_ofNat]; omega
    · rw [Tactic.rf_get_x20]

end Rv64mc.ProofF.Bus.BusLayout
