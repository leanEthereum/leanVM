/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Fill

  **`from_elem::<Vec<Form>>`'s empty rows** (wave B2), `k = 0`, labels 242 to 247: `n - 1` rows `{0, 8, 0}` (an empty
  `Vec<Form>`, `Vec::new()`), by `Total.loop` on the rows left.

  ## Main results

  * `fill`: from `C242 j` to `C247`.
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts
import Rv64mcFaithful.ProofF.Bus.BusLayout.Loop1

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

set_option maxHeartbeats 55000 in -- one executor run over one iteration, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 242 to 247**, by `Total.loop` on the rows left. -/
theorem fill {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {B : Word}
    (h247 : ∀ R M, C247 env live τ top ret regs m 0 B [] R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, C242 env live τ top ret regs m B j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 484, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  have hlay := env.layout
  have hsl := env.stackLimit.isLt
  intro j0 R0 M0 hC0
  refine Total.loop (I := rvIsa) (fun d R M => ∃ j, d = (regs .x12).toNat - j ∧
    C242 env live τ top ret regs m B j R M) (fun d R M hI ih => ?_) _ R0 M0 ⟨j0, rfl, hC0⟩
  obtain ⟨j, rfl, hR, hj, hS, hMm, hRows⟩ := hI
  have hWS := hMm.2.2.2.2.1
  have hBl : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∈
      (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) :: live := List.mem_cons_self ..
  have hBn : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live := (List.nodup_cons.1 hMm.nodup).1
  have hl : ∀ b ∈ live, b ∈ (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) :: live :=
    fun b hb => List.mem_cons_of_mem _ hb
  obtain ⟨hB1, hB2, hB3⟩ := hMm.blk8 hBl
  dsimp only at hB1 hB2 hB3
  have hBa := le_alignSize (24 * (regs .x12).toNat)
  have h24 : 24 * (j + 1) < 24 * (regs .x12).toNat := by omega
  have eB : ∀ o, o < 24 → (B + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o).toNat = B.toNat + 24 * j + o :=
    fun o ho => by rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
  have eB0 : (B + BitVec.ofNat 64 (24 * j)).toNat = B.toNat + 24 * j := toNat_add_lt (by omega)
  have eB8 := eB 8 (by omega)
  have eB16 := eB 16 (by omega)
  have hm5 : ∀ y : Word, (y.toNat < B.toNat + 24 * j ∨ B.toNat + 24 * j + 24 ≤ y.toNat) →
      (((M.setMem (B + BitVec.ofNat 64 (24 * j)) 0#64).setMem (B + BitVec.ofNat 64 (24 * j) + 8#64) 8#64).setMem
        (B + BitVec.ofNat 64 (24 * j) + 16#64) 0#64).getMem y = M.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0]; omega))]
  have eS : ∀ (c : Word) (d : Nat), c.toNat + d = 2 ^ 64 → d ≤ 240 → (top + c).toNat = top.toNat - d :=
    fun c d hc h => toNat_neg hc (by omega)
  have hS5 : Stk top regs B (((M.setMem (B + BitVec.ofNat 64 (24 * j)) 0#64).setMem
      (B + BitVec.ofNat 64 (24 * j) + 8#64) 8#64).setMem (B + BitVec.ofNat 64 (24 * j) + 16#64) 0#64) :=
    ⟨(hm5 _ (.inr (by rw [eS _ 232 rfl (by omega)]; omega))).trans hS.1,
      (hm5 _ (.inr (by rw [eS _ 224 rfl (by omega)]; omega))).trans hS.2.1,
      (hm5 _ (.inr (by rw [eS _ 216 rfl (by omega)]; omega))).trans hS.2.2⟩
  have bm : ∀ y : Word, B.toNat + 24 * j ≤ y.toNat → y.toNat < B.toNat + 24 * j + 24 →
      (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole).Mem y.toNat := fun y h1 h2 => by
    simp only [Hole.Mem, Hole.stop]; omega
  have hM5 := ((hMm.store hx2 (by omega) hl hBl hBn (v := 0#64) (bm _ (by rw [eB0]) (by rw [eB0]; omega))).store hx2
    (by omega) hl hBl hBn (v := 8#64) (bm _ (by rw [eB8]; omega) (by rw [eB8]; omega))).store hx2 (by omega) hl hBl
    hBn (v := 0#64) (bm _ (by rw [eB16]; omega) (by rw [eB16]; omega))
  have a8 : B + BitVec.ofNat 64 (24 * j) + 8#64 = B + BitVec.ofNat 64 (24 * j + 8) := BusLayout.addC (by omega) rfl
  have a16 : B + BitVec.ofNat 64 (24 * j) + 16#64 = B + BitVec.ofNat 64 (24 * j + 16) :=
    BusLayout.addC (by omega) rfl
  have hR5 : RowsAt (((M.setMem (B + BitVec.ofNat 64 (24 * j)) 0#64).setMem
      (B + BitVec.ofNat 64 (24 * j) + 8#64) 8#64).setMem (B + BitVec.ofNat 64 (24 * j) + 16#64) 0#64) B 0 []
      (j + 1) := by
    intro j' hj'
    by_cases hjr : j' < j
    · exact hRows.keep' (by omega) (fun y h1 h2 => hm5 y (.inl h2)) (fun h => absurd rfl h)
        (fun h => absurd rfl h) j' hjr
    · obtain rfl : j' = j := by omega
      refine ⟨?_, ?_, ?_, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0, eB16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0, eB8]; omega)), MachineState.getMem_setMem_eq]
      · rw [ite_eq_left_iff.2 (fun h => absurd rfl h), ← a8,
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB8, eB16]; omega)),
          MachineState.getMem_setMem_eq]
      · rw [← a16, MachineState.getMem_setMem_eq]
  have a24 : B + BitVec.ofNat 64 (24 * j) + 24#64 = B + BitVec.ofNat 64 (24 * (j + 1)) :=
    BusLayout.addC (by omega) (by omega)
  rv_introT hR
  rv_symTH hp stop [494] with [hL] using []
  -- the next row
  · rw [a24] at hc
    have hj2 : j + 1 + 1 < (regs .x12).toNat := by
      rcases Nat.lt_or_ge (j + 2) (regs .x12).toNat with h | h
      · exact h
      · exact absurd (by rw [show j + 1 = (regs .x12).toNat - 1 by omega]) hc
    exact ih _ _ _ (show (regs .x12).toNat - (j + 1) < (regs .x12).toNat - j by omega) ⟨j + 1, rfl,
      ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x9 .., (Tactic.rf_get_x13 ..).trans a24, Tactic.rf_get_x10 ..,
        Tactic.rf_get_x11 ..⟩, hj2, hS5, hM5, hR5⟩
  -- the last row next
  · rw [a24] at hc
    have hb : B.toNat + 24 * ((regs .x12).toNat - 1) < 2 ^ 64 := by omega
    have hj1' := BusLayout.off_eq (by omega) hb hc
    have hj1 : j + 1 = (regs .x12).toNat - 1 := by omega
    have hP : fromElemFormsP (regs .x12).toNat 0 = alignSize (24 * (regs .x12).toNat) := by
      simp [fromElemFormsP, show (regs .x12).toNat ≠ 0 by omega, GenF.Layouts.Vec.byteSize]
    refine h247 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x9 .., (Tactic.rf_get_x13 ..).trans (by rw [a24, hj1])⟩,
      by omega, by simp, hS5, ?_, by rw [← hj1]; exact hR5⟩
    rw [hP]; exact hM5

end Rv64mc.ProofF.Bus.FromElemForms
