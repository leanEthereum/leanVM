/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Loop2

  **`bus_layout`'s placements** (wave B2), labels 91 to 100: the loop writing `Placement { variables: sizes[t],
  index: offsets[t] }` at `P + 16 t`, by `Total.loop` on the placements left; then, the offsets' buffer being
  nonempty, to its free.

  ## Main results

  * `loop2`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Place

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

set_option maxHeartbeats 133000 in -- one executor run over one iteration, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The loop** (labels 91 to 100), by `Total.loop` on the placements left. -/
theorem loop2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {O : Word} {oc : Nat}
    {bO : List Hole} {P : Word} {bP : List Hole}
    (h100 : ∀ R M, C100 env live τ top ret regs m fl bl S bS O oc bO P bP R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, C91 env live τ top ret regs m fl bl S bS O oc bO P bP t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, -, -, -, ⟨-, -, hl3, -⟩, -, -, ⟨-, -, hb3⟩, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize] at hb
  intro t0 R0 M0 hC0
  refine Total.loop (I := rvIsa) (fun k R M => ∃ t, k = fl.length + bl.length - t ∧
      C91 env live τ top ret regs m fl bl S bS O oc bO P bP t R M)
    (fun k R M hI ih => ?_) _ R0 M0 ⟨t0, rfl, hC0⟩
  obtain ⟨t, rfl, hR, ht, hno, hoc, hMm, hBS, hBO, hBP, hSz, hOff, hPl⟩ := hI
  obtain ⟨bs, rfl, hbs1, -, hbs2, -, hbs4, hbs3, hbs5⟩ := hBS.one (by omega)
  obtain ⟨bo, rfl, hbo1, -, hbo2, -, hbo4, hbo3, hbo5⟩ := hBO.one (by omega)
  obtain ⟨bp, rfl, hbp1, -, hbp2, hbpl, hbp4, hbp3, hbp8⟩ := hBP.one (by omega)
  have hnd : (bp :: bo :: bs :: live).Nodup := hMm.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hpo, hps, -⟩, ⟨hos, -⟩, -⟩ := hnd
  have hWS := hMm.2.2.2.2.1
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hWS
  have hsl := env.stackLimit.isLt
  have hmP : bp ∈ [bp] ++ [bo] ++ [bs] ++ live := by simp
  have hmO : bo ∈ [bp] ++ [bo] ++ [bs] ++ live := by simp
  have hmS : bs ∈ [bp] ++ [bo] ++ [bs] ++ live := by simp
  have eS : (S + BitVec.ofNat 64 (8 * t)).toNat = S.toNat + 8 * t := toNat_add_lt (by omega)
  have eO : (O + BitVec.ofNat 64 (8 * t)).toNat = O.toNat + 8 * t := toNat_add_lt (by omega)
  have eP : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_lt (by omega)
  have eP8 : (P + BitVec.ofNat 64 (16 * t + 8)).toNat = P.toNat + (16 * t + 8) := toNat_add_lt (by omega)
  have ea : P + BitVec.ofNat 64 (16 * t + 8) + 18446744073709551608#64 = P + BitVec.ofNat 64 (16 * t) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, eP8, eP]; simp only [BitVec.toNat_ofNat]; omega
  have hmS' : bs.Mem (S + BitVec.ofNat 64 (8 * t)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hmO' : bo.Mem (O + BitVec.ofNat 64 (8 * t)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hmP0 : bp.Mem (P + BitVec.ofNat 64 (16 * t)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hmP8 : bp.Mem (P + BitVec.ofNat 64 (16 * t + 8)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hst : t < (sizes fl bl).length := by rw [sizes_length]; omega
  have hot : t < (Model.stackOffsetsRust (sizes fl bl)).1.length := by
    rw [Model.stackOffsetsRust_length, sizes_length]; omega
  have hvS : M.getMem (S + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (sizes fl bl)[t] := hSz t (by omega) hst
  have hvO : M.getMem (O + BitVec.ofNat 64 (8 * t)) = (Model.stackOffsetsRust (sizes fl bl)).1[t] := hOff t hot
  -- the memory after the two stores
  have hz : ∀ u c, u ≤ t → c ≤ 8 →
      P + BitVec.ofNat 64 (16 * u) + BitVec.ofNat 64 c = P + BitVec.ofNat 64 (16 * u + c) :=
    fun u c hu hc => addC (by omega) rfl
  have hM1 := hMm.store (v := M.getMem (S + BitVec.ofNat 64 (8 * t))) hx2 (by omega)
    (fun c hc => by simp [hc]) hmP hbpl hmP0
  have hM2 := hM1.store (v := M.getMem (O + BitVec.ofNat 64 (8 * t))) hx2 (by omega)
    (fun c hc => by simp [hc]) hmP hbpl hmP8
  have ne0 : ∀ y : Word, y ≠ P + BitVec.ofNat 64 (16 * t) → y ≠ P + BitVec.ofNat 64 (16 * t + 8) →
      ((M.setMem (P + BitVec.ofNat 64 (16 * t)) (M.getMem (S + BitVec.ofNat 64 (8 * t)))).setMem
        (P + BitVec.ofNat 64 (16 * t + 8)) (M.getMem (O + BitVec.ofNat 64 (8 * t)))).getMem y = M.getMem y :=
    fun y h0 h8 => by rw [MachineState.getMem_setMem_ne h8, MachineState.getMem_setMem_ne h0]
  have hSz2 : SzAt ((M.setMem (P + BitVec.ofNat 64 (16 * t)) (M.getMem (S + BitVec.ofNat 64 (8 * t)))).setMem
      (P + BitVec.ofNat 64 (16 * t + 8)) (M.getMem (O + BitVec.ofNat 64 (8 * t)))) S fl bl
      (fl.length + bl.length) := fun u hu hu' => by
    have e : (S + BitVec.ofNat 64 (8 * u)).toNat = S.toNat + 8 * u := toNat_add_lt (by omega)
    have hm : bs.Mem (S + BitVec.ofNat 64 (8 * u)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
    rw [ne0 _ (hMm.ne_of_blk hmS hmP (Ne.symm hps) hm hmP0) (hMm.ne_of_blk hmS hmP (Ne.symm hps) hm hmP8)]
    exact hSz u hu hu'
  have hOff2 : OffAt ((M.setMem (P + BitVec.ofNat 64 (16 * t)) (M.getMem (S + BitVec.ofNat 64 (8 * t)))).setMem
      (P + BitVec.ofNat 64 (16 * t + 8)) (M.getMem (O + BitVec.ofNat 64 (8 * t)))) O fl bl := fun u hu => by
    have hu' : u < fl.length + bl.length := by rw [Model.stackOffsetsRust_length, sizes_length] at hu; exact hu
    have e : (O + BitVec.ofNat 64 (8 * u)).toNat = O.toNat + 8 * u := toNat_add_lt (by omega)
    have hm : bo.Mem (O + BitVec.ofNat 64 (8 * u)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
    rw [ne0 _ (hMm.ne_of_blk hmO hmP (Ne.symm hpo) hm hmP0) (hMm.ne_of_blk hmO hmP (Ne.symm hpo) hm hmP8)]
    exact hOff u hu
  have hPl2 : PlAt ((M.setMem (P + BitVec.ofNat 64 (16 * t)) (M.getMem (S + BitVec.ofNat 64 (8 * t)))).setMem
      (P + BitVec.ofNat 64 (16 * t + 8)) (M.getMem (O + BitVec.ofNat 64 (8 * t)))) P fl bl (t + 1) :=
    fun u hu hu' => by
    have hP0 := hz u 0 (by omega) (by omega)
    have hP8 := hz u 8 (by omega) (by omega)
    simp only [PlacementAtH, GenF.Layouts.Placement.variables, GenF.Layouts.Placement.index, hP0, hP8,
      Nat.add_zero]
    rcases Nat.lt_or_ge u t with h | h
    · have := hPl u h hu'
      simp only [PlacementAtH, GenF.Layouts.Placement.variables, GenF.Layouts.Placement.index, hP0, hP8,
        Nat.add_zero] at this
      rw [ne0 _ (off_ne (by omega) (by omega) (by omega)) (off_ne (by omega) (by omega) (by omega)),
        ne0 _ (off_ne (by omega) (by omega) (by omega)) (off_ne (by omega) (by omega) (by omega))]
      exact this
    · obtain rfl : u = t := by omega
      rw [pls_get]
      refine ⟨sizes_lt (fun k h => (hl3 k h).1) (fun k h => (hb3 k h).1) _ _, ?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (off_ne (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq,
          hvS]
      · rw [MachineState.getMem_setMem_eq, hvO]
  have ex : P + BitVec.ofNat 64 (16 * t + 8) + 16#64 = P + BitVec.ofNat 64 (16 * (t + 1) + 8) :=
    addC (by omega) (by omega)
  have ex11 : S + BitVec.ofNat 64 (8 * t) + 8#64 = S + BitVec.ofNat 64 (8 * (t + 1)) := addC (by omega) (by omega)
  have ex12 : O + BitVec.ofNat 64 (8 * t) + 8#64 = O + BitVec.ofNat 64 (8 * (t + 1)) := addC (by omega) (by omega)
  rv_introT hR
  rv_symTH hp stop [200, 222] with [hL] using []
  all_goals try rw [ea]
  all_goals try (exact hWS.heap (by rw [eS]; omega) (by rw [eS]; omega))
  all_goals try (exact hWS.heap (by rw [eO]; omega) (by rw [eO]; omega))
  all_goals try (exact hWS.heap (by rw [eP]; omega) (by rw [eP]; omega))
  all_goals try (exact hWS.heap (by rw [eP8]; omega) (by rw [eP8]; omega))
  all_goals try (exact hWS.noCodeAt (hWS.heap (by rw [eP]; omega) (by rw [eP]; omega)) (by omega))
  have hW8 := hWS.heap (a := P + BitVec.ofNat 64 (16 * t + 8)) (w := 8) (by rw [eP8]; omega) (by rw [eP8]; omega)
  all_goals try (exact (hWS.after MachineState.code_setMem).noCodeAt hW8 (by omega))
  -- the next placement
  · rw [ex] at hc
    have ht1 : t + 1 < fl.length + bl.length := by
      rcases Nat.lt_or_ge (t + 1) (fl.length + bl.length) with h | h
      · exact h
      · exact absurd (by rw [show t + 1 = fl.length + bl.length by omega]) hc
    refine ih _ _ _ (show fl.length + bl.length - (t + 1) < fl.length + bl.length - t by omega) ⟨t + 1, rfl,
      ⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 ..,
        Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., Tactic.rf_get_x25 ..,
        (Tactic.rf_get_x10 ..).trans ex, (Tactic.rf_get_x11 ..).trans ex11, (Tactic.rf_get_x12 ..).trans ex12,
        Tactic.rf_get_x21 .., Tactic.rf_get_x27 ..⟩, ht1, hno, hoc, hM2, hBS, hBO, hBP, hSz2, hOff2, hPl2⟩
  -- an empty offsets' buffer: impossible
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoc] at this
    simp at this; omega
  -- the last placement
  · rw [ex] at hc_1
    have ht1 : t + 1 = fl.length + bl.length := by have := off_eq (by omega) (by omega) hc_1; omega
    refine h100 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 ..,
      Tactic.rf_get_x19 .., Tactic.rf_get_x20 .., Tactic.rf_get_x22 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 ..,
      Tactic.rf_get_x25 .., Tactic.rf_get_x27 ..⟩, by omega, hoc, hM2, hBS, hBO, hBP, ?_⟩
    rw [← ht1]; exact hPl2

end Rv64mc.ProofF.Bus.BusLayout
