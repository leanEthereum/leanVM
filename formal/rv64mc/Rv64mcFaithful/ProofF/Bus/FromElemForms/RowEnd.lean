/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.RowEnd

  **`from_elem::<Vec<Form>>`'s row end and outer loop** (wave B2): labels 57 to 67 or 247, row `r`'s header
  `{k, C, k}` written at `B + 24 r`; then the outer loop (labels 67 to 67 or 247) by `Total.loop` on the rows left.

  ## Main results

  * `rowEnd`: from `C57 r C` to `C67 (r + 1)` or `C247`.
  * `rows`: from `C67 r` to `C247`.
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Outer
import Rv64mcFaithful.ProofF.Bus.FromElemForms.Inner

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

set_option maxHeartbeats 260000 in -- one executor run over the row's header, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 57 to 67 or 247.** -/
theorem rowEnd {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {B : Word} {cs : List Nat} {r C : Nat}
    {R : Reg → Word} {M : MachineState} (hC : C57 env live τ top ret regs m fs.length B cs r C R M)
    (h67 : ∀ R M, C67 env live τ top ret regs m fs.length B (cs ++ [C]) (r + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩)
    (h247 : ∀ R M, C247 env live τ top ret regs m fs.length B (cs ++ [C]) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨hR, hk0, hr, hcs, hS, h440, h448, h464, hMm, hRows, hFe⟩ := hC
  have hWS := hMm.2.2.2.2.1
  have hlay := env.layout
  have hsl := env.stackLimit.isLt
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hk24⟩ := F.pre
  simp only [GenF.Layouts.Form.byteSize] at hk24
  -- the rows' buffer
  have hBl : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∈ (cblk fs.length C ::
      (cs.map (cblk fs.length)).reverse) ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hnd := List.nodup_append.1 hMm.nodup
  have hBn : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live := (List.nodup_cons.1 hnd.2.1).1
  have hl : ∀ b ∈ live, b ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse) ++
      ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live := fun b hb =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  obtain ⟨hB1, hB2, hB3⟩ := hMm.blk8 hBl
  dsimp only at hB1 hB2 hB3
  have hBa := le_alignSize (24 * (regs .x12).toNat)
  have h24 : 24 * (r + 1) < 24 * (regs .x12).toNat := by omega
  have eB : ∀ o, o < 24 → (B + BitVec.ofNat 64 (24 * r) + BitVec.ofNat 64 o).toNat = B.toNat + 24 * r + o :=
    fun o ho => by rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
  have eB0 : (B + BitVec.ofNat 64 (24 * r)).toNat = B.toNat + 24 * r := toNat_add_lt (by omega)
  have eB8 := eB 8 (by omega)
  have eB16 := eB 16 (by omega)
  have eS : ∀ (c : Word) (j : Nat), c.toNat + j = 2 ^ 64 → j ≤ 240 → (top + c).toNat = top.toNat - j :=
    fun c j hc h => toNat_neg hc (by omega)
  have n1 : top + 18446744073709551464#64 ≠ B + BitVec.ofNat 64 (24 * r) :=
    Tactic.ne_of_toNat (by rw [eS _ 152 rfl (by omega), eB0]; omega)
  have n2 : top + 18446744073709551416#64 ≠ B + BitVec.ofNat 64 (24 * r) :=
    Tactic.ne_of_toNat (by rw [eS _ 200 rfl (by omega), eB0]; omega)
  have n3 : top + 18446744073709551440#64 ≠ B + BitVec.ofNat 64 (24 * r) :=
    Tactic.ne_of_toNat (by rw [eS _ 176 rfl (by omega), eB0]; omega)
  have n4 : top + 18446744073709551416#64 ≠ B + BitVec.ofNat 64 (24 * r) + 8#64 :=
    Tactic.ne_of_toNat (by rw [eS _ 200 rfl (by omega), eB8]; omega)
  have n5 : top + 18446744073709551440#64 ≠ B + BitVec.ofNat 64 (24 * r) + 8#64 :=
    Tactic.ne_of_toNat (by rw [eS _ 176 rfl (by omega), eB8]; omega)
  have n6 : top + 18446744073709551416#64 ≠ B + BitVec.ofNat 64 (24 * r) + 16#64 :=
    Tactic.ne_of_toNat (by rw [eS _ 200 rfl (by omega), eB16]; omega)
  have n7 : top + 18446744073709551440#64 ≠ B + BitVec.ofNat 64 (24 * r) + 16#64 :=
    Tactic.ne_of_toNat (by rw [eS _ 176 rfl (by omega), eB16]; omega)
  -- the memory after the row's header
  have hm4 : ∀ y : Word, (y.toNat < B.toNat + 24 * r ∨ B.toNat + 24 * r + 24 ≤ y.toNat) →
      (((M.setMem (B + BitVec.ofNat 64 (24 * r)) (BitVec.ofNat 64 fs.length)).setMem
        (B + BitVec.ofNat 64 (24 * r) + 8#64) (BitVec.ofNat 64 C)).setMem
        (B + BitVec.ofNat 64 (24 * r) + 16#64) (BitVec.ofNat 64 fs.length)).getMem y = M.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0]; omega))]
  have kS : ∀ (c : Word) (j : Nat), c.toNat + j = 2 ^ 64 → 104 < j → j ≤ 240 →
      (((M.setMem (B + BitVec.ofNat 64 (24 * r)) (BitVec.ofNat 64 fs.length)).setMem
        (B + BitVec.ofNat 64 (24 * r) + 8#64) (BitVec.ofNat 64 C)).setMem
        (B + BitVec.ofNat 64 (24 * r) + 16#64) (BitVec.ofNat 64 fs.length)).getMem (top + c) = M.getMem (top + c) :=
    fun c j hc h1 h2 => hm4 _ (.inr (by rw [eS c j hc h2]; omega))
  have bm : ∀ y : Word, B.toNat + 24 * r ≤ y.toNat → y.toNat < B.toNat + 24 * r + 24 →
      (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole).Mem y.toNat := fun y h1 h2 => by
    simp only [Hole.Mem, Hole.stop]; omega
  have hM4 := ((hMm.store hx2 (by omega) hl hBl hBn (v := BitVec.ofNat 64 fs.length)
    (bm _ (by rw [eB0]) (by rw [eB0]; omega))).store hx2 (by omega) hl hBl hBn (v := BitVec.ofNat 64 C)
    (bm _ (by rw [eB8]; omega) (by rw [eB8]; omega))).store hx2 (by omega) hl hBl hBn
    (v := BitVec.ofNat 64 fs.length) (bm _ (by rw [eB16]; omega) (by rw [eB16]; omega))
  have hmB : ∀ b ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse), ∀ y : Word, b.Mem y.toNat →
      (((M.setMem (B + BitVec.ofNat 64 (24 * r)) (BitVec.ofNat 64 fs.length)).setMem
        (B + BitVec.ofNat 64 (24 * r) + 8#64) (BitVec.ofNat 64 C)).setMem
        (B + BitVec.ofNat 64 (24 * r) + 16#64) (BitVec.ofNat 64 fs.length)).getMem y = M.getMem y :=
    fun b hb y hy => by
      have hbB := hnd.2.2 b hb _ (List.mem_cons_self ..)
      have hbl := List.mem_append_left (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live) hb
      rw [MachineState.getMem_setMem_ne (hMm.ne_of_blk hbl hBl hbB hy (bm _ (by rw [eB16]; omega)
          (by rw [eB16]; omega))),
        MachineState.getMem_setMem_ne (hMm.ne_of_blk hbl hBl hbB hy (bm _ (by rw [eB8]; omega)
          (by rw [eB8]; omega))),
        MachineState.getMem_setMem_ne (hMm.ne_of_blk hbl hBl hbB hy (bm _ (by rw [eB0]) (by rw [eB0]; omega)))]
  have hblo : ∀ b ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse), b.addr + b.size < 2 ^ 64 :=
    fun b hb => by have := hMm.blk (List.mem_append_left _ hb); omega
  have hCa := le_alignSize (24 * fs.length)
  have hCo := hblo _ (List.mem_cons_self ..)
  simp only [GenF.Layouts.Form.byteSize] at hCo
  have cm : ∀ j < r, cblk fs.length (cs.getD j 0) ∈ (cs.map (cblk fs.length)).reverse := fun j hj => by
    have := cblk_mem (k := fs.length) (X := []) (by omega : j < cs.length); rwa [List.append_nil] at this
  have hRk := hRows.keep' (M' := ((M.setMem (B + BitVec.ofNat 64 (24 * r)) (BitVec.ofNat 64 fs.length)).setMem
      (B + BitVec.ofNat 64 (24 * r) + 8#64) (BitVec.ofNat 64 C)).setMem
      (B + BitVec.ofNat 64 (24 * r) + 16#64) (BitVec.ofNat 64 fs.length)) (by omega)
    (fun y h1 h2 => hm4 y (.inl h2))
    (fun hk j hj => by
      have := hblo _ (List.mem_cons_of_mem _ (cm j hj))
      simp only [GenF.Layouts.Form.byteSize] at this; omega)
    (fun hk j hj => hmB _ (List.mem_cons_of_mem _ (cm j hj)))
  have a8 : B + BitVec.ofNat 64 (24 * r) + 8#64 = B + BitVec.ofNat 64 (24 * r + 8) := BusLayout.addC (by omega) rfl
  have a16 : B + BitVec.ofNat 64 (24 * r) + 16#64 = B + BitVec.ofNat 64 (24 * r + 16) :=
    BusLayout.addC (by omega) rfl
  have hR4 : RowsAt (((M.setMem (B + BitVec.ofNat 64 (24 * r)) (BitVec.ofNat 64 fs.length)).setMem
      (B + BitVec.ofNat 64 (24 * r) + 8#64) (BitVec.ofNat 64 C)).setMem
      (B + BitVec.ofNat 64 (24 * r) + 16#64) (BitVec.ofNat 64 fs.length)) B fs.length (cs ++ [C]) (r + 1) := by
    intro j hj
    by_cases hjr : j < r
    · have := hRk j hjr
      rwa [show (cs ++ [C]).getD j 0 = cs.getD j 0 by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hcs ▸ hjr : j < cs.length)]]
    · obtain rfl : j = r := by omega
      have eg : (cs ++ [C]).getD j 0 = C := by simp [List.getD_eq_getElem?_getD, ← hcs]
      rw [eg]
      refine ⟨?_, ?_, ?_, fun t ht => (hFe t ht).keep ht (by omega) fun y hy => hmB _ (List.mem_cons_self ..) y hy⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0, eB16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB0, eB8]; omega)), MachineState.getMem_setMem_eq]
      · rw [ite_eq_right_iff.2 (fun h => absurd h hk0), ← a8,
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eB8, eB16]; omega)),
          MachineState.getMem_setMem_eq]
      · rw [← a16, MachineState.getMem_setMem_eq]
  have hS4 := hS.keep kS
  rv_introT hR
  rv_symTH hp stop [134, 494] with [hL] using []
  all_goals simp only [h448, n1, n2, n3, n4, n5, n6, n7, ne_eq, not_false_eq_true,
    hS.2.1, h464, hS.2.2.1, h440] at *
  -- the last row next
  · have hn : (regs .x12).toNat = r + 2 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
    have hP : fromElemFormsP (regs .x12).toNat fs.length =
        alignSize (24 * (regs .x12).toNat) + (r + 1) * alignSize (24 * fs.length) := by
      simp only [fromElemFormsP, hk0, ite_false, GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize,
        show (regs .x12).toNat ≠ 0 by omega, show (regs .x12).toNat - 1 = r + 1 by omega]
    refine h247 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x9 .., ?_⟩, by omega, by simp [hk0, hcs]; omega, hS4.1,
      ?_, ?_⟩
    · rw [Tactic.rf_get_x13]; exact BusLayout.addC (by omega) (by omega)
    · rw [hP]
      simpa only [rowsB, hk0, ite_false, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, Nat.add_assoc] using hM4
    · rw [show (regs .x12).toNat - 1 = r + 1 by omega]; exact hR4
  -- the next row
  · have hn : (regs .x12).toNat ≠ r + 2 := fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h]))
    refine h67 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x8 .., ?_, Tactic.rf_get_x18 .., Tactic.rf_get_x26 ..⟩,
      by omega, hk0, by simp [hcs], hS4, ?_, hR4⟩
    · rw [Tactic.rf_get_x13]; exact BusLayout.addC (by omega) (by omega)
    · simpa only [List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.singleton_append] using hM4

/-- **Labels 67 to 247**, by `Total.loop` on the rows left. -/
theorem rows {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {B : Word}
    (h247 : ∀ cs R M, C247 env live τ top ret regs m fs.length B cs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩) :
    ∀ r cs R M, C67 env live τ top ret regs m fs.length B cs r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 134, ret, top⟩ :: rest, R, M⟩ := by
  intro r0 cs0 R0 M0 hC0
  refine Total.loop (I := rvIsa) (fun d R M => ∃ r cs, d = (regs .x12).toNat - r ∧
    C67 env live τ top ret regs m fs.length B cs r R M) (fun d R M hI ih => ?_) _ R0 M0 ⟨r0, cs0, rfl, hC0⟩
  obtain ⟨r, cs, rfl, hC⟩ := hI
  have hr := hC.2.1
  exact outer F hC fun C R M h => inner F (fun R M h' => rowEnd F h'
    (fun R M h'' => ih _ _ _ (by omega) ⟨r + 1, cs ++ [C], rfl, h''⟩) (h247 _)) 0 R M h

end Rv64mc.ProofF.Bus.FromElemForms
