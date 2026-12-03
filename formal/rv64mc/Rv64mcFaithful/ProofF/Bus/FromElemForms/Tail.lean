/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Tail

  **`from_elem::<Vec<Form>>`'s last row and return** (wave B2), labels 247 to the return: the element's header moved
  into the last row, the result's header `{n, B, n}` at `a0`, the restores; the contract's postcondition.

  ## Main results

  * `tail`: from `C247` to the return.
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Post

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

set_option maxHeartbeats 430000 in -- one executor run over the tail, then the frame and the post
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 247 to the return.** -/
theorem tail {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {k : Nat} {B : Word} {cs : List Nat}
    {R : Reg → Word} {M : MachineState} (hC : C247 env live τ top ret regs m k B cs R M) (hk : k = fs.length) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 494, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  have hK := F.hk
  have hlay := env.layout
  obtain ⟨-, -, h10a, h10b, h10c, h11a, h11b, h11c, hap, hfa, hnt, hn24, hk24⟩ := F.pre
  rw [hx2] at h10a h11a
  subst hk
  have hC' := hC
  obtain ⟨hR, hn, hcs, hS, hMm, hRows⟩ := hC
  have hWS := hMm.2.2.2.2.1
  have hsv := mem0_read (m := m) (top := top) (ret := ret) (regs := regs) (by omega)
  have sv : ∀ (c : Word) (d : Nat), c.toNat + d = 2 ^ 64 → 8 ≤ d → d ≤ 104 →
      M.getMem (top + c) = (mem0 m top ret regs).getMem (top + c) := fun c d hc h1 h2 =>
    hMm.2.2.1 _ (by rw [toNat_neg hc (by omega)]; omega) (by rw [toNat_neg hc (by omega)]; omega)
  have s1 := (sv _ 8 rfl (by omega) (by omega)).trans hsv.1
  have s8 := (sv _ 16 rfl (by omega) (by omega)).trans hsv.2.1
  have s9 := (sv _ 24 rfl (by omega) (by omega)).trans hsv.2.2.1
  have s18 := (sv _ 32 rfl (by omega) (by omega)).trans hsv.2.2.2.1
  have s19 := (sv _ 40 rfl (by omega) (by omega)).trans hsv.2.2.2.2.1
  have s20 := (sv _ 48 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.1
  have s21 := (sv _ 56 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.1
  have s22 := (sv _ 64 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.1
  have s23 := (sv _ 72 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.1
  have s24 := (sv _ 80 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.1
  have s25 := (sv _ 88 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.2.1
  have s26 := (sv _ 96 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.2.2.1
  have s27 := (sv _ 104 rfl (by omega) (by omega)).trans hsv.2.2.2.2.2.2.2.2.2.2.2.2
  have e0 : M.getMem (regs .x11) = m.getMem (regs .x11) := hMm.up hx2 (by omega) (by omega)
  have e8 : M.getMem (regs .x11 + 8#64) = m.getMem (regs .x11 + 8#64) :=
    hMm.up hx2 (by omega) (by rw [toNat_add_lt (by omega)]; omega)
  have e16 : M.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) :=
    hMm.up hx2 (by omega) (by rw [toNat_add_lt (by omega)]; omega)
  -- the addresses as numbers
  have hBl : (⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∈
      (rowsB fs.length cs).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live :=
    List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨hB1, hB2, hB3⟩ := hMm.blk8 hBl
  dsimp only at hB1 hB2 hB3
  have hBa := le_alignSize (24 * (regs .x12).toNat)
  have eB : ∀ o, o < 24 →
      (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1)) + BitVec.ofNat 64 o).toNat =
        B.toNat + 24 * ((regs .x12).toNat - 1) + o :=
    fun o ho => by rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
  have eB0 : (B + BitVec.ofNat 64 (24 * ((regs .x12).toNat - 1))).toNat = B.toNat + 24 * ((regs .x12).toNat - 1) :=
    toNat_add_lt (by omega)
  have eB8 := eB 8 (by omega)
  have eB16 := eB 16 (by omega)
  have eA8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
  have eA16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
  rv_introT hR
  rv_symTH hp with [hL]
  all_goals simp only [hS.1, hS.2.1, hS.2.2, e0, e8, e16, ← Mf.eq_1]
  · exact fun a h => post_frame F hC' a h
  · exact post_static F hC'
  · exact post_heap F hC' _
  · exact post_code hC'


end Rv64mc.ProofF.Bus.FromElemForms
