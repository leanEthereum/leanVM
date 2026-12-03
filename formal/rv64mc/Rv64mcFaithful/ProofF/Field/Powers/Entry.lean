/-
  Rv64mcFaithful.ProofF.Field.Powers.Entry

  **`powers`' entry** (labels 0 to 30, and 51 to 56): the prologue, `Vec::with_capacity`'s size check
  (`capacity_overflow` where `16 count` exceeds `isize::MAX`: no `Room` then, `not_room`), the slot and `base`'s limbs
  saved; for `count = 0` the empty `Vec` (capacity `0`, the dangling pointer `8`) to label 130 (`I130`, no block);
  otherwise label 31 with the memory `pre1`.

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Field.Powers.Cut

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eOne eMul)
open Rv64mc.ProofF.Shared.Contracts (ClmulC powersP PowersPre PowersPost)
open Rv64mc.GenF.Verifier.Field.Powers (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 0 to 30**: the size check's stop, the empty `Vec` to label 130, or label 31. -/
theorem entry (F : Fx env p i L needC top m0) {regs : Reg → Word} {τ : Nat}
    (h2r : regs .x2 = top) {g : LHeap} (hA : AllocAt env.alloc m0 g live) (hτ : g.list.hi ≤ τ)
    (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (powersP (regs .x13).toNat) regs m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h31 : ∀ R, 0 < (regs .x13).toNat → (regs .x13).toNat < 2 ^ 59 → R .x2 = top + 0xffffffffffffff60#64 →
      R .x13 = regs .x13 <<< 4 → R .x19 = regs .x13 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, pre1 m0 top regs⟩)
    (h130 : ∀ bufs R M, I130 env top live τ regs m0 bufs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hO := F.hO
  have hR := h2r
  rv_introT hR
  rv_symTH hp stop [62, 246, 260] with [hL] using [hO]
  · -- `count = 0`: the empty `Vec`
    have h0 : (regs .x13).toNat = 0 := by rw [hc]; rfl
    have hk : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 104 < k → k ≤ 160 →
        ∀ (M : MachineState) (v a : Word),
        top + 0xffffffffffffff98#64 ≤ a → (M.setMem (top + c) v).getMem a = M.getMem a :=
      fun c k hc hk hk' M v a ha => getMem_setMem_below hc hk (by omega)
        (by rw [BitVec.le_def, toNat_neg (k := 104) rfl (by omega)] at ha; exact ha)
    refine h130 [] _ _ ⟨rfl, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ⟨g, ?_, ?_⟩, fun b hb => absurd hb (by simp)⟩
    · rw [hk _ 112 rfl (by omega) (by omega) _ _ _ ha, hk _ 120 rfl (by omega) (by omega) _ _ _ ha,
        hk _ 128 rfl (by omega) (by omega) _ _ _ ha, hk _ 144 rfl (by omega) (by omega) _ _ _ ha,
        hk _ 136 rfl (by omega) (by omega) _ _ _ ha, hk _ 152 rfl (by omega) (by omega) _ _ _ ha]
      rfl
    · simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
    · rv_frameTH
      all_goals unfold HeapW MayWriteH
      all_goals rw [h2r]
      all_goals left
      all_goals rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      all_goals omega
    · rv_staticTH
    · simp only [MachineState.code_setMem]
    · have ec : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = top + 0xffffffffffffff80#64 := by
        simp [GenF.Layouts.Vec.cap]
      have el : top + 0xffffffffffffff80#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 0xffffffffffffff90#64 := by
        rw [BitVec.add_assoc]; rfl
      rw [h0, show Model.powersM (regs .x11, regs .x12) 0 = [] from rfl]
      unfold EVecAtH PVecAtH
      refine VecAtH.nil ?_ ?_
      · rw [ec]; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
      · rw [el]; simp only [MachineState.getMem_setMem_eq]
    · refine allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
        (by rv_frameTH) fun a h => ⟨by omega, by omega⟩
    · rw [h0]; simpa [powersP] using hτ
  · have h4 := congrArg BitVec.toNat hc_2
    rw [Shared.shl4 (by have := no_ovf hc_1; omega)] at h4
    exact absurd (BitVec.eq_of_toNat_eq (by simp at h4 ⊢; omega)) hc
  · refine h31 _ (Nat.pos_of_ne_zero fun h => hc ?_) (no_ovf hc_1) rfl rfl rfl
    exact BitVec.eq_of_toNat_eq (by rw [Shared.shl4 (by have := no_ovf hc_1; omega), h]; rfl)
  · exact not_room hwf.2.2.2.2.2.2.1 (ovf hc)

end Rv64mc.ProofF.Field.Powers
