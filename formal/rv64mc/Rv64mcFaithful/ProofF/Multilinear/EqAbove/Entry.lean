/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove.Entry

  **`eq_above`'s entry** (labels 0 to 25, and 45 to 47): the prologue, `variables` and `index` read, the size check of
  `16 d` (`capacity_overflow` where it exceeds `isize::MAX`: no `Room` then, `not_room`); for `d = 0` the dangling
  pointer `8` to label 59 (`I59z`); otherwise label 26 with the memory `pro`.

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (eqAboveP EqAbovePre)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 0 to 25**: the size check's stop, `d = 0` to label 59, or label 26. -/
theorem entry (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} (h2r : regs .x2 = top) (hpre : EqAbovePre env pl pt live τ regs m0) {g : LHeap}
    (hA : AllocAt env.alloc m0 g live) (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (eqAboveP (pt.length - pl.variableCount)) regs m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h26 : ∀ R, 0 < pt.length - pl.variableCount → pt.length - pl.variableCount < 2 ^ 59 →
      R .x2 = top + 0xffffffffffffffa0#64 → R .x9 = BitVec.ofNat 64 pl.variableCount → R .x21 = pl.index →
      R .x19 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo → R .x8 = BitVec.ofNat 64 (pt.length - pl.variableCount) →
      R .x13 = BitVec.ofNat 64 (pt.length - pl.variableCount) <<< 4 → R .x11 = regs .x11 → R .x12 = regs .x12 →
      Sv regs R → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, pro m0 top regs⟩)
    (h59 : ∀ R M, I59z env L top live τ pl pt regs m0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hO := F.hO
  obtain ⟨⟨hv64, hv0, hi0⟩, ha8, hrd, hkp, hsl, -, hvl⟩ := hpre
  obtain ⟨hw0, hw8, hwt⟩ := readOk16 hrd ha8
  have hlt := hsl.2.1.1
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hlt
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have hk0 := hkp (regs .x10) le_rfl (by simp)
  have hk8 := hkp (regs .x10 + 8#64) (by omega) (by rw [e8]; simp only [GenF.Layouts.Placement.byteSize]; omega)
  simp only [MayWriteH, h2r, not_or] at hk0 hk8
  have hv' : m0.getMem (regs .x10) = BitVec.ofNat 64 pl.variableCount := by simpa using hv0
  have hi' : m0.getMem (regs .x10 + 8#64) = pl.index := by simpa using hi0
  have hx8 : regs .x12 - BitVec.ofNat 64 pl.variableCount = BitVec.ofNat 64 (pt.length - pl.variableCount) := by
    rw [hsl.1]; exact ofNat_sub hvl (by omega)
  have hd : (BitVec.ofNat 64 (pt.length - pl.variableCount)).toNat = pt.length - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  have hR := h2r
  rv_introT hR
  rv_symTH hp stop [52, 118] with [hL] using [hO]
  all_goals
    try simp only [hv', hx8] at hc
    try simp only [hv', hx8] at hc_1
    try simp only [hv', hx8] at hc_2
    try simp only [hv', hi', hx8]
  · exact hw0
  · exact hw8
  · -- `d = 0`: the dangling pointer, to label 59
    have h0 : pt.length - pl.variableCount = 0 := by have := congrArg BitVec.toNat hc; rw [hd] at this; simpa using this
    refine h59 _ _ ⟨h0, ⟨g, ?_, hτ⟩, ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, fun a _ => rfl, ?_, ?_, ?_⟩, hc, rfl,
      rfl, rfl, rfl⟩
    · refine allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) hA
        (by rv_frameTH) fun a h => ⟨by omega, by omega⟩
    · rv_frameTH
      all_goals unfold HeapW MayWriteH
      all_goals rw [h2r]
      all_goals left
      all_goals rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      all_goals omega
    · rv_staticTH
    · simp only [MachineState.code_setMem]
  · -- `16 d = 0` with `d ≠ 0`: never
    have h59 := Field.Powers.no_ovf hc_1
    have := congrArg BitVec.toNat hc_2
    rw [Field.Powers.shl4 h59, hd] at this
    exact absurd (BitVec.eq_of_toNat_eq (by rw [hd]; simp at this ⊢; omega)) hc
  · have h59 := Field.Powers.no_ovf hc_1
    rw [hd] at h59
    refine h26 _ (Nat.pos_of_ne_zero fun h => hc ?_) h59 rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    exact BitVec.eq_of_toNat_eq (by rw [Field.Powers.shl4 (by rw [hd]; exact h59), hd, h]; rfl)
  · have := Field.Powers.ovf hc
    rw [hd] at this
    exact not_room hwf.2.2.2.2.2.2.1 this

end Rv64mc.ProofF.Multilinear.EqAbove
