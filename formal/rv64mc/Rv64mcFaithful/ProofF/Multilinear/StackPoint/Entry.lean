/-
  Rv64mcFaithful.ProofF.Multilinear.StackPoint.Entry

  **`stack_point`'s entry** (labels 0 to 26, and 49 to 51): the prologue, `variables` and `index` read,
  `d = stack_log - variables`, the size check of `16 d` (`capacity_overflow` where it exceeds `isize::MAX`: no `Room`
  then, `not_room`); for `d = 0` the dangling pointer `8` to label 63 (`I63z`); otherwise label 27 with the memory
  `pro`.

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.StackPoint.Cut

namespace Rv64mc.ProofF.Multilinear.StackPoint

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (stackPointP StackPointPre)
open Rv64mc.ProofF.Multilinear.EqAbove (readOk16 ofNat_sub)
open Rv64mc.GenF.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {m0 : MachineState} {live : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
/-- **Labels 0 to 26, 49 to 51**: the size check's stop, `d = 0` to label 63, or label 27. -/
theorem entry (F : Fx env p i L needE top m0) {regs : Reg → Word} {τ : Nat} {pl : Model.PlacementRust}
    {pt : List E} {stackLog : Nat} (h2r : regs .x2 = top)
    (hpre : StackPointPre env pl pt stackLog live [] τ regs m0) {g : LHeap}
    (hA : AllocAt env.alloc m0 g live) (hτ : g.list.hi ≤ τ) (hSt : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (stackPointP pt.length (stackLog - pl.variableCount)) regs m0 r'
      m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h27 : ∀ R, 0 < stackLog - pl.variableCount → stackLog - pl.variableCount < 2 ^ 59 →
      R .x2 = top + 0xffffffffffffff90#64 → R .x19 = BitVec.ofNat 64 pl.variableCount → R .x21 = pl.index →
      R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo → R .x18 = BitVec.ofNat 64 (stackLog - pl.variableCount) →
      R .x14 = BitVec.ofNat 64 (stackLog - pl.variableCount) <<< 4 → R .x10 = regs .x10 → R .x12 = regs .x12 →
      R .x13 = regs .x13 → Sv regs R →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 54, ret, top⟩ :: rest, R, pro m0 top regs⟩)
    (h63 : ∀ R M, I63z env L top live τ pl stackLog regs m0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := F.room
  have hO := F.hO
  obtain ⟨-, -, ⟨hv64, hv0, hi0⟩, ha8, hrd, hkp, -, -, -, hsl64, h14, hvl, -⟩ := hpre
  obtain ⟨hw0, hw8, hwt⟩ := readOk16 hrd ha8
  have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  have hk0 := hkp (regs .x11) le_rfl (by simp)
  have hk8 := hkp (regs .x11 + 8#64) (by omega) (by rw [e8]; simp only [GenF.Layouts.Placement.byteSize]; omega)
  simp only [MayWriteH, h2r, not_or] at hk0 hk8
  have hv' : m0.getMem (regs .x11) = BitVec.ofNat 64 pl.variableCount := by simpa using hv0
  have hi' : m0.getMem (regs .x11 + 8#64) = pl.index := by simpa using hi0
  have hx18 : regs .x14 - BitVec.ofNat 64 pl.variableCount = BitVec.ofNat 64 (stackLog - pl.variableCount) := by
    rw [h14]; exact ofNat_sub hvl hsl64
  have hd : (BitVec.ofNat 64 (stackLog - pl.variableCount)).toNat = stackLog - pl.variableCount := by
    rw [BitVec.toNat_ofNat]; omega
  have hR := h2r
  rv_introT hR
  rv_symTH hp stop [54, 104, 126] with [hL] using [hO]
  all_goals
    try simp only [hv', hx18] at hc
    try simp only [hv', hx18] at hc_1
    try simp only [hv', hx18] at hc_2
    try simp only [hv', hi', hx18]
  · exact hw0
  · exact hw8
  · -- `d = 0`: the dangling pointer, to label 63
    have h0 : stackLog - pl.variableCount = 0 := by
      have := congrArg BitVec.toNat hc; rw [hd] at this; simpa using this
    refine h63 _ _ ⟨h0, ⟨g, ?_, hτ⟩, ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩, fun a _ _ => rfl, ?_, ?_, ?_⟩,
      rfl, hc, rfl, rfl, rfl, rfl⟩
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
    rw [Shared.shl4 (by omega), hd] at this
    exact absurd (BitVec.eq_of_toNat_eq (by rw [hd]; simp at this ⊢; omega)) hc
  · have h59 := Field.Powers.no_ovf hc_1
    rw [hd] at h59
    refine h27 _ (Nat.pos_of_ne_zero fun h => hc ?_) h59 rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩
    exact BitVec.eq_of_toNat_eq (by rw [Shared.shl4 (by rw [hd]; omega), hd, h]; rfl)
  · have := Field.Powers.ovf hc
    rw [hd] at this
    exact not_room hwf.2.2.2.2.2.2.1 this

end Rv64mc.ProofF.Multilinear.StackPoint
