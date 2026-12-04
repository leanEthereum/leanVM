/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Copy

  **`memory_cols`' first limb moved** (labels 18 to 33): the column's header copied from the slot `sp + 192` to
  `sp + 48` (and to dead temporaries), the allocator's address in `s5`, then the branch on `columns.len() > 1`: to
  label 34 (a second column) or label 40 (`constant(ZERO)`), from `S2` to `S3`.

  ## Main definitions

  * `S3`

  ## Main results

  * `s3_intro`, `copy`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Entry

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The state at the branch's targets** (labels 34 and 40): `HC` at `colP`, the first column at `sp + 48`, the
run's registers and the allocator's address in `s5`. -/
structure S3 (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (cols : List Word) (cbs0 : List Hole) (R : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop
    where
  hc : HC env top ret R0 m0 live τ colP cbs0 M g lv
  r2 : R .x2 = spOf top
  r8 : R .x8 = R0 .x12
  r9 : R .x9 = R0 .x11
  r18 : R .x18 = R0 .x10
  r19 : R .x19 = R0 .x13
  r21 : R .x21 = 0xa0002008#64
  r22 : R .x22 = R0 .x22
  r23 : R .x23 = R0 .x23
  r24 : R .x24 = R0 .x24
  r25 : R .x25 = R0 .x25
  r26 : R .x26 = R0 .x26
  r27 : R .x27 = R0 .x27
  col0 : ∃ h : 0 < cols.length, FormAtH M (spOf top + 48#64) (Model.colRust (cols[0]'h).toNat 0) cbs0

/-- **The first column's header copied** within the frame's words below the saved registers: `HC` kept, the column
at `sp + 48`. -/
theorem s3_intro (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {cbs0 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S2 env top ret R0 m0 live τ cols cbs0 R M g lv) {M1 : MachineState}
    (hfr : FrameW (fun a => top.toNat - 272 ≤ a.toNat ∧ a.toNat < top.toNat - 56) M M1) (hcd : M1.code = M.code)
    (h0 : M1.getMem (top + 18446744073709551392#64) = M.getMem (top + 18446744073709551536#64))
    (h8 : M1.getMem (top + 18446744073709551400#64) = M.getMem (top + 18446744073709551544#64))
    (h16 : M1.getMem (top + 18446744073709551408#64) = M.getMem (top + 18446744073709551552#64)) :
    HC env top ret R0 m0 live τ colP cbs0 M1 g lv ∧
      ∃ h : 0 < cols.length, FormAtH M1 (spOf top + 48#64) (Model.colRust (cols[0]'h).toNat 0) cbs0 := by
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkC
  have hsl := hw.stackLimit_ge
  have hH := hS.hc
  refine ⟨⟨allocAt_keep hH.mem hfr fun a ha => ⟨by omega, by omega⟩, hH.perm, hH.new, hH.hi,
    fun a ha => (hfr a fun h => ha (StepW.stack (by omega) (by omega))).trans (hH.frame a ha),
    saved_keep (by omega) hH.saved fun a h1 _ => hfr a fun h => by omega,
    env.static_frameW hH.static hfr fun a ha => .inr (by have := env.layout; omega), hcd.trans hH.code⟩, ?_⟩
  obtain ⟨hl, hF⟩ := hS.col0
  have a0 : spOf top + 48#64 = top + 18446744073709551392#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have a8 : spOf top + 48#64 + 8#64 = top + 18446744073709551400#64 := by
    simp only [spOf, BitVec.add_assoc, BitVec.reduceAdd]
  have a16 : spOf top + 48#64 + 16#64 = top + 18446744073709551408#64 := by
    simp only [spOf, BitVec.add_assoc, BitVec.reduceAdd]
  have b0 : spOf top + 192#64 = top + 18446744073709551536#64 := by rw [spOf, BitVec.add_assoc]; rfl
  have b8 : spOf top + 192#64 + 8#64 = top + 18446744073709551544#64 := by
    simp only [spOf, BitVec.add_assoc, BitVec.reduceAdd]
  have b16 : spOf top + 192#64 + 16#64 = top + 18446744073709551552#64 := by
    simp only [spOf, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨hl, formAtH_move hF (by rw [a0, b0, h0]) (by rw [a8, b8, h8]) (by rw [a16, b16, h16])
    fun y ⟨b, hb, hm⟩ => hfr y fun h => ?_⟩
  have hbl : b ∈ lv := hH.perm.mem_iff.2 (List.mem_append_left _ hb)
  have hk := hH.mem.1.2.2.1.block b hbl
  have e2 := hH.mem.1.2.1
  simp only [Hole.Mem, Hole.stop] at hk hm
  omega

set_option hygiene false in
/-- Two of the copy's stores apart. -/
local macro "nevC" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; rw [tn _ (by decide), tn _ (by decide)]; simp only [BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **The copy and the branch** (labels 18 to 33), from `S2` to `S3` at label 34 (`columns.len() > 1`) or label 40
(one column). -/
theorem copy (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {cbs0 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S2 env top ret R0 m0 live τ cols cbs0 R M g lv)
    (kA : ∀ R1 M1, S3 env top ret R0 m0 live τ cols cbs0 R1 M1 g lv → 2 ≤ cols.length →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R1, M1⟩)
    (kB : ∀ R1 M1, S3 env top ret R0 m0 live τ cols cbs0 R1 M1 g lv → cols.length = 1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R1, M1⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkC
  have hw := F.win
  have hal := F.al
  have hWs : WindowsH env top M := hw.after hS.hc.code
  have hsl := hw.stackLimit_ge
  have htop := hw.top_le
  obtain ⟨-, -, -, -, -, hl1, hl2, h14, -⟩ := F.pre
  have hA := F.hA
  have tn : ∀ c : Word, 18446744073709551344 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) :=
    fun c h => toNat_neg (by omega) (by omega)
  have hlen : (BitVec.ofNat 64 cols.length).toNat = cols.length := by rw [BitVec.toNat_ofNat]; omega
  have hR := And.intro hS.r2 hS.r20
  unfold spOf at hR
  rv_introT hR
  rv_symTH hp stop [68, 80] with [hL]
  all_goals
    obtain ⟨hHC, hF0⟩ := s3_intro F hS (M1 := ((((((((M.setMem (top + 18446744073709551488#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551480#64)
      (M.getMem (top + 18446744073709551552#64))).setMem (top + 18446744073709551440#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551512#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551520#64)
      (M.getMem (top + 18446744073709551544#64))).setMem (top + 18446744073709551528#64)
      (M.getMem (top + 18446744073709551552#64))).setMem (top + 18446744073709551392#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551400#64)
      (M.getMem (top + 18446744073709551544#64))).setMem (top + 18446744073709551408#64)
      (M.getMem (top + 18446744073709551552#64)))
      (by rv_frameTH)
      (by simp only [MachineState.code_setMem])
      (by simp (disch := nevC) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
      (by simp (disch := nevC) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq])
      (MachineState.getMem_setMem_eq ..)
  · refine kB _ _ ⟨hHC, Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans hS.r8,
      (Tactic.rf_get_x9 ..).trans hS.r9, (Tactic.rf_get_x18 ..).trans hS.r18, (Tactic.rf_get_x19 ..).trans hS.r19,
      by rw [Tactic.rf_get_x21, hA], (Tactic.rf_get_x22 ..).trans hS.r22, (Tactic.rf_get_x23 ..).trans hS.r23,
      (Tactic.rf_get_x24 ..).trans hS.r24, (Tactic.rf_get_x25 ..).trans hS.r25, (Tactic.rf_get_x26 ..).trans hS.r26,
      (Tactic.rf_get_x27 ..).trans hS.r27, hF0⟩ ?_
    rw [h14, BitVec.le_def, hlen] at hc
    exact Nat.le_antisymm hc hl1
  · refine kA _ _ ⟨hHC, Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans hS.r8,
      (Tactic.rf_get_x9 ..).trans hS.r9, (Tactic.rf_get_x18 ..).trans hS.r18, (Tactic.rf_get_x19 ..).trans hS.r19,
      by rw [Tactic.rf_get_x21, hA], (Tactic.rf_get_x22 ..).trans hS.r22, (Tactic.rf_get_x23 ..).trans hS.r23,
      (Tactic.rf_get_x24 ..).trans hS.r24, (Tactic.rf_get_x25 ..).trans hS.r25, (Tactic.rf_get_x26 ..).trans hS.r26,
      (Tactic.rf_get_x27 ..).trans hS.r27, hF0⟩ ?_
    rw [h14, BitVec.lt_def, hlen] at hc
    exact hc

end Rv64mc.ProofF.Layout.Flushes.MemoryCols
