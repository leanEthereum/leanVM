/-
  Rv64mc.Proof.Layout.StackedBlocksW

  `stacked_blocks(columns)` returns `Model.stackedBlocksRust columns`: the functional total contract (`SpecF`) and
  the windowed partial one it gives (`specW`). The postcondition is `StackedBlocksT`'s (`ColumnKappasT.PostT`) with
  the vector's length and its elements as `usize`s (`UsizesAt`) at the integer level the caller `stack` reads.

  The proof is `StackedBlocksT`'s, its loop invariants (`FInvF`, `PInvF`) carrying the blocks found so far
  (`StackedBlocksBlocks.Blocks` of the Model's filter over the columns before the current one): none in the first
  loop, the vector's contents in the push loop. A column's test is read from `qkeccak_slot`'s and
  `is_output_lane`'s functional postconditions, which their total contracts carry.

  ## Main definitions

  * `PostF`, `SpecF`, `specW`, `PInvF`, `FInvF`

  ## Main results

  * `exitF`, `emptyF`, `store1F`, `pushF`, `firstF`, `total`, `ofT`
-/

import Rv64mc.Proof.Layout.StackedBlocksBlocks
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Layout.StackedBlocksW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Layout.ColumnKappasT (PostT)
open Rv64mc.Proof.Layout.StackedBlocksT
open Rv64mc.Proof.Layout.StackedBlocksBlocks
open Rv64mc.Gen.Verifier.Layout.StackedBlocks (Link tmpl)

/-- The blocks of the entry's column count `a1`. -/
abbrev blocksOf (regs : Reg → Word) : List Nat := Model.stackedBlocksRust (regs .x11).toNat

/-- **The functional postcondition**: `StackedBlocksT`'s, the length `|blocks|` and the blocks as `usize`s. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ vecLen m' (regs .x10) = BitVec.ofNat 64 (blocksOf regs).length ∧
    Spec.Layout.UsizesAt m' (vecPtr m' (regs .x10)) (blocksOf regs)

/-- **The functional total contract of `stacked_blocks`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) SretVecOut AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsW env p i need (PreT env) (PostF env) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  h.holds_abort_code

set_option rv_sym.heap true in
/-- **The return with the blocks**, from instruction 130, the vector holding the blocks of every column. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) :
    ∀ R M, Saved top regs R → MemOk env m top ret regs M →
      RV env m top M → Blocks M top (blocksOf regs) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hM hV hB
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal⟩ := hA
  have hnM := hM.2.1.2.1
  have hU := blocks_sret (v0 := M.getMem (top + 18446744073709551528#64))
    (v1 := M.getMem (top + 18446744073709551536#64)) (v2 := M.getMem (top + 18446744073709551544#64)) hstk hnM hV hB
    hown
  obtain ⟨hM', hn', r0, r8, r16⟩ := hdr3 (v0 := M.getMem (top + 18446744073709551528#64))
    (v1 := M.getMem (top + 18446744073709551536#64)) (v2 := M.getMem (top + 18446744073709551544#64)) hstk
    hown hwin hM
  have hL1 := hB.1
  have hX1 : vecLen (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551528#64))).setMem (regs .x10 + 8#64)
      (M.getMem (top + 18446744073709551536#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551544#64))) (regs .x10) = BitVec.ofNat 64 (blocksOf regs).length := by
    rw [Runtime.VecHdrT.vecLen_eq, r16, ← hL1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hX2 : Spec.Layout.UsizesAt (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551528#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551536#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551544#64)))
      (vecPtr (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551528#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551536#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551544#64))) (regs .x10)) (blocksOf regs) := by
    rw [Runtime.VecHdrT.vecPtr_eq, r8]; exact hU
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8⟩, hF, hS, hc⟩ := hM'
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hV
  have hPost := fun r => ColumnKappasT.post_ok (r := r) hwin hal r0 r8 r16 v1 v2 v3 v4 (by rw [hn']; exact v5) v6
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, -, -, hc0⟩ := hM
  have h24 := hown.2
  have := hW.heapEnd_le
  have := hW.nextAddr_ge
  have hw : ∀ k : Nat, k ≤ 16 → inWindow (regs .x10 + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
    rw [inWindow_iff, e]; unfold InWin at hwin; omega
  have w0 : inWindow (regs .x10) 8 = true := by simpa using hw 0 (by omega)
  have w8 := hw 8 (by omega)
  have w16 := hw 16 (by omega)
  rv_introT hR
  rv_symT hp with [_hL]
  refine ⟨?_, ?_, ?_, hPost _, hX1, hX2⟩ <;> rv_closeT

set_option rv_sym.heap true in
/-- **The return with no blocks**, from instruction 144: the empty vector, the blocks of every column none. -/
theorem emptyF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) (hnil : blocksOf regs = []) :
    ∀ R M, Saved top regs R → MemOk env m top ret regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hM
  have hlay := env.layout
  obtain ⟨hstk, hW, h16, hown, hwin, hal⟩ := hA
  obtain ⟨hM', hn', r0, r8, r16⟩ := hdr3 (v0 := 0#64) (v1 := 8#64) (v2 := 0#64) hstk hown hwin hM
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8⟩, hF, hS, hc⟩ := hM'
  have rc : (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64).getMem
      (rvCapAt (regs .x10)) = 0#64 := by rw [Runtime.GrowOne.rvCapAt_eq]; exact r0
  have hPost : ∀ r, PostT env regs m r
      (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64) := fun r =>
    ⟨⟨hwin, ⟨Runtime.MemsetT.InWin.sub hwin (Nat.le_refl _) (by simp only [Layouts.RawVecInner.byteSize]; omega), hal,
      .inl (by rw [rc]; rfl), by rw [rc]; decide⟩,
      by rw [Runtime.VecHdrT.vecLen_eq, r16, Runtime.VecHdrT.vecCap_eq, r0]⟩,
      .inl (by rw [Runtime.VecHdrT.vecCap_eq, r0]; rfl)⟩
  have hX1 : vecLen (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64)
      (regs .x10) = BitVec.ofNat 64 (blocksOf regs).length := by
    rw [Runtime.VecHdrT.vecLen_eq, r16, hnil]; rfl
  have hX2 : Spec.Layout.UsizesAt
      (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64)
      (vecPtr (((M.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) 8#64).setMem (regs .x10 + 16#64) 0#64)
      (regs .x10)) (blocksOf regs) := by
    rw [hnil, Runtime.VecHdrT.vecPtr_eq, r8]; exact ⟨by decide, fun k hk => absurd hk (by simp)⟩
  obtain ⟨⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, -, -, hc0⟩ := hM
  have h24 := hown.2
  have := hW.heapEnd_le
  have := hW.nextAddr_ge
  have hw : ∀ k : Nat, k ≤ 16 → inWindow (regs .x10 + BitVec.ofNat 64 k) 8 = true := fun k hk => by
    have e : (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := toNat_add_ofNat (by omega)
    rw [inWindow_iff, e]; unfold InWin at hwin; omega
  have w0 : inWindow (regs .x10) 8 = true := by simpa using hw 0 (by omega)
  have w8 := hw 8 (by omega)
  have w16 := hw 16 (by omega)
  rv_introT hR
  rv_symT hp with [_hL]
  refine ⟨?_, ?_, ?_, hPost _, hX1, hX2⟩ <;> rv_closeT

set_option rv_sym.heap true in
/-- **The push itself**, from instruction 118, of a column `c` that has a block of its own: the blocks of the columns
    up to `c`, then the next column (78) or the return. -/
theorem store1F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hA : Args env m top regs) {c : Nat}
    (hcn : c + 1 ≤ (regs .x11).toNat) (hkc : keep c = true)
    (h78 : ∀ R M, PBase env m top ret regs R M → (R .x20).toNat = c + 1 → c + 1 < (regs .x11).toNat →
      Blocks M top (Model.stackedBlocksRust (c + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PBase env m top ret regs R M → (R .x20).toNat = c + 1 → (R .x19).toNat = c →
      Blocks M top (Model.stackedBlocksRust c) →
      (M.getMem (top + 18446744073709551544#64)).toNat + 1 ≤ (M.getMem (top + 18446744073709551528#64)).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hB h20 h19 hBl hroom
  have hlay := env.layout
  have hex := exitF hp hL hk hA
  obtain ⟨hstk, hW, h16, hown, hwin, hal⟩ := hA
  obtain ⟨hS, -, -, hM, hV, h22, h18⟩ := id hB
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := id hV
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have hs : (M.getMem (top + 18446744073709551544#64) <<< 3).toNat =
      8 * (M.getMem (top + 18446744073709551544#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have eA : (M.getMem (top + 18446744073709551536#64) + M.getMem (top + 18446744073709551544#64) <<< 3).toNat =
      (M.getMem (top + 18446744073709551536#64)).toNat + 8 * (M.getMem (top + 18446744073709551544#64)).toNat := by
    rw [BitVec.toNat_add, hs]; omega
  have wA := Multilinear.StackOffsetsT.elem_ok (j := (M.getMem (top + 18446744073709551544#64)).toNat)
    (c := (M.getMem (top + 18446744073709551528#64)).toNat) v3 v5 v6 hnM hW1 eA (by omega)
  obtain ⟨a2, b2, c2⟩ := push_mem (v := R .x19) hstk hM hV hroom eA
  have hv : R .x19 = BitVec.ofNat 64 c := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, h19]; omega)
  have hB2 := blocks_push hv hstk hnM hV hBl hroom eA
  rw [← succ_keep hkc] at hB2
  rv_introT hB
  rv_symT hp stop [78, 130] with [hL]
  · exact h78 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, a2, b2,
      by simp only [Tactic.rf, MachineState.getMem_setMem_eq],
      c2.symm⟩ h20 (by have := BitVec.lt_def.1 hc; omega) hB2
  · have hn : c + 1 = (regs .x11).toNat := by
      have := BitVec.le_def.1 hc; omega
    rw [hn] at hB2
    exact hex _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a2 b2 hB2

/-- The push loop's head (instruction 86) with `k + 1` columns left, from `c` in `x19`: the blocks of the columns
    before `c` in the vector. -/
def PInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PBase env m top ret regs R M ∧
    ∃ c, c + k + 1 = (regs .x11).toNat ∧ (R .x19).toNat = c ∧ Blocks M top (Model.stackedBlocksRust c)

set_option rv_sym.heap true in
/-- **The push loop**, from its head to the return. -/
theorem pushF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needQ needO needR : Nat} (hnQ : 96 + needQ ≤ need) (hnO : 96 + needO ≤ need)
    (hnR : 96 + needR ≤ need)
    (hq : QkeccakSlotT.specT env p L.qkeccakSlot.idx needQ) (ho : IsOutputLaneT.specT env p L.isOutputLane.idx needO)
    (hres : ReserveSpecT env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) :
    ∀ k R M, PInvF env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PInvF env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hex := exitF hp hL hk hA
  obtain ⟨hB, c, hck, hx19, hBl⟩ := hI
  have h78 : ∀ R' M', PBase env m top ret regs R' M' → (R' .x20).toNat = c + 1 → c + 1 < (regs .x11).toNat →
      Blocks M' top (Model.stackedBlocksRust (c + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hB' h20 hlt hBl'
    obtain ⟨-, -, -, hM', hV', -, -⟩ := id hB'
    rv_introT hB'
    rv_symT hp stop [86] with [hL]
    exact ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM', hV', rfl, rfl⟩, c + 1,
      by omega, h20, hBl'⟩
  have h82 : ∀ R' M', PBase env m top ret regs R' M' → (R' .x20).toNat = c + 1 →
      Blocks M' top (Model.stackedBlocksRust (c + 1)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hB' h20 hBl'
    obtain ⟨-, -, -, hM', hV', -, -⟩ := id hB'
    rv_introT hB'
    rv_symT hp stop [86, 130] with [hL]
    · have hn : c + 1 = (regs .x11).toNat := by have := congrArg BitVec.toNat hc; omega
      rw [hn] at hBl'
      exact hex _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM' hV' hBl'
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h20]; omega))
      exact ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM', hV', rfl, rfl⟩, c + 1,
        by omega, h20, hBl'⟩
  have h118 := store1F hp hL hk hA (c := c) (by omega)
  obtain ⟨hstk, hW, h16, hown, hwin, hal⟩ := hA
  obtain ⟨hS, -, -, hM, hV, h22, h18⟩ := id hB
  have hnM := hM.2.1.2.1
  have e20 : (R .x19 + 1#64).toNat = c + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  rv_introT hB
  rv_symT hp stop [82, 118] with [hL] using [hq, ho, hres]
  all_goals
    obtain ⟨hM1, hk1, hn1⟩ := keep_none hstk hM hret1_14 hret1_15 hret1_17 keep1_1
    have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have e88 := es 18446744073709551528#64 88 rfl (by omega)
    have e80 := es 18446744073709551536#64 80 rfl (by omega)
    have e72 := es 18446744073709551544#64 72 rfl (by omega)
    have q1 := hk1 (top + 18446744073709551528#64) (by omega)
    have q2 := hk1 (top + 18446744073709551536#64) (by omega)
    have q3 := hk1 (top + 18446744073709551544#64) (by omega)
    have hV1 := rv_keep hV q1 q2 q3 hn1
    have hBl1 := blocks_frame hV hBl hret1_14 hnM (fun _ h => h.elim) q2 q3
  · have hq1 := skip_q (o := Model.qkeccakSlotRust (R .x19).toNat) hret1_16 hc
    rw [hx19] at hq1
    have hkc : keep c = false := by simp [keep, hq1]
    exact h82 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM1, hV1, q3.symm, q2.symm⟩ e20
      (by rw [succ_skip hkc]; exact hBl1)
  all_goals
    obtain ⟨hM2, hk2, hn2⟩ := keep_none hstk hM1 hret2_14 hret2_15 hret2_17 keep2_1
    have q1' := (hk2 (top + 18446744073709551528#64) (by omega)).trans q1
    have q2' := (hk2 (top + 18446744073709551536#64) (by omega)).trans q2
    have q3' := (hk2 (top + 18446744073709551544#64) (by omega)).trans q3
    have hV2 := rv_keep hV q1' q2' q3' (by omega)
    have hBl2 := blocks_frame hV hBl (hret1_14.trans hret2_14 (by omega) fun _ h => h.elim) hnM
      (fun _ h => h.elim) q2' q3'
    have hq1 := keep_q (o := Model.qkeccakSlotRust (R .x19).toNat) hret1_16 hc_1
    rw [hx19] at hq1
  · have ho1 := skip_o hc
    rw [hx19] at ho1
    have hkc : keep c = false := by simp [keep, ho1]
    exact h82 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM2, hV2, q3'.symm, q2'.symm⟩ e20
      (by rw [succ_skip hkc]; exact hBl2)
  all_goals
    have ho1 := keep_o hc_2
    rw [hx19] at ho1
    have hkc : keep c = true := by simp [keep, hq1, ho1]
  · -- room left: no `reserve`
    obtain ⟨v1, -, -, -, -, -⟩ := hV
    have hne : (M.getMem (top + 18446744073709551544#64)).toNat ≠ (M.getMem (top + 18446744073709551528#64)).toNat :=
      fun h => hc (BitVec.eq_of_toNat_eq h)
    exact h118 hkc h78 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM2, hV2, q3'.symm, q2'.symm⟩ e20 hx19 hBl2
      (by rw [q3', q1']; omega)
  all_goals
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hV2
  · rw [cap_at, ptr_at]; exact .inr (by unfold Env.Live; omega)
  · rw [cap_at]; exact w2
  · rw [cap_at, ptr_at]; exact .inr ⟨w3, by unfold Env.Live; omega, w6⟩
  · rw [cap_at]; exact w2
  · -- full: `reserve(1)`, then the pointer reloaded
    obtain ⟨hM3, hV3, l3, hr3⟩ := after_resv1 hstk hM2 ⟨w1, w2, w3, w4, w5, w6⟩ hret3_14 (fun b hb => hb) hret3_15
      hret3_25 keep3_1 hret3_16 hret3_17 hret3_18 hret3_22 hret3_23 hret3_24
    have hfull : (M.getMem (top + 18446744073709551544#64)).toNat = (M.getMem (top + 18446744073709551528#64)).toNat :=
      congrArg BitVec.toNat hc
    have hG := hret3_18 (by rw [Runtime.VecHdrT.vecCap_eq, len_at, q1', q3', hfull]; simp)
    rw [len_at] at hG
    have hBl3 := blocks_grown ⟨w1, w2, w3, w4, w5, w6⟩ hBl2 (by rw [q1', q3']; exact hfull) hG hV3 l3
    exact h118 hkc h78 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM3, hV3,
      by simp only [Tactic.rf]; rw [l3, q3'], rfl⟩
      e20 hx19 hBl3 hr3

/-- The first loop's head (instruction 34) with `k + 1` columns left from `c` (`x19`), no block found yet: none of
    the columns before `c` has one. -/
def FInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Saved top regs R ∧ R .x9 = regs .x11 ∧ R .x18 = 1#64 ∧ MemOk env m top ret regs M ∧
    ∃ c, c + k + 1 = (regs .x11).toNat ∧ (R .x19).toNat = c ∧ Model.stackedBlocksRust c = []

set_option rv_sym.heap true in
/-- **The first loop**, to the first column with a block of its own (then the push loop) or the empty result. -/
theorem firstF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needQ needO needA needR needH : Nat} (hnQ : 96 + needQ ≤ need) (hnO : 96 + needO ≤ need)
    (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need) (hnH : 96 + needH ≤ need)
    (hq : QkeccakSlotT.specT env p L.qkeccakSlot.idx needQ) (ho : IsOutputLaneT.specT env p L.isOutputLane.idx needO)
    (hal : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hres : ReserveSpecT env 8 8 p L.reserve.idx needR) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) :
    ∀ k R M, FInvF env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FInvF env m top ret regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have hex := exitF hp hL hk hA
  have hpush := pushF hp hL hnQ hnO hnR hq ho hres hk hstop hneed hA
  obtain ⟨hS, -, -, hM, c, hck, hx19, hnil⟩ := id hI
  have h30 : ∀ R' M', (Saved top regs R' ∧ R' .x9 = regs .x11 ∧ R' .x18 = 1#64) → MemOk env m top ret regs M' →
      (R' .x20).toNat = c + 1 → Model.stackedBlocksRust (c + 1) = [] →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 30, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hB' hM' h20 hnil'
    rv_introT hB'
    rv_symT hp stop [34, 144] with [hL]
    · have hn : c + 1 = (regs .x11).toNat := by have := congrArg BitVec.toNat hc; omega
      rw [hn] at hnil'
      exact emptyF hp hL hk hA hnil' _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM'
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h20]; omega))
      exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM', c + 1, by omega, h20,
        hnil'⟩
  obtain ⟨hstk, hW, h16, hown, hwin, hal8⟩ := id hA
  have e20 : (R .x19 + 1#64).toNat = c + 1 := by rw [toNat_add_ofNat (by omega)]; omega
  rv_introT hI
  rv_symT hp stop [30, 130, 86] with [hL] using [hq, ho, hal, hhe]
  all_goals
    obtain ⟨hM1, -, -⟩ := keep_none hstk hM hret1_14 hret1_15 hret1_17 keep1_1
  · have hq1 := skip_q (o := Model.qkeccakSlotRust (R .x19).toNat) hret1_16 hc
    rw [hx19] at hq1
    have hkc : keep c = false := by simp [keep, hq1]
    exact h30 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hM1 e20 (by rw [succ_skip hkc]; exact hnil)
  all_goals
    obtain ⟨hM2, -, -⟩ := keep_none hstk hM1 hret2_14 hret2_15 hret2_17 keep2_1
    have hq1 := keep_q (o := Model.qkeccakSlotRust (R .x19).toNat) hret1_16 hc_1
    rw [hx19] at hq1
  · have ho1 := skip_o hc
    rw [hx19] at ho1
    have hkc : keep c = false := by simp [keep, ho1]
    exact h30 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hM2 e20 (by rw [succ_skip hkc]; exact hnil)
  all_goals
    obtain ⟨hM3, -, hn3⟩ := keep_none hstk hM2 hret3_14 hret3_15 hret3_19 keep3_1
    have hge := hW.next_ge
    have hnm := hM.2.1.1
    have hn1 := hret1_14.1
    have hn2 := hret2_14.1
    obtain ⟨a4, b4, r72, r80⟩ := init1 (v := R .x19) hstk hM3 hge (by omega)
      (by have := hret3_18; simp only [BitVec.toNat_ofNat] at this; omega) hret3_17
    have ho1 := keep_o hc_2
    rw [hx19] at ho1
    have hkc : keep c = true := by simp [keep, hq1, ho1]
    have hv : R .x19 = BitVec.ofNat 64 c := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hx19]; omega)
    have hBi := blocks_init (P := r3 .x10) (M := m3) hv hstk
      (by have := hret3_18; have := hret3_14.2.1; simp only [BitVec.toNat_ofNat] at *; omega)
    rw [show [c] = Model.stackedBlocksRust (c + 1) by rw [succ_keep hkc, hnil]; rfl] at hBi
  · have hn : c + 1 = (regs .x11).toNat := by have := BitVec.le_def.1 hc; omega
    rw [hn] at hBi
    exact hex _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ a4 b4 hBi
  · rv_symT hp stop [86] with [hL]
    exact hpush (k - 1) _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, a4, b4, r72.symm, r80.symm⟩, c + 1,
      by have := BitVec.lt_def.1 hc; omega, e20, hBi⟩

set_option rv_sym.heap true in
/-- **`stacked_blocks` returns `Model.stackedBlocksRust columns`**, with 96 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needQ needO needA needR needH : Nat} (hnQ : 96 + needQ ≤ need) (hnO : 96 + needO ≤ need)
    (hnA : 96 + needA ≤ need) (hnR : 96 + needR ≤ need) (hnH : 96 + needH ≤ need)
    (hq : QkeccakSlotT.specT env p L.qkeccakSlot.idx needQ) (ho : IsOutputLaneT.specT env p L.isOutputLane.idx needO)
    (hal : AllocSpecT env p L.alloc.idx needA) (hres : ReserveSpecT env 8 8 p L.reserve.idx needR)
    (hhe : Aborts env p L.handleError.idx needH) : SpecF env p i need := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [34, 144] with [hL]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hM0 := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hM0
    have hA : Args env m top regs := ⟨hlim, hpre_11, hpre_10, ⟨hpre_6, hpre_7⟩, hpre_8, hpre_9⟩
  · have hn0 : (regs .x11).toNat = 0 := by rw [hc]; rfl
    exact emptyF hp hL hk hA (by rw [blocksOf, hn0]; rfl) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM0
  · have hn0 : (regs .x11).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    exact firstF hp hL hnQ hnO hnA hnR hnH hq ho hal' hres hhe hk hstop hpre_3 hA ((regs .x11).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hM0, 0, by omega, rfl, rfl⟩

end Rv64mc.Proof.Layout.StackedBlocksW
