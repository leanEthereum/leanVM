/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Parts

  The grouping loop's two continuations with the groups carried as the model's (`GrpF` of `grp ps c`, `c` the pairs
  consumed), after `GroupByWordB.same302` and `new324` with no budget and with the total callee contracts: a
  position's count stored (`same302F`, from instruction 302) and a new group stored (`new324F`, from instruction 324,
  the groups' buffer grown by its `grow_one` when full), each then going on to the next pair or to the return.

  ## Main definitions

  * `InvSameF`, `InvNewF`

  ## Main results

  * `same302F`, `new324F`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Grp

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT (Slots slots_keep)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Proof.Bytecode.GroupByWordB (capG ptrG lenG frame_push push_common)
open Rv64mc.Gen.Verifier.Bytecode.GroupByWord (Link tmpl)

/-- After a position's store into the last group (instruction 302), `k + 1` of the pairs `ps` left: `InvSame` with
    the groups fresh since `M0`, `LoopBaseF`, `x23` the last group's count plus one, the groups `gs0 ++ [(w, pos)]`
    (`GrpF`), and the model's groups of one more pair the last with the position stored at its count appended. -/
def InvSameF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (ps : List (Word × BitVec 16)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Common env m top ret regs R M ∧ R .x19 = 1#64 ∧ R .x9 = R .x22 + R .x18 <<< 5 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧ 0 < (R .x18).toNat ∧
    (R .x23).toNat ≤ (M.getMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 8#64)).toNat ∧
    GroupsHdr env M0 top (R .x22) (R .x18) M) ∧
  LoopBaseF env m top regs M0 P0 ps k R M ∧ (R .x23).toNat = lenG M (R .x22) ((R .x18).toNat - 1) + 1 ∧
  ∃ gs0 w pos, (R .x18).toNat = gs0.length + 1 ∧ GrpF M (R .x22) (gs0 ++ [(w, pos)]) ∧
    grp ps (ps.length - k) = gs0 ++ [(w, pos ++ [M.getHalfword (ptrG M (R .x22) ((R .x18).toNat - 1) +
      BitVec.ofNat 64 (2 * lenG M (R .x22) ((R .x18).toNat - 1)))])]

/-- A new group's positions' buffer `blk` (instruction 324), `k + 1` of the pairs `ps` left: `InvNew` with the groups
    fresh since `M0`, `LoopBaseF`, the groups of the pairs consumed (`GrpF`), the model's groups of one more pair those
    with `(x23, [blk's position])` appended, and `blk` above every group's buffer. -/
def InvNewF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M0 : MachineState) (P0 : Word)
    (ps : List (Word × BitVec 16)) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (Common env m top ret regs R M ∧ R .x19 = 1#64 ∧ R .x25 = R .x18 <<< 5 ∧
    (R .x20).toNat + 16 * (k + 1) = (R .x21).toNat ∧ 0x10000000 ≤ (R .x20).toNat ∧
    (R .x21).toNat ≤ (env.next M).toNat ∧ (R .x20).toNat % 8 = 0 ∧
    (env.next M0).toNat ≤ (R .x9).toNat ∧ (R .x9).toNat + 2 ≤ (env.next M).toNat ∧ (R .x9).toNat % 8 = 0 ∧
    ∃ C : Word, R .x10 = C ∧ M.getMem (top + 18446744073709551504#64) = C ∧
      M.getMem (top + 18446744073709551512#64) = R .x22 ∧ M.getMem (top + 18446744073709551520#64) = R .x18 ∧
      Grp env M0 M (R .x22) C (R .x18) ∧ (C.toNat = 0 ∨ (R .x22).toNat + C.toNat * 32 ≤ (R .x9).toNat)) ∧
  LoopBaseF env m top regs M0 P0 ps k R M ∧
  (R .x18).toNat = (grp ps (ps.length - (k + 1))).length ∧ GrpF M (R .x22) (grp ps (ps.length - (k + 1))) ∧
  grp ps (ps.length - k) = grp ps (ps.length - (k + 1)) ++ [(R .x23, [M.getHalfword (R .x9)])] ∧
  ∀ j, j < (R .x18).toNat → capG M (R .x22) j = 0 ∨ (ptrG M (R .x22) j).toNat + 2 * capG M (R .x22) j ≤ (R .x9).toNat

theorem grpF_members {M : MachineState} {B : Word} {gs : List (Word × List (BitVec 16))} (h : GrpF M B gs) :
    MembersF M B gs :=
  h.1

-- Both paths with the groups carried exceed the default budget.
set_option maxHeartbeats 500000 in
attribute [local irreducible] GrpF grp in
set_option rv_sym.heap true in
/-- **The last group's count stored** (from instruction 302), then the next pair or the return. -/
theorem same302F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 112 ≤ need) {k : Nat} {M0 : MachineState} {P0 : Word}
    {ps : List (Word × BitVec 16)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ih : ∀ k' R M, k' < k → LInvCF env m top ret regs M0 P0 ps k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRetF env m top ret regs (grp ps ps.length) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvSameF env m top ret regs M0 P0 ps k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 302, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨hcom, h19, h9, hcur, hx20, hx21, hx20a, hn0, hl1, C, hC0, hC8, hC16, hG⟩, hLB, hx23, gs0, w, pos, hng,
    hD, hgrp⟩ := hI
  obtain ⟨hF0, hq21, hP0, hknp, hm0, hPm, hA⟩ := hLB
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  obtain ⟨hf1, hf2⟩ := g4.resolve_left (by omega)
  unfold Env.Live at hB2
  have hsh : (R .x18 <<< 5).toNat = 32 * (R .x18).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hw24 : (R .x22 + R .x18 <<< 5 + 18446744073709551608#64).toNat = (R .x22).toNat + 32 * (R .x18).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh]; simp only [BitVec.toNat_ofNat]; omega
  have hL24 := last_len (B := R .x22) hn0 (by omega)
  have hD' := grpF_len hG hng hD hx23 (by unfold capG; exact hl1) rfl
  rw [← hgrp] at hD'
  have hlen' : (R .x18).toNat = (grp ps (ps.length - k)).length := by
    rw [hgrp, hng]; simp
  clear hD hgrp
  have hI := And.intro hcom (And.intro h19 (And.intro h9 (And.intro hC0 (And.intro hC8 hC16))))
  rv_introT hI
  rv_symT hp stop [266, 336] with [_hL]
  all_goals rw [hL24] at hw24 ⊢
  all_goals
    have hne : R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64 ≠ env.nextAddr :=
      ne_of_toNat (by omega)
    have hgrp := grp_len hG hn0 hl1 hne
    have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
    have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
    have rd : ∀ c : Word, ∀ q, c.toNat = 2 ^ 64 - q → q ≤ 112 → MachineState.getMem
        (M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) (top + c) =
        M.getMem (top + c) := fun c q hc hq => MachineState.getMem_setMem_ne (ne_of_toNat (by
          rw [toNat_neg (t := top) (c := c) (k := q) (by omega) (by omega)]; omega))
    have hnx' : env.next (M.setMem (R .x22 + BitVec.ofNat 64 (32 * ((R .x18).toNat - 1)) + 24#64) (R .x23)) =
        env.next M := Tactic.next_setMem hne
  · -- the next pair
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    have hcons : ps.length - (k - 1 + 1) = ps.length - k := by omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨?_, rfl, ?_, ?_, ?_, ?_, C, by rw [rd _ 112 rfl (by omega), hC0],
      by rw [rd _ 104 rfl (by omega), hC8]; rfl, by rw [rd _ 96 rfl (by omega), hC16]; rfl, hgrp⟩,
      ⟨Tactic.frame_fresh hF0 rfl (by omega) (by omega), hq21, hP0, by omega, hm0, hPm, hA⟩, ?_, ?_⟩
    · unfold Common
      rv_closeT
    · show (R .x20 + 16#64).toNat + 16 * (k - 1 + 1) = (R .x21).toNat
      rw [toNat_add_ofNat (by omega)]; omega
    · show _ ≤ (R .x20 + 16#64).toNat
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x21).toNat ≤ _
      rw [hnx']; omega
    · show (R .x20 + 16#64).toNat % 8 = 0
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x18).toNat = _
      rw [hcons]; exact hlen'
    · show GrpF _ (R .x22) _
      rw [hcons]; exact hD'
  · -- the last pair: the return
    have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega)] at this
      omega
    subst hk0
    refine h336 _ _ ⟨?_, M0, R .x22, R .x18, ⟨C, by rw [rd _ 112 rfl (by omega), hC0],
      by rw [rd _ 104 rfl (by omega), hC8], by rw [rd _ 96 rfl (by omega), hC16], hgrp⟩, hm0,
      by rw [hlen', Nat.sub_zero], by have := grpF_members hD'; rwa [Nat.sub_zero] at this⟩
    unfold Common
    rv_closeT

set_option hygiene false in
/-- After the groups' `grow_one` in `new324F`: the new buffer's facts and the group's stores' windows. -/
local macro "grow_setupF" : tactic => `(tactic| (
  have hn1 := hret1_14.2.1
  have hnC : (R .x18).toNat = C.toNat := by
    first | exact congrArg BitVec.toNat hc | exact congrArg BitVec.toNat hc_1
  have hC1 : C.toNat + 1 ≤ (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat := by
    rw [← hC0]; exact hret1_16
  obtain ⟨hX1, hX2, hX8⟩ := hret1_21.resolve_left (by omega)
  unfold Env.Live at hX2
  have hw := elem_win (X := MachineState.getMem m1 (top + 18446744073709551512#64)) (n := R .x18)
    (c := (MachineState.getMem m1 (top + 18446744073709551504#64)).toNat) hX1 (by omega) hW1 hX8 (by omega)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
-- Both paths (with room, after `grow_one`), each with five stores and the groups carried, exceed the default budget.
set_option maxHeartbeats 1150000 in
attribute [local irreducible] GrpF grp in
set_option rv_sym.heap true in
/-- **A new group** (from instruction 324): the groups' buffer grown when full, the group stored, then the next pair
    or the return. -/
theorem new324F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needK : Nat} (hn : 112 ≤ need) (hnK : 112 + needK ≤ need)
    (hgk : GrowOneSpecT env Layouts.KVecU16.byteAlign Layouts.KVecU16.byteSize p L.rawVecTKVecU16E_GrowOne.idx needK)
    {k : Nat} {M0 : MachineState} {P0 : Word} {ps : List (Word × BitVec 16)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (_hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (ih : ∀ k' R M, k' < k → LInvCF env m top ret regs M0 P0 ps k' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (h336 : ∀ R M, InvRetF env m top ret regs (grp ps ps.length) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 336, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, InvNewF env m top ret regs M0 P0 ps k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 324, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨hcom, h19, h25, hcur, hx20, hx21, hx20a, hk1, hk2, hk8, C, h10, hC0, hC8, hC16, hG, hap⟩, hLB, hlen, hD,
    hgrp, hob⟩ := hI
  obtain ⟨hF0, hq21, hP0, hknp, hm0, hPm, hA⟩ := hLB
  obtain ⟨-, -, -, -, hsl, hF, hSt, hcode⟩ := id hcom
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM0 := hF0.1
  have hge0 : 0x10000000 ≤ (env.next M0).toNat := by omega
  have t112 := toNat_neg (t := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := toNat_neg (t := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hcap : rvCapAt (top + 18446744073709551504#64) = top + 18446744073709551504#64 :=
    (Runtime.SavedT.hdr_at top _ M).1
  have hptr : rvPtrAt (top + 18446744073709551504#64) = top + 18446744073709551512#64 :=
    (Runtime.SavedT.hdr_at top _ M).2.1
  have hlenF : (R .x18).toNat + 1 = (grp ps (ps.length - k)).length := by
    rw [hgrp, List.length_append, ← hlen]; rfl
  generalize grp ps (ps.length - (k + 1)) = gs at hlen hD hgrp
  have hI := And.intro hcom (And.intro h19 (And.intro h25 (And.intro h10 (And.intro hC0 (And.intro hC8 hC16)))))
  rv_introT hI
  have hbs : Layouts.KVecU16.byteSize = 32 := rfl
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := id hG
  rv_symT hp stop [266, 336] through [248] with [hL] using [hgk]
  all_goals simp only [hcap, hptr, hbs] at *
  -- the group's four stores' windows, with room
  all_goals try (
    have hlt : (R .x18).toNat < C.toNat := Nat.lt_of_le_of_ne g1 fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hw := elem_win (X := R .x22) (c := C.toNat) hB1 (by omega) hW1 hB8 hlt
    first
      | simpa using (hw.2.2 0 (by omega) rfl).1 | simpa using (hw.2.2 0 (by omega) rfl).2
      | exact (hw.2.2 8 (by omega) rfl).1 | exact (hw.2.2 8 (by omega) rfl).2
      | exact (hw.2.2 16 (by omega) rfl).1 | exact (hw.2.2 16 (by omega) rfl).2
      | exact (hw.2.2 24 (by omega) rfl).1 | exact (hw.2.2 24 (by omega) rfl).2)
  -- the group stored with room
  iterate 2
    have hlt : (R .x18).toNat < C.toNat := Nat.lt_of_le_of_ne g1 fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
    unfold Env.Live at hB2
    have hw := elem_win (X := R .x22) (c := C.toNat) hB1 (by omega) hW1 hB8 hlt
    rw [hw.1]
    obtain ⟨f0, f8, f16, fg, fn⟩ := tail_grp (w := R .x23) (blk := R .x9) hG hlt hk1 hk2 hk8 hge0
      (.inr (hap.resolve_left (by omega))) hnM (by omega) hC0 hC8
    have hGD := grpF_push (w := R .x23) (top := top) hG hlen hD hlt hk8 hk2
      (.inr (hap.resolve_left (by omega))) hob hnM (by omega)
    rw [← hgrp] at hGD
    have hF0' := frame_push (w := R .x23) (blk := R .x9) hF0 (g4.resolve_left (by omega)).1 (by omega) hlt (by omega) fn
    have hFm := frame_push (w := R .x23) (blk := R .x9) hF (by have := (g4.resolve_left (by omega)).1; omega)
      (by omega) hlt (by omega) fn
    have hcomF := push_common (m := m) (X := R .x22) (C := C) (n := R .x18) (w := R .x23) (blk := R .x9)
      (by omega) hlt (by omega) hSt hsl hcode
    rotate_left
  -- `grow_one`'s precondition, the groups full
  · rw [hC0, hC8]; rcases g3 with h | ⟨-, h2, -⟩ <;> [exact .inl h; exact .inr h2]
  · rw [hC0]; exact g2
  · rw [hC0, hC8]; exact g3
  · rw [hC0]; exact g2
  -- after `grow_one`: the groups moved
  iterate 8
    grow_setupF
    first
      | simpa using (hw.2.2 0 (by omega) rfl).1 | simpa using (hw.2.2 0 (by omega) rfl).2
      | exact (hw.2.2 8 (by omega) rfl).1 | exact (hw.2.2 8 (by omega) rfl).2
      | exact (hw.2.2 16 (by omega) rfl).1 | exact (hw.2.2 16 (by omega) rfl).2
      | exact (hw.2.2 24 (by omega) rfl).1 | exact (hw.2.2 24 (by omega) rfl).2
  iterate 2
    grow_setupF
    have hMm1 := hret1_14.1
    rw [hC0, hC8] at hret1_18
    have hg1 := grp_grown hG hnC hC1 hret1_22 hge0 hret1_17 hX8 hret1_18 hret1_14.1 hnM0
    have hgo : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s12.hi (top + 18446744073709551504#64) (R .x3) (R .x4)
        (R .x5) (R .x6) (R .x7) (regs .x10) (R .x9) (top + 18446744073709551504#64) (R .x11) (R .x12) (R .x13)
        (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) 1#64 (R .x20) (R .x21) (R .x22) (R .x23) (R .x24)
        (R .x18 <<< 5) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 664#64)) M a →
        a.toNat = top.toNat - 112 ∨ a.toNat = top.toNat - 104 := fun a ha => by
      rcases growOut_hdr rfl ha with e | e <;> rw [e] <;> omega
    have hF1 : env.Frame top (SretVecOut regs m) m m1 :=
      hF.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega) (fun a h1 h2 => keep1_1 a
      (BitVec.le_def.2 (by omega)) fun hg => by rcases hgo a hg with e | e <;> omega) hsl
    have hF01 : env.Frame top (SretVecOut regs m) M0 m1 :=
      hF0.trans hret1_14 (by omega) fun a ha => Or.inl (by rcases hgo a ha with e | e <;> omega)
    have hkb : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a :=
      fun a _ h2 => hret1_14.getMem_below_next hnM h2 fun ho => by rcases hgo a ho with e | e <;> omega
    obtain ⟨hGD1, hw1⟩ := grpF_moved hG hlen hD hnC hX8 (by omega) hret1_18 hkb
    have hhb1 : MachineState.getHalfword m1 (R .x9) = MachineState.getHalfword M (R .x9) := by
      simp only [MachineState.getHalfword, CountingSortPairsB.align_self hk8]
      rw [hkb _ (by omega) (by omega)]
    have hob1 : ∀ j, j < (R .x18).toNat → capG m1 (MachineState.getMem m1 (top + 18446744073709551512#64)) j = 0 ∨
        (ptrG m1 (MachineState.getMem m1 (top + 18446744073709551512#64)) j).toNat +
        2 * capG m1 (MachineState.getMem m1 (top + 18446744073709551512#64)) j ≤ (R .x9).toNat := fun j hj => by
      rw [(hw1 j hj).1, (hw1 j hj).2]; exact hob j hj
    rw [hw.1]
    obtain ⟨f0, f8, f16, fg, fn⟩ := tail_grp (w := R .x23) (blk := R .x9) hg1 (by omega) hk1
      (by have := hret1_14.1; omega) hk8 hge0 (.inl (by have := hret1_17.1; omega)) hn1 (by omega) rfl rfl
    have hGD := grpF_push (w := R .x23) (top := top) hg1 hlen hGD1 (by omega) hk8
      (by have := hret1_14.1; omega) (.inl (by have := hret1_17.1; omega)) hob1 hn1 (by omega)
    rw [hhb1, ← hgrp] at hGD
    have hF0' := frame_push (w := R .x23) (blk := R .x9) hF01 (by have := hret1_17.1; omega) hret1_17.2
      (by omega) (by omega) fn
    have hFm := frame_push (w := R .x23) (blk := R .x9) hF1 (by have := hret1_17.1; omega) hret1_17.2
      (by omega) (by omega) fn
    have hcomF := push_common (m := m) (X := MachineState.getMem m1 (top + 18446744073709551512#64))
      (C := MachineState.getMem m1 (top + 18446744073709551504#64)) (n := R .x18) (w := R .x23) (blk := R .x9)
      (by have := hret1_17.2; omega) (by omega) (by omega) hret1_15 hsl1
      (hret1_23.trans hcode)
    clear hF01 hkb hw1 hGD1 hob1
    rotate_left
  -- the group stored: the next pair, or the return
  all_goals
    have hn' : (R .x18 + 1#64).toNat = (R .x18).toNat + 1 := toNat_add_ofNat (by clear * - g1 g2; omega)
  all_goals first
    | (have hk0 : k = 0 := by
         have := congrArg BitVec.toNat hc
         rw [toNat_add_ofNat (by omega)] at this
         omega
       subst hk0
       rw [Nat.sub_zero] at hGD hlenF
       exact h336 _ _ ⟨⟨rfl, rfl, rfl, rfl, hcomF.1, hFm, hcomF.2.1, hcomF.2.2⟩, M0, _, _, ⟨_, f0, f8, f16, fg⟩,
         hm0, by rw [hn', hlenF], grpF_members hGD⟩)
    | (have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
       have hcons : ps.length - (k - 1 + 1) = ps.length - k := by omega
       refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, hcomF.1, hFm, hcomF.2.1, hcomF.2.2⟩, rfl, ?_, ?_,
         ?_, ?_, _, f0, f8, f16, fg⟩, ⟨hF0', hq21, hP0, by omega, hm0, hPm, hA⟩, ?_, ?_⟩
       · show (R .x20 + 16#64).toNat + 16 * (k - 1 + 1) = (R .x21).toNat
         rw [toNat_add_ofNat (by omega)]; omega
       · show _ ≤ (R .x20 + 16#64).toNat
         rw [toNat_add_ofNat (by omega)]; omega
       · show (R .x21).toNat ≤ _
         rw [fn]; omega
       · show (R .x20 + 16#64).toNat % 8 = 0
         rw [toNat_add_ofNat (by omega)]; omega
       · try simp only [Tactic.rf]
         rw [hcons, hn']; exact hlenF
       · try simp only [Tactic.rf]
         rw [hcons]; exact hGD)

end Rv64mc.Proof.Bytecode.GroupByWordW
