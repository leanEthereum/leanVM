/-
  Rv64mc.Proof.Bytecode.GroupByWordW.Grp

  The grouping loop's groups in memory (`GrpF`) across the loop body's stores and calls, after
  `GroupByWordB`'s `GrpD` lemmas with the bounds replaced by the values: the model's step (`grp_same`, `grp_new_nil`,
  `grp_new_ne`), the current pair read through the frame from the loop's entry (`pair_read`), `GrpF` kept by a memory
  that keeps its words and positions (`grpF_of`), with the last group changed (`grpF_last`) or a group appended
  (`grpF_snoc`), and the body's five changes: a memory kept below `NEXT` (`grpF_below`), a position's store into the
  last group (`grpF_store`), its count's store (`grpF_len`), the last group's positions grown (`grpF_inner`), the
  groups' buffer grown (`grpF_moved`) and a new group pushed (`grpF_push`).

  ## Main results

  * `grp_same`, `grp_new_nil`, `grp_new_ne`, `pair_read`
  * `grpF_of`, `grpF_last`, `grpF_snoc`, `grpF_below`, `grpF_store`, `grpF_len`, `grpF_inner`, `grpF_moved`,
    `grpF_push`
-/

import Rv64mc.Proof.Bytecode.GroupByWordW.Base
import Rv64mc.Proof.Bytecode.GroupByWordLoopB

namespace Rv64mc.Proof.Bytecode.GroupByWordW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.GroupByWordT
open Rv64mc.Proof.Bytecode.GroupByWordB (capG ptrG lenG half_keep2 half_bytes add_one_even inner_half_keep
  half_store2)

/-! ## The model's step -/

/-- **The pair joins the last group**, whose word it has. -/
theorem grp_same {ps : List (Word × BitVec 16)} {c : Nat} (hc : c < ps.length)
    {gs0 : List (Word × List (BitVec 16))} {w : Word} {pos : List (BitVec 16)} (h : grp ps c = gs0 ++ [(w, pos)])
    (hw : w = ps[c].1) : grp ps (c + 1) = gs0 ++ [(w, pos ++ [ps[c].2])] := by
  rw [grp_succ hc, h]
  unfold Model.groupStep
  simp [hw]

/-- **The first pair** makes the first group. -/
theorem grp_new_nil {ps : List (Word × BitVec 16)} {c : Nat} (hc : c < ps.length) (h : grp ps c = []) :
    grp ps (c + 1) = grp ps c ++ [(ps[c].1, [ps[c].2])] := by
  rw [grp_succ hc, h]
  rfl

/-- **A pair with another word than the last group's** makes a new group. -/
theorem grp_new_ne {ps : List (Word × BitVec 16)} {c : Nat} (hc : c < ps.length)
    {gs0 : List (Word × List (BitVec 16))} {w : Word} {pos : List (BitVec 16)} (h : grp ps c = gs0 ++ [(w, pos)])
    (hw : w ≠ ps[c].1) : grp ps (c + 1) = grp ps c ++ [(ps[c].1, [ps[c].2])] := by
  rw [grp_succ hc, h]
  unfold Model.groupStep
  simp [hw]

/-- **The current pair**, read in a memory with the frame from the loop's entry `M0`, the pairs below `M0`'s `NEXT`
    and apart from the result's slot. -/
theorem pair_read {env : Env} {m M0 M : MachineState} {top x P0 : Word} {regs : Reg → Word}
    {ps : List (Word × BitVec 16)} {c : Nat}
    (hF0 : env.Frame top (SretVecOut regs m) M0 M) (hnx0 : (env.next M0).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hPm : (env.next m).toNat ≤ P0.toNat) (hA : ArrayAt 16 PairAt M0 P0 ps) (hc : c < ps.length)
    (hx : x.toNat = P0.toNat + 16 * c) (hP : P0.toNat + 16 * ps.length ≤ (env.next M0).toNat)
    (hP8 : P0.toNat % 8 = 0) :
    M.getMem x = ps[c].1 ∧ M.getHalfword (x + 8#64) = ps[c].2 := by
  have hlay := env.layout
  have hlt := (env.next M0).isLt
  have ea := GroupByWordB.pos_addr (P := P0) (c := c) (by omega)
  have e0 : (P0 + BitVec.ofNat 64 (16 * c)).toNat = P0.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ex : x = P0 + BitVec.ofNat 64 (16 * c) := BitVec.eq_of_toNat_eq (by rw [e0, hx])
  subst ex
  obtain ⟨h1, h2⟩ := hA c hc
  have hsep : ∀ a : Word, P0.toNat ≤ a.toNat → a.toNat < P0.toNat + 16 * ps.length →
      M.getMem a = M0.getMem a := fun a ha1 ha2 =>
    hF0.getMem_below_next hnx0 (by omega) fun ho => by
      unfold SretVecOut InRange at ho
      simp only [Layouts.Vec.byteSize] at ho
      rcases hown.1 with h | h <;> omega
  refine ⟨by rw [hsep _ (by omega) (by omega)]; exact h1, ?_⟩
  rw [← h2]
  simp only [MachineState.getHalfword, CountingSortPairsB.align_self (by rw [ea]; omega)]
  rw [hsep _ (by rw [ea]; omega) (by rw [ea]; omega)]

/-! ## `GrpF` kept and changed -/

theorem membersF_left {M : MachineState} {B : Word} {gs0 gs1 : List (Word × List (BitVec 16))}
    (h : MembersF M B (gs0 ++ gs1)) : MembersF M B gs0 := fun j hj => by
  have := h j (by simp only [List.length_append]; omega)
  simpa [List.getElem_append_left hj] using this

/-- **`GrpF` kept** by a memory that keeps every group's four words (the groups moved from `B` to `B1`) and
    positions. -/
theorem grpF_of {M X : MachineState} {B B1 : Word} {gs : List (Word × List (BitVec 16))} (h : GrpF M B gs)
    (hw : ∀ j, j < gs.length → X.getMem (B1 + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) ∧
      ptrG X B1 j = ptrG M B j ∧ capG X B1 j = capG M B j ∧ lenG X B1 j = lenG M B j)
    (hp : ∀ j, j < gs.length → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t))) :
    GrpF X B1 gs := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := h1 j hj
    obtain ⟨e0, e1, -, e3⟩ := hw j hj
    refine ⟨by rw [e0]; exact a1, by rw [e3]; exact a2, fun t ht => ?_⟩
    rw [e1, hp j hj t (by omega)]
    exact a3 t ht
  · obtain ⟨-, e1, e2, -⟩ := hw j (by omega)
    obtain ⟨-, f1, -, -⟩ := hw (gs.length - 1) (by omega)
    rw [e1, e2, f1]
    exact h2 j hj

/-- **`GrpF` with a group `g` appended** at index `gs.length`: the others' words and positions kept, the new one's
    word, count and positions `g`'s, its buffer above the others'. -/
theorem grpF_snoc {M X : MachineState} {B : Word} {gs : List (Word × List (BitVec 16))}
    {g : Word × List (BitVec 16)} (h : MembersF M B gs)
    (hw : ∀ j, j < gs.length → X.getMem (B + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) ∧
      ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j)
    (hp : ∀ j, j < gs.length → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)))
    (hw' : X.getMem (B + BitVec.ofNat 64 (32 * gs.length)) = g.1) (hl : lenG X B gs.length = g.2.length)
    (hlp : ∀ t (ht : t < g.2.length), X.getHalfword (ptrG X B gs.length + BitVec.ofNat 64 (2 * t)) = g.2[t])
    (ho : ∀ j, j < gs.length → capG M B j = 0 ∨ (ptrG M B j).toNat + 2 * capG M B j ≤ (ptrG X B gs.length).toNat) :
    GrpF X B (gs ++ [g]) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨a1, a2, a3⟩ := h j hj
      obtain ⟨e0, e1, -, e3⟩ := hw j hj
      simp only [List.getElem_append_left hj]
      refine ⟨by rw [e0]; exact a1, by rw [e3]; exact a2, fun t ht => ?_⟩
      rw [e1, hp j hj t (by omega)]
      exact a3 t ht
    · simp only [List.getElem_concat_length]
      exact ⟨hw', hl, hlp⟩
  · simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at hj ⊢
    obtain ⟨-, e1, e2, -⟩ := hw j (by omega)
    rw [e1, e2]
    exact ho j (by omega)

/-- **`GrpF` with the last group changed** to `g'`: the others' words and positions kept, the last's word, count and
    positions `g'`'s, its buffer above the others'. -/
theorem grpF_last {M X : MachineState} {B : Word} {gs0 : List (Word × List (BitVec 16))}
    {g g' : Word × List (BitVec 16)} (h : GrpF M B (gs0 ++ [g]))
    (hw : ∀ j, j < gs0.length → X.getMem (B + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) ∧
      ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j)
    (hp : ∀ j, j < gs0.length → ∀ t, t < lenG M B j →
      X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)))
    (hw' : X.getMem (B + BitVec.ofNat 64 (32 * gs0.length)) = g'.1) (hl : lenG X B gs0.length = g'.2.length)
    (hlp : ∀ t (ht : t < g'.2.length), X.getHalfword (ptrG X B gs0.length + BitVec.ofNat 64 (2 * t)) = g'.2[t])
    (ho : ∀ j, j < gs0.length →
      capG M B j = 0 ∨ (ptrG M B j).toNat + 2 * capG M B j ≤ (ptrG X B gs0.length).toNat) :
    GrpF X B (gs0 ++ [g']) :=
  grpF_snoc (membersF_left h.1) hw hp hw' hl hlp ho


/-! ## The loop body's changes -/

/-- **Everything `GrpF` reads lies in the heap below `NEXT`**: a memory that keeps it keeps `GrpF` and every group's
    words. -/
theorem grpF_below {env : Env} {M0 M X : MachineState} {B C n : Word} {gs : List (Word × List (BitVec 16))}
    (hG : Grp env M0 M B C n) (hn : n.toNat = gs.length) (hD : GrpF M B gs)
    (hk : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) :
    GrpF X B gs ∧ ∀ j, j < n.toNat → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j := by
  obtain ⟨g1, -, g3, -, g5, -⟩ := hG
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · have : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨grpF_nil X B, fun j hj => absurd hj (by omega)⟩
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ j, j < n.toNat → X.getMem (B + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) ∧
      ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j := fun j hj => by
    have e0 : (B + BitVec.ofNat 64 (32 * j)).toNat = B.toNat + 32 * j := toNat_add_ofNat (by omega)
    have e8 := ea j hj 8 (by omega)
    have e16 := ea j hj 16 (by omega)
    have e24 := ea j hj 24 (by omega)
    unfold ptrG capG lenG
    exact ⟨hk _ (by omega) (by omega), hk _ (by omega) (by omega), by rw [hk _ (by omega) (by omega)],
      by rw [hk _ (by omega) (by omega)]⟩
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG M B j → X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) =
      M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) := fun j hj t ht => by
    obtain ⟨k1, -, k3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
    unfold Env.Live at p2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    have hal := toNat_alignToDword (ptrG M B j + BitVec.ofNat 64 (2 * t))
    unfold ptrG at et hal ⊢
    simp only [MachineState.getHalfword]
    rw [hk _ (by omega) (by omega)]
  exact ⟨grpF_of hD (fun j hj => hw j (by omega)) (fun j hj => hp j (by omega)), fun j hj => (hw j hj).2⟩

/-- **A position's store into the last group with room** (at its count `l < cap`): `GrpF`, `NEXT`, the last group's
    pointer, count and capacity kept, the new position read back. -/
theorem grpF_store {env : Env} {M0 M : MachineState} {B C n : Word} {gs : List (Word × List (BitVec 16))}
    {h : BitVec 16} (hG : Grp env M0 M B C n) (hn : n.toNat = gs.length) (hD : GrpF M B gs) (h0 : 0 < n.toNat)
    (hlt : lenG M B (n.toNat - 1) < capG M B (n.toNat - 1)) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) :
    let a := ptrG M B (n.toNat - 1) + BitVec.ofNat 64 (2 * lenG M B (n.toNat - 1))
    let X := M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h)
    GrpF X B gs ∧ env.next X = env.next M ∧ X.getHalfword a = h ∧
      ptrG X B (n.toNat - 1) = ptrG M B (n.toNat - 1) ∧ lenG X B (n.toNat - 1) = lenG M B (n.toNat - 1) ∧
      capG X B (n.toNat - 1) = capG M B (n.toNat - 1) ∧ (env.next M0).toNat ≤ (alignToDword a).toNat ∧
      (alignToDword a).toNat < (env.next M).toNat := by
  intro a X
  have hlay := env.layout
  obtain ⟨g1, -, g3, -, g5, g6⟩ := hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  obtain ⟨d1, d2⟩ := hD
  rw [← hn] at d2
  obtain ⟨k1, -, k3, k4⟩ := g5 _ (Nat.sub_lt h0 Nat.one_pos)
  unfold lenG capG at hlt
  obtain ⟨p1, p2, p8⟩ := k1.resolve_left (by omega)
  unfold Env.Live at p2
  obtain ⟨i1, -, i3⟩ := (g6 _ (Nat.sub_lt h0 Nat.one_pos)).resolve_left (by omega)
  have ea : (a).toNat = (ptrG M B (n.toNat - 1)).toNat + 2 * lenG M B (n.toNat - 1) :=
    toNat_add_ofNat (by unfold ptrG lenG; have := (env.next M).isLt; omega)
  have hal := toNat_alignToDword a
  have hoff := byteOffset_eq_toNat_mod a
  unfold ptrG lenG at ea
  have eB : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hwB : ∀ j, j < n.toNat → ∀ o, o < 32 → X.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
      M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun j hj o ho =>
    MachineState.getMem_setMem_ne (ne_of_toNat (by rw [eB j hj o ho]; omega))
  have hw : ∀ j, j < n.toNat → X.getMem (B + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) ∧
      ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j := fun j hj => by
    have e0 : (B + BitVec.ofNat 64 (32 * j)).toNat = B.toNat + 32 * j := toNat_add_ofNat (by omega)
    unfold ptrG capG lenG
    exact ⟨MachineState.getMem_setMem_ne (ne_of_toNat (by rw [e0]; omega)), hwB j hj 16 (by omega),
      by rw [hwB j hj 8 (by omega)], by rw [hwB j hj 24 (by omega)]⟩
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG M B j → X.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) =
      M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) := fun j hj t ht => by
    obtain ⟨q1, -, q3, q4⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨-, q2, -⟩ := q1.resolve_left hc0
    unfold Env.Live at q2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    unfold ptrG at et ⊢
    refine half_keep2 (by omega) (by omega) (ne_of_toNat ?_)
    by_cases hjl : j = n.toNat - 1
    · subst hjl; omega
    · have ho := d2 j (by omega)
      unfold capG ptrG at ho
      rcases ho with ho | ho
      · omega
      · omega
  have hl1 := hw _ (Nat.sub_lt h0 Nat.one_pos)
  exact ⟨grpF_of ⟨d1, by rw [← hn]; exact d2⟩ (fun j hj => hw j (by omega)) (fun j hj => hp j (by omega)),
    Tactic.next_setMem (ne_of_toNat (by omega)), half_store2, hl1.2.1, hl1.2.2.2, hl1.2.2.1, by omega, by omega⟩

/-- **The last group's count stored** (`same302`): the position at its old count, `h`, appended to its positions. -/
theorem grpF_len {env : Env} {M0 M : MachineState} {B C n l : Word} {gs0 : List (Word × List (BitVec 16))}
    {w : Word} {pos : List (BitVec 16)} {h : BitVec 16} (hG : Grp env M0 M B C n) (hn : n.toNat = gs0.length + 1)
    (hD : GrpF M B (gs0 ++ [(w, pos)])) (hl : l.toNat = lenG M B (n.toNat - 1) + 1)
    (hlc : l.toNat ≤ capG M B (n.toNat - 1))
    (hh : M.getHalfword (ptrG M B (n.toNat - 1) + BitVec.ofNat 64 (2 * lenG M B (n.toNat - 1))) = h) :
    GrpF (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B (gs0 ++ [(w, pos ++ [h])]) := by
  have h0 : 0 < n.toNat := by omega
  obtain ⟨g1, -, g3, -, g5, g6⟩ := hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have ea : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e24 := ea (n.toNat - 1) (by omega) 24 (by omega)
  have hw : ∀ j, j < n.toNat → ∀ o, o < 32 → o ≠ 24 →
      (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getMem
        (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) :=
    fun j hj o ho h24 => MachineState.getMem_setMem_ne (ne_of_toNat (by
      rw [ea j hj o ho]; change ¬(B.toNat + 32 * j + o = (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64).toNat)
      rw [e24]; omega))
  have hw0 : ∀ j, j < n.toNat → (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getMem
      (B + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) := fun j hj => by
    have e0 : (B + BitVec.ofNat 64 (32 * j)).toNat = B.toNat + 32 * j := toNat_add_ofNat (by omega)
    exact MachineState.getMem_setMem_ne (ne_of_toNat (by
      rw [e0]; change ¬(B.toNat + 32 * j = (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64).toNat)
      rw [e24]; omega))
  have hw24 : ∀ j, j + 1 < n.toNat →
      (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getMem (B + BitVec.ofNat 64 (32 * j) + 24#64) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + 24#64) := fun j hj =>
    MachineState.getMem_setMem_ne (ne_of_toNat (by
      have := ea j (by omega) 24 (by omega); change _ = _ → False at *; rw [e24]
      change ¬((B + BitVec.ofNat 64 (32 * j) + 24#64).toNat = _); rw [this]; omega))
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG M B j →
      (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l).getHalfword
        (ptrG M B j + BitVec.ofNat 64 (2 * t)) = M.getHalfword (ptrG M B j + BitVec.ofNat 64 (2 * t)) :=
    fun j hj t ht => inner_half_keep (g6 j hj) (g5 j hj) (Nat.lt_of_lt_of_le ht (g5 j hj).2.2.1)
      (by rw [e24]; omega) (by rw [e24]; omega)
  have hrd : lenG (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B (n.toNat - 1) = l.toNat := by
    unfold lenG; rw [MachineState.getMem_setMem_eq]
  have hptr : ∀ j, j < n.toNat → ptrG (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B j =
      ptrG M B j := fun j hj => hw j hj 16 (by omega) (by omega)
  have hcap : ∀ j, j < n.toNat → capG (M.setMem (B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 24#64) l) B j =
      capG M B j := fun j hj => by unfold capG; rw [hw j hj 8 (by omega) (by omega)]
  obtain ⟨d1, d2⟩ := hD
  have hn1 : n.toNat - 1 = gs0.length := by omega
  have hlast := d1 gs0.length (by simp)
  simp only [List.getElem_concat_length] at hlast
  obtain ⟨l0, l1, l2⟩ := hlast
  rw [hn1] at hl hlc hh hrd hptr hcap hw0 hp hw24 ⊢
  refine grpF_last ⟨d1, d2⟩ (fun j hj => ⟨hw0 j (by omega), hptr j (by omega), hcap j (by omega),
    by unfold lenG; rw [hw24 j (by omega)]⟩) (fun j hj t ht => hp j (by omega) t ht) ?_ ?_ ?_ ?_
  · rw [hw0 _ (by omega)]; exact l0
  · rw [hrd, hl, l1]; simp
  · intro t ht
    simp only [List.length_append, List.length_singleton] at ht
    rw [hptr _ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · rw [hp _ (by omega) t (by omega), List.getElem_append_left ht]; exact l2 t ht
    · simp only [List.getElem_concat_length]
      rw [← l1, ← hh]
      unfold ptrG
      exact inner_half_keep (e := B + BitVec.ofNat 64 (32 * gs0.length)) (g6 _ (by omega)) (g5 _ (by omega))
        (by have h := hlc; rw [hl] at h; unfold capG lenG at h; unfold lenG; omega) (by rw [← hn1, e24]; omega)
        (by rw [← hn1, e24]; omega)
  · intro j hj
    rw [hptr _ (by omega)]
    have := d2 j (by simp; omega)
    simpa using this

/-- **The last group's positions moved by its `grow_one`**: the memory below `NEXT` kept but the last group's
    capacity and pointer, its positions' bytes copied to the fresh buffer, its count kept. -/
theorem grpF_inner {env : Env} {M0 M X : MachineState} {B C n : Word} {gs0 : List (Word × List (BitVec 16))}
    {g : Word × List (BitVec 16)} (hG : Grp env M0 M B C n) (hn : n.toNat = gs0.length + 1)
    (hD : GrpF M B (gs0 ++ [g]))
    (hkeep : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat →
      a ≠ B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 8#64 → a ≠ B + BitVec.ofNat 64 (32 * (n.toNat - 1)) + 16#64 →
      X.getMem a = M.getMem a)
    (hP' : (env.next M).toNat ≤ (ptrG X B (n.toNat - 1)).toNat)
    (hP'2 : (ptrG X B (n.toNat - 1)).toNat + 2 * capG M B (n.toNat - 1) + 2 < 2 ^ 64)
    (hb : ∀ k, k < capG M B (n.toNat - 1) * 2 →
      X.getByte (ptrG X B (n.toNat - 1) + BitVec.ofNat 64 k) = M.getByte (ptrG M B (n.toNat - 1) + BitVec.ofNat 64 k))
    (hlenX : lenG X B (n.toNat - 1) = lenG M B (n.toNat - 1)) (hP'e : (ptrG X B (n.toNat - 1)).toNat % 2 = 0) :
    GrpF X B (gs0 ++ [g]) := by
  have h0 : 0 < n.toNat := by omega
  obtain ⟨g1, -, g3, -, g5, g6⟩ := hG
  obtain ⟨hB1, hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have eB : ∀ j, j < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have l8 := eB (n.toNat - 1) (by omega) 8 (by omega)
  have l16 := eB (n.toNat - 1) (by omega) 16 (by omega)
  have hw0 : ∀ j, j < n.toNat → X.getMem (B + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) :=
    fun j hj => by
      have e0 : (B + BitVec.ofNat 64 (32 * j)).toNat = B.toNat + 32 * j := toNat_add_ofNat (by omega)
      exact hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
        (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))
  have hw : ∀ j, j + 1 < n.toNat → ptrG X B j = ptrG M B j ∧ capG X B j = capG M B j ∧ lenG X B j = lenG M B j :=
    fun j hj => by
      have f8 := eB j (by omega) 8 (by omega)
      have f16 := eB j (by omega) 16 (by omega)
      have f24 := eB j (by omega) 24 (by omega)
      unfold ptrG capG lenG
      exact ⟨hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
          (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega)),
        by rw [hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
          (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))],
        by rw [hkeep _ (by omega) (by omega) (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
          (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))]⟩
  have hpos : ∀ j, j < n.toNat → ∀ t, t < lenG M B j → ∀ a : Word, a.toNat = (ptrG M B j).toNat + 2 * t →
      (alignToDword a).toNat ≥ 0x10000000 ∧ (alignToDword a).toNat < (env.next M).toNat ∧
      ((alignToDword a).toNat + 8 ≤ B.toNat ∨ B.toNat + C.toNat * 32 ≤ (alignToDword a).toNat) :=
      fun j hj t ht a ha => by
    obtain ⟨q1, -, q3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := q1.resolve_left hc0
    unfold Env.Live at p2
    obtain ⟨-, -, i3⟩ := (g6 j hj).resolve_left hc0
    have hal := toNat_alignToDword a
    unfold ptrG at ha
    omega
  obtain ⟨k1, -, k3, k4⟩ := g5 _ (Nat.sub_lt h0 Nat.one_pos)
  obtain ⟨d1, d2⟩ := id hD
  have hn1 : n.toNat - 1 = gs0.length := by omega
  have hlast := d1 gs0.length (by simp)
  simp only [List.getElem_concat_length] at hlast
  obtain ⟨m0, m1, m2⟩ := hlast
  refine grpF_last hD (fun j hj => ⟨hw0 j (by omega), hw j (by omega)⟩) (fun j hj t ht => ?_) ?_ ?_
    (fun t ht => ?_) (fun j hj => ?_)
  · obtain ⟨q1, -, q3, -⟩ := g5 j (by omega)
    have ht' := ht
    unfold lenG at ht'
    obtain ⟨-, q2, -⟩ := q1.resolve_left (by omega)
    unfold Env.Live at q2
    have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
    obtain ⟨a1, a2, a3⟩ := hpos j (by omega) t ht _ et
    simp only [MachineState.getHalfword]
    rw [hkeep _ a1 a2 (ne_of_toNat (by change ¬(_ = (B + _ + 8#64).toNat); rw [l8]; omega))
      (ne_of_toNat (by change ¬(_ = (B + _ + 16#64).toNat); rw [l16]; omega))]
  · rw [hw0 _ (by omega)]; exact m0
  · rw [← hn1, hlenX, hn1]; exact m1
  · rw [← m2 t ht, ← hn1]
    have ht' : t < lenG M B (n.toNat - 1) := by rw [hn1, m1]; exact ht
    have hlc : lenG M B (n.toNat - 1) ≤ capG M B (n.toNat - 1) := k3
    unfold lenG at ht' hlc
    unfold capG at hlc hP'2 hb
    unfold ptrG at hP' hP'2 hP'e hb ⊢
    obtain ⟨-, q2, q8⟩ := k1.resolve_left (by omega)
    unfold Env.Live at q2
    rw [half_bytes (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega),
      add_one_even (by omega), hb _ (by omega), hb _ (by omega), ← add_one_even (by omega),
      ← half_bytes (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
  · obtain ⟨q1, -, -, -⟩ := g5 j (by omega)
    rcases q1 with h | ⟨-, q2, -⟩
    · exact .inl h
    · unfold Env.Live at q2
      rw [← hn1]
      exact .inr (by unfold ptrG at hP'; unfold ptrG capG; omega)

/-- **The groups moved by a grow** of their buffer from `B` (full, `C` groups) to `B1`, whose first `32 C` bytes are
    `B`'s, the memory below `NEXT` (every group's positions) kept: `GrpF` at `B1`, the groups' pointers and capacities
    as at `B`. -/
theorem grpF_moved {env : Env} {M0 M X : MachineState} {B C n B1 : Word} {gs : List (Word × List (BitVec 16))}
    (hG : Grp env M0 M B C n) (hn : n.toNat = gs.length) (hD : GrpF M B gs) (hnC : n.toNat = C.toNat)
    (hB18 : B1.toNat % 8 = 0) (hB1 : B1.toNat + C.toNat * 32 < 2 ^ 64)
    (hb : ∀ k, k < C.toNat * 32 → X.getByte (B1 + BitVec.ofNat 64 k) = M.getByte (B + BitVec.ofNat 64 k))
    (hk : ∀ a : Word, 0x10000000 ≤ a.toNat → a.toNat < (env.next M).toNat → X.getMem a = M.getMem a) :
    GrpF X B1 gs ∧ ∀ j, j < n.toNat → ptrG X B1 j = ptrG M B j ∧ capG X B1 j = capG M B j := by
  obtain ⟨g1, -, g3, -, g5, -⟩ := id hG
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · have : gs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨grpF_nil X B1, fun j hj => absurd hj (by omega)⟩
  obtain ⟨hB1', hB2, hB8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hB2
  have hmv : ∀ j, j < n.toNat → ∀ o, o < 32 → o % 8 = 0 →
      X.getMem (B1 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
        M.getMem (B + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun j hj o ho ho8 => by
    rw [elem_word, elem_word]
    exact word_moved (N := C.toNat * 32) hb hB8 hB18 (by omega) hB1 (by omega) (by omega)
  have hw : ∀ j, j < n.toNat → X.getMem (B1 + BitVec.ofNat 64 (32 * j)) = M.getMem (B + BitVec.ofNat 64 (32 * j)) ∧
      ptrG X B1 j = ptrG M B j ∧ capG X B1 j = capG M B j ∧ lenG X B1 j = lenG M B j := fun j hj => by
    have h0 := hmv j hj 0 (by omega) rfl
    rw [BitVec.add_zero, BitVec.add_zero] at h0
    unfold ptrG capG lenG
    exact ⟨h0, hmv j hj 16 (by omega) rfl, by rw [hmv j hj 8 (by omega) rfl], by rw [hmv j hj 24 (by omega) rfl]⟩
  refine ⟨grpF_of hD (fun j hj => hw j (by omega)) fun j hj t ht => ?_, fun j hj => ⟨(hw j hj).2.1, (hw j hj).2.2.1⟩⟩
  obtain ⟨k1, -, k3, -⟩ := g5 j (by omega)
  unfold lenG at ht
  have hc0 : (M.getMem (B + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
  obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
  unfold Env.Live at p2
  have et : (ptrG M B j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG M B j).toNat + 2 * t :=
    toNat_add_ofNat (by unfold ptrG; have := (env.next M).isLt; omega)
  have hal := toNat_alignToDword (ptrG M B j + BitVec.ofNat 64 (2 * t))
  unfold ptrG at et hal ⊢
  simp only [MachineState.getHalfword]
  rw [hk _ (by omega) (by omega)]

/-- **A new group pushed with room** at `X + 32 n` (its word `w`, capacity `1`, the buffer `blk`, count `1`) and the
    groups' count stored at `top - 96`: `GrpF` with the group `(w, [blk's position])` appended. -/
theorem grpF_push {env : Env} {M0 Y : MachineState} {top X C n blk w : Word} {gs : List (Word × List (BitVec 16))}
    (hG : Grp env M0 Y X C n) (hn : n.toNat = gs.length) (hD : GrpF Y X gs) (hlt : n.toNat < C.toNat)
    (hk8 : blk.toNat % 8 = 0) (hk2 : blk.toNat + 2 ≤ (env.next Y).toNat)
    (hap : blk.toNat + 2 ≤ X.toNat ∨ X.toNat + C.toNat * 32 ≤ blk.toNat)
    (ho : ∀ j, j < n.toNat → capG Y X j = 0 ∨ (ptrG Y X j).toNat + 2 * capG Y X j ≤ blk.toNat)
    (hnY : (env.next Y).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) :
    let F := (((((Y.setMem (X + BitVec.ofNat 64 (32 * n.toNat)) w).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 8#64) 1#64).setMem (X + BitVec.ofNat 64 (32 * n.toNat) + 16#64) blk).setMem
      (X + BitVec.ofNat 64 (32 * n.toNat) + 24#64) 1#64).setMem (top + 18446744073709551520#64) (n + 1#64))
    GrpF F X (gs ++ [(w, [Y.getHalfword blk])]) := by
  intro F
  have hlay := env.layout
  obtain ⟨g1, g2, g3, -, g5, g6⟩ := hG
  obtain ⟨hX1, hX2, hX8⟩ := g3.resolve_left (by omega)
  unfold Env.Live at hX2
  have t96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have ea : ∀ j, j ≤ n.toNat → ∀ o, o < 32 → (X + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o).toNat =
      X.toNat + 32 * j + o := fun j hj o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e0 : (X + BitVec.ofNat 64 (32 * n.toNat)).toNat = X.toNat + 32 * n.toNat := toNat_add_ofNat (by omega)
  have e8 := ea n.toNat le_rfl 8 (by omega)
  have e16 := ea n.toNat le_rfl 16 (by omega)
  have e24 := ea n.toNat le_rfl 24 (by omega)
  have hrd : ∀ a : Word, (a.toNat + 8 ≤ X.toNat + 32 * n.toNat ∨ X.toNat + 32 * n.toNat + 32 ≤ a.toNat) →
      a.toNat + 8 ≤ top.toNat - 96 → F.getMem a = Y.getMem a := fun a h1 h2 => by
    show MachineState.getMem (MachineState.setMem _ _ _) a = _
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  have hr0 : F.getMem (X + BitVec.ofNat 64 (32 * n.toNat)) = w := by
    show MachineState.getMem (MachineState.setMem _ _ _) _ = _
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
  have hrdn : ∀ o, o < 32 → o % 8 = 0 → o ≠ 0 →
      F.getMem (X + BitVec.ofNat 64 (32 * n.toNat) + BitVec.ofNat 64 o) =
        if o = 8 then 1#64 else if o = 16 then blk else 1#64 := fun o ho ho8 h0 => by
    have eo := ea n.toNat le_rfl o ho
    show MachineState.getMem (MachineState.setMem _ _ _) _ = _
    rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
    rcases (by omega : o = 8 ∨ o = 16 ∨ o = 24) with rfl | rfl | rfl
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]; rfl
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]; rfl
    · rw [MachineState.getMem_setMem_eq]; rfl
  have hl1 : lenG F X n.toNat = 1 := by unfold lenG; rw [hrdn 24 (by omega) rfl (by omega)]; rfl
  have hp1 : ptrG F X n.toNat = blk := by unfold ptrG; rw [hrdn 16 (by omega) rfl (by omega)]; rfl
  have hw : ∀ j, j < n.toNat → F.getMem (X + BitVec.ofNat 64 (32 * j)) = Y.getMem (X + BitVec.ofNat 64 (32 * j)) ∧
      ptrG F X j = ptrG Y X j ∧ capG F X j = capG Y X j ∧ lenG F X j = lenG Y X j := fun j hj => by
    have f0 : (X + BitVec.ofNat 64 (32 * j)).toNat = X.toNat + 32 * j := toNat_add_ofNat (by omega)
    have f8 := ea j (by omega) 8 (by omega)
    have f16 := ea j (by omega) 16 (by omega)
    have f24 := ea j (by omega) 24 (by omega)
    unfold ptrG capG lenG
    exact ⟨hrd _ (by omega) (by omega), hrd _ (by omega) (by omega), by rw [hrd _ (by omega) (by omega)],
      by rw [hrd _ (by omega) (by omega)]⟩
  have hp : ∀ j, j < n.toNat → ∀ t, t < lenG Y X j → F.getHalfword (ptrG Y X j + BitVec.ofNat 64 (2 * t)) =
      Y.getHalfword (ptrG Y X j + BitVec.ofNat 64 (2 * t)) := fun j hj t ht => by
    obtain ⟨k1, -, k3, -⟩ := g5 j hj
    unfold lenG at ht
    have hc0 : (Y.getMem (X + BitVec.ofNat 64 (32 * j) + 8#64)).toNat ≠ 0 := by omega
    obtain ⟨p1, p2, p8⟩ := k1.resolve_left hc0
    unfold Env.Live at p2
    obtain ⟨-, -, i3⟩ := (g6 j hj).resolve_left hc0
    have et : (ptrG Y X j + BitVec.ofNat 64 (2 * t)).toNat = (ptrG Y X j).toNat + 2 * t :=
      toNat_add_ofNat (by unfold ptrG; have := (env.next Y).isLt; omega)
    have hal := toNat_alignToDword (ptrG Y X j + BitVec.ofNat 64 (2 * t))
    unfold ptrG at et hal ⊢
    simp only [MachineState.getHalfword]
    rw [hrd _ (by omega) (by omega)]
  have hhF : F.getHalfword blk = Y.getHalfword blk := by
    simp only [MachineState.getHalfword, CountingSortPairsB.align_self hk8]
    rw [hrd _ (by omega) (by omega)]
  refine grpF_snoc hD.1 (fun j hj => hw j (by omega)) (fun j hj => hp j (by omega)) (by rw [← hn]; exact hr0)
    (by rw [← hn, hl1]; rfl) (fun t ht => ?_) (fun j hj => by rw [← hn, hp1]; exact ho j (by omega))
  simp only [List.length_singleton, Nat.lt_one_iff] at ht
  subst ht
  rw [← hn, hp1, show BitVec.ofNat 64 (2 * 0) = 0#64 from rfl, BitVec.add_zero, hhF]
  rfl

end Rv64mc.Proof.Bytecode.GroupByWordW
