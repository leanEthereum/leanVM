module

public import X86.Pilot.NodeAggStepLists4
public import X86.Pilot.NodeAggWalks
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

/-!
# `Node::__aggregate_with`: a child's vectors moved into the lists' block

`w146` copies the frame's 48 bytes at 704 to the lists' block at `48 i`: the lists of children `< i + 1`
(`lists_add`), given its writes miss the earlier lists' headers and every list's block, and keep the registry.
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

variable [AllocModel]

/-- The new vectors' blocks apart from the lists' block. -/
theorem new_apB {m : MachineData} {d : DataMem} {B : BitVec 64} {n i : Nat} (hn : NewAt m d B n i)
    {x : BitVec 64 × Nat} (hx : x ∈ [blkR d (fa m 704) 64, blkR d (fa m 728) 64]) (h0 : x.2 ≠ 0) (hn0 : n ≠ 0) :
    Apart B (48 * n) x.1 x.2 := by
  have hs := hn.sep
  unfold ADCallees.Sep at hs
  rw [List.pairwise_cons] at hs
  exact hs.1 x (List.mem_append_right _ hx) (by show 48 * n ≠ 0; omega) h0

/-- The new vectors' blocks: data memory, not wrapping, apart from the registry, live. -/
theorem new_blk {m : MachineData} {d : DataMem} {B : BitVec 64} {n i : Nat} (hn : NewAt m d B n i) :
    ∀ r ∈ [blkR d (fa m 704) 64, blkR d (fa m 728) 64], r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      Apart r.1 r.2 base size ∧ live d r.1 = some r.2 := by
  have one : ∀ v ∈ [fa m 704, fa m 728], (blkR d v 64).2 ≠ 0 → Mapped d (blkR d v 64).1 (blkR d v 64).2 ∧
      NoWrap (blkR d v 64).1 (blkR d v 64).2 ∧ Apart (blkR d v 64).1 (blkR d v 64).2 base size ∧
      live d (blkR d v 64).1 = some (blkR d v 64).2 := fun v hv h0 => by
    obtain ⟨hvv, -⟩ := hn.vec v hv
    have hc : capAt d v ≠ 0 := fun e => h0 (by
      show blkAt d _ 64 = 0
      unfold blkAt; rw [ite_eq_left e])
    obtain ⟨-, a, b, c, e, -⟩ := hvv.own hc
    show Mapped d (ptrAt d _) (blkAt d _ 64) ∧ NoWrap (ptrAt d _) (blkAt d _ 64) ∧
      Apart (ptrAt d _) (blkAt d _ 64) base size ∧ live d (ptrAt d _) = some (blkAt d _ 64)
    unfold blkAt
    rw [ite_eq_right hc]
    exact ⟨b, c, e, a⟩
  intro r hr h0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact one _ (by simp) h0
  · exact one _ (by simp) h0

/-- A byte of the lists' block is in no list's block. -/
theorem inB_notIn {m : MachineData} {d : DataMem} {B : BitVec 64} {n i : Nat} (hl : ListsAt m d B n i)
    (hn : NewAt m d B n i) (_hn0 : n ≠ 0) {q : BitVec 64} (a : B.toNat ≤ q.toNat) (b : q.toNat < B.toNat + 48 * n) :
    ¬InAny (lBlks d B i ++ [blkR d (fa m 704) 64, blkR d (fa m 728) 64]) q := by
  rintro ⟨r, hr, hin⟩
  have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  have hs := hn.sep
  unfold ADCallees.Sep at hs
  rw [List.pairwise_cons] at hs
  have ap := hs.1 r hr (by show 48 * n ≠ 0; omega) h0
  have nw : NoWrap r.1 r.2 := by
    rcases List.mem_append.mp hr with hr | hr
    · exact (lists_blk hl r hr h0).2.1
    · exact (new_blk hn r hr h0).2.1
  dsimp only at ap
  unfold Apart at ap
  unfold NoWrap at nw
  rw [inRange_iff nw] at hin
  omega

/-- A byte data memory at the entry is in no list's block. -/
theorem old_notIn {m : MachineData} {d : DataMem} {B : BitVec 64} {n i : Nat} (hl : ListsAt m d B n i)
    (hn : NewAt m d B n i) {q : BitVec 64} (hq : (m.dmem.get? q).isSome) :
    ¬InAny (lBlks d B i ++ [blkR d (fa m 704) 64, blkR d (fa m 728) 64]) q := by
  rintro ⟨r, hr, hin⟩
  have hnew : ∀ t < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 t) = none := by
    rcases List.mem_append.mp hr with hr | hr
    · exact hl.new r hr
    · exact hn.new r hr
  exact notIn_new hnew hq hin

/-- **Child `i`'s two vectors moved into the lists' block**: the lists of children `< i + 1`. -/
theorem lists_add {m : MachineData} {d d' : DataMem} {B : BitVec 64} {n i : Nat} (hi : i < n)
    (hnw : NoWrap B (48 * n)) (hl : ListsAt m d B n i) (hn : NewAt m d B n i) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hk : Kept d d')
    (hY : ∀ q, Y q → ¬InRange B (48 * i) q ∧
      ¬InAny (lBlks d B i ++ [blkR d (fa m 704) 64, blkR d (fa m 728) 64]) q)
    (hlive : ∀ q, live d' q = live d q)
    (hw : ∀ o ∈ [0, 8, 16, 24, 32, 40], word d' (B + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 o) =
      word d (fa m 704 + BitVec.ofNat 64 o)) : ListsAt m d' B n (i + 1) := by
  have hL := lists_keep hl (Nat.le_of_lt hi) hnw hf hk
    (fun q hq => ⟨(hY q hq).1, fun ⟨r, hr, hin⟩ => (hY q hq).2 ⟨r, List.mem_append_left _ hr, hin⟩⟩)
    fun r _ _ => hlive r.1
  have hv : ∀ s o, s + o ∈ [0, 8, 16, 24, 32, 40] → word d' (lvA B i s + BitVec.ofNat 64 o) =
      word d (fa m 704 + BitVec.ofNat 64 (s + o)) := by
    intro s o h
    rw [lvA, add_ofNat_add B (48 * i) s, BitVec.add_assoc (B + BitVec.ofNat 64 (48 * i)), ← BitVec.ofNat_add]
    exact hw (s + o) h
  have h0 : HdrEq d (fa m 704) d' (lvA B i 0) := by
    refine ⟨?_, (hv 0 8 (by simp)).trans rfl, congrArg BitVec.toNat ((hv 0 16 (by simp)).trans rfl)⟩
    have := hv 0 0 (by simp)
    rw [BitVec.add_zero, Nat.add_zero, BitVec.add_zero] at this
    exact this
  have h24 : HdrEq d (fa m 728) d' (lvA B i 24) := by
    refine ⟨?_,
      (hv 24 8 (by simp)).trans (congrArg (word d) ((fa_add m 704 (24 + 8)).trans (fa_add m 728 8).symm)),
      congrArg BitVec.toNat ((hv 24 16 (by simp)).trans
        (congrArg (word d) ((fa_add m 704 (24 + 16)).trans (fa_add m 728 16).symm)))⟩
    have := hv 24 0 (by simp)
    rw [BitVec.add_zero, fa_add] at this
    exact this
  have hlB : lBlks d' B (i + 1) = lBlks d B i ++ [blkR d (fa m 704) 64, blkR d (fa m 728) 64] := by
    rw [lBlks_succ, lBlks_keep (Nat.le_of_lt hi) hnw hf fun q hq => (hY q hq).1, blkR_move h0, blkR_move h24]
  have hnw' := hnw
  unfold NoWrap at hnw'
  -- A new vector moved: `v` in the frame, `v'` in the lists' block at `48 i + s`.
  have mv : ∀ {v : BitVec 64} {s : Nat}, v ∈ [fa m 704, fa m 728] → blkR d v 64 ∈ [blkR d (fa m 704) 64,
      blkR d (fa m 728) 64] → s ≤ 24 → HdrEq d v d' (lvA B i s) →
      (VecAt d' (lvA B i s) 64 ∧ capAt d' (lvA B i s) = lenAt d' (lvA B i s)) ∧
        claimsV d' (lvA B i s) = claimsV d v := by
    intro v s hv' hb hs hh
    obtain ⟨hvv, hc⟩ := hn.vec v hv'
    refine ⟨⟨vec_move hvv hh hk (fun _ => hlive _) fun hc0 => ?_, by rw [capAt_move hh, hh.2.2]; exact hc⟩,
      claimsV_move hvv hh fun q hq => hf q fun hy => (hY q hy).2 ⟨_, List.mem_append_right _ hb, hq⟩⟩
    have hb0 : (blkR d v 64).2 ≠ 0 := by
      show blkAt d v 64 ≠ 0
      unfold blkAt; rw [ite_eq_right hc0]; omega
    have a := new_apB hn hb hb0 (by omega)
    have e : (blkR d v 64).2 = capAt d v * 64 := by
      show blkAt d v 64 = _
      unfold blkAt; rw [ite_eq_right hc0]
    have e1 : (blkR d v 64).1 = ptrAt d v := rfl
    rw [e, e1] at a
    unfold Apart at a
    unfold Apart lvA
    rw [toNat_add_ofNat _ _ (by omega)]
    exact a.elim (fun a => .inr (by omega)) fun a => .inl (by omega)
  obtain ⟨v0, c0⟩ := mv (by simp) (by simp) (by omega) h0
  obtain ⟨v24, c24⟩ := mv (by simp) (by simp) (by omega) h24
  refine ⟨fun j hj s hs => ?_, fun j hj => ?_, by rw [hlB]; exact hn.sep, fun r hr t ht => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hL.vec j hj s hs
    · have hs' : s = 0 ∨ s = 24 := by simpa using hs
      rcases hs' with rfl | rfl
      · exact v0
      · exact v24
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact hL.val j hj
    · rw [c0, c24]; exact hn.val
  · rw [hlB] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hl.new r hr t ht
    · exact hn.new r hr t ht

end

end X86.Pilot.NodeAggStepLists
