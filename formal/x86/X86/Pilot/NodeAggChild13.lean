module

public import X86.Pilot.NodeAggChild12

/-!
# `Node::__aggregate_with`: the children's loop, vectors through writes that miss them

`vecB_move`: a vector of 16-byte elements whose header is read at `v'` in `d'` (three words copied) and whose block's
bytes are kept: `VecAt`, its block's range and its elements. `deferB_move`: the same for a deferred claim (its
value's two words copied too). `elV_sameB`: elements through kept bytes; `elV2_words`: two elements from four words.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

theorem elV_sameB {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ u < 16 * n, d'.get? (p + BitVec.ofNat 64 u) = d.get? (p + BitVec.ofNat 64 u)) : elV d' p n = elV d p n := by
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.mp ht
  unfold word128
  have w : ∀ o, o ≤ 8 → word d' (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) =
      word d (p + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 o) := fun o ho => word_congr fun j hj => by
    rw [add3, add3]; exact h _ (by omega)
  have w0 := w 0 (by omega)
  rw [BitVec.add_zero] at w0
  rw [w0, w 8 (by omega)]

/-- Two elements from their four words. -/
theorem elV2_words {d d' : DataMem} {p p' : BitVec 64}
    (h : ∀ j < 4, word d' (p' + BitVec.ofNat 64 (8 * j)) = word d (p + BitVec.ofNat 64 (8 * j))) :
    elV d' p' 2 = elV d p 2 := by
  have a0 : word d' (p' + BitVec.ofNat 64 (16 * 0)) = word d (p + BitVec.ofNat 64 (16 * 0)) := h 0 (by omega)
  have a1 : word d' (p' + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 8) =
      word d (p + BitVec.ofNat 64 (16 * 0) + BitVec.ofNat 64 8) := by rw [add3, add3]; exact h 1 (by omega)
  have a2 : word d' (p' + BitVec.ofNat 64 (16 * 1)) = word d (p + BitVec.ofNat 64 (16 * 1)) := h 2 (by omega)
  have a3 : word d' (p' + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 8) =
      word d (p + BitVec.ofNat 64 (16 * 1) + BitVec.ofNat 64 8) := by rw [add3, add3]; exact h 3 (by omega)
  show [word128 d' (p' + BitVec.ofNat 64 (16 * 0)), word128 d' (p' + BitVec.ofNat 64 (16 * 1))] =
    [word128 d (p + BitVec.ofNat 64 (16 * 0)), word128 d (p + BitVec.ofNat 64 (16 * 1))]
  unfold word128
  rw [a1, a0, a3, a2]

variable [AllocModel]

/-- **A vector moved**: its header read at `v'` in `d'`, its block's bytes kept, its block apart from `v'`'s 24
bytes; the registry's entries kept. -/
theorem vecB_move {d d' : DataMem} {v v' : BitVec 64} (h : VecAt d v 16) (hh : HdrEq d v d' v') (hk : Kept d d')
    (hlv : ∀ q, live d' q = live d q) (hap : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * 16) v' 24)
    (hb : ∀ q, InRange (ptrAt d v) (blkAt d v 16) q → d'.get? q = d.get? q) :
    VecAt d' v' 16 ∧ blkR d' v' 16 = blkR d v 16 ∧ vecV d' v' = vecV d v := by
  refine ⟨vec_move h hh hk (fun _ => hlv _) hap, blkR_move hh, ?_⟩
  unfold vecV
  rw [hh.2.1, hh.2.2]
  refine elV_sameB fun u hu => ?_
  have hle := h.le
  have h0 : capAt d v ≠ 0 := by omega
  obtain ⟨-, -, -, hnw, -, -⟩ := h.own h0
  rw [show blkAt d v 16 = capAt d v * 16 by unfold blkAt; rw [ite_eq_right h0]] at hb
  exact hb _ (inR hnw (by omega))

/-- **A vector kept** through writes that miss its header and its block. -/
theorem vecB_keep {d d' : DataMem} {v : BitVec 64} (h : VecAt d v 16)
    (hh : ∀ j < 24, d'.get? (v + BitVec.ofNat 64 j) = d.get? (v + BitVec.ofNat 64 j)) (hk : Kept d d')
    (hlv : ∀ q, live d' q = live d q) (hb : ∀ q, InRange (ptrAt d v) (blkAt d v 16) q → d'.get? q = d.get? q) :
    VecAt d' v 16 ∧ blkR d' v 16 = blkR d v 16 ∧ vecV d' v = vecV d v := by
  have w : ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun j hj => by rw [add3]; exact hh _ (by omega)
  have w0 := w 0 (by omega)
  rw [BitVec.add_zero] at w0
  have hd : HdrEq d v d' v := ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩
  exact vecB_move h hd hk hlv (fun h0 => (h.own h0).2.2.2.2.2) hb

/-- **A deferred claim moved**: its five words read at `o'` in `d'`, its point's block's bytes kept. -/
theorem deferB_move {d d' : DataMem} {o o' : BitVec 64} {c : Defer} (h : DeferAt d o c)
    (hw : ∀ j < 5, word d' (o' + BitVec.ofNat 64 (8 * j)) = word d (o + BitVec.ofNat 64 (8 * j))) (hk : Kept d d')
    (hlv : ∀ q, live d' q = live d q) (hap : capAt d o ≠ 0 → Apart (ptrAt d o) (capAt d o * 16) o' 24)
    (hb : ∀ q, InRange (ptrAt d o) (blkAt d o 16) q → d'.get? q = d.get? q) :
    DeferAt d' o' c ∧ blkR d' o' 16 = blkR d o 16 := by
  have h0 := hw 0 (by omega)
  rw [show 8 * 0 = 0 from rfl, BitVec.add_zero, BitVec.add_zero] at h0
  have hd : HdrEq d o d' o' := ⟨h0, hw 1 (by omega), by unfold lenAt; rw [hw 2 (by omega)]⟩
  obtain ⟨hv, hbk, hvv⟩ := vecB_move h.1 hd hk hlv hap hb
  refine ⟨⟨hv, hvv.trans h.2.1, ?_⟩, hbk⟩
  rw [← h.2.2]
  have a3 : word d' (o' + 24#64) = word d (o + 24#64) := hw 3 (by omega)
  have a4 : word d' (o' + 24#64 + BitVec.ofNat 64 8) = word d (o + 24#64 + BitVec.ofNat 64 8) := by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add3, add3]; exact hw 4 (by omega)
  unfold word128
  rw [a4, a3]

end

end X86.Pilot.NodeAggChild
