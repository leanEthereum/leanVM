module

public import X86.Pilot.STHMove
public import X86.Pilot.STPushDefs

/-!
# `Hints::push`'s postcondition: the push onto a stream

`str_push`: a stream at `y` holding `es`, the entry's header words pushed onto its vector (`STPush.VPush`): the stream
holds `es` and the entry's elements, its blocks the new block, the old entries' and the entry's (each kept, and apart
from the old block, so from the new entries' headers).
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

theorem inRange_self {a : BitVec 64} {n t : Nat} (h : t < n) : InRange a n (a + BitVec.ofNat 64 t) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- The bytes of a range apart from another's lie outside it. -/
theorem notIn_of_sr {a : BitVec 64} {n : Nat} {O : BitVec 64 × Nat} (h : SR (a, n) O) (hN : NoWrap a n)
    (hO : O.2 ≠ 0 → NoWrap O.1 O.2) : ∀ t < n, ¬InRange O.1 O.2 (a + BitVec.ofNat 64 t) := fun t ht hin => by
  by_cases h0 : O.2 = 0
  · unfold InRange at hin
    omega
  · exact not_inRange_of_apart (h (by dsimp only; omega) h0) hN (hO h0) ht hin

theorem elem_of {d : DataMem} {p : BitVec 64} {w n : Nat} {L : List (List (BitVec 64))} (h : elems d p w n = L)
    {j : Nat} (hj : j < n) : some (elem d p w j) = L[j]? := by
  rw [← h]
  simp [elems, hj]

/-- A three-word element's words as a header. -/
theorem elem_words {d : DataMem} {p : BitVec 64} {j : Nat} {a b c : BitVec 64}
    (h : elem d p 3 j = [a, b, c]) : word d (p + BitVec.ofNat 64 (24 * j)) = a ∧
      ptrAt d (p + BitVec.ofNat 64 (24 * j)) = b ∧ lenAt d (p + BitVec.ofNat 64 (24 * j)) = c.toNat := by
  rw [elem3] at h
  simp only [List.cons.injEq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨h1, h2, by unfold lenAt; rw [h3]⟩

section
variable [AllocModel]

/-- The header words at `x`. -/
def hw3 (d : DataMem) (x : BitVec 64) : List (BitVec 64) :=
  [word d x, word d (x + BitVec.ofNat 64 8), word d (x + BitVec.ofNat 64 16)]

/-- **A push onto a stream**: the entry `e`'s header words pushed onto the stream's vector at `y`, the entry's and the
old entries' blocks kept and apart from the old block. -/
theorem str_push {d d' : DataMem} {y e : BitVec 64} {es : List (List V)} {X : BitVec 64 → Prop}
    (h : StrAt d y es) (he : VecAt d e 16) (vp : STPush.VPush y (hw3 d e) d d' X)
    (hb : ∀ r ∈ blkR d e 16 :: (List.range es.length).map (fun j => blkR d (sE d y j) 16),
      BK d d' r ∧ SR r (blkR d y 24)) :
    StrAt d' y (es ++ [vecV d e]) ∧ capAt d' y ≠ 0 ∧ sBlks d' y (es.length + 1) =
      (ptrAt d' y, capAt d' y * 24) :: ((List.range es.length).map (fun j => blkR d (sE d y j) 16) ++
        [blkR d e 16]) := by
  obtain ⟨hv, hn, hent⟩ := h
  obtain ⟨vV, vL, vE, vNb, -, -, -⟩ := vp
  rw [hn] at vL vE
  have hle := vV.le
  have hc : capAt d' y ≠ 0 := by omega
  obtain ⟨-, -, -, n4, -, -⟩ := vV.own hc
  have oN : (blkR d y 24).2 ≠ 0 → NoWrap (blkR d y 24).1 (blkR d y 24).2 := fun h0 => (own_of hv h0).2.1
  -- the new block's bytes: in the old block or not data memory
  have hnew : ∀ j ≤ es.length, ∀ t < 24, InRange (blkR d y 24).1 (blkR d y 24).2 (sE d' y j + BitVec.ofNat 64 t) ∨
      d.get? (sE d' y j + BitVec.ofNat 64 t) = none := fun j hj t ht => by
    have e1 : sE d' y j + BitVec.ofNat 64 t = ptrAt d' y + BitVec.ofNat 64 (24 * j + t) := by
      unfold sE
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e1]
    by_cases ho : InRange (ptrAt d y) (blkAt d y 24) (ptrAt d' y + BitVec.ofNat 64 (24 * j + t))
    · exact .inl ho
    · exact .inr (vNb _ (by omega) ho)
  -- a block apart from the old one misses every new entry's header
  have hap : ∀ {x : BitVec 64}, VecAt d x 16 → BK d d' (blkR d x 16) → SR (blkR d x 16) (blkR d y 24) →
      ∀ j ≤ es.length, capAt d x ≠ 0 → Apart (ptrAt d x) (capAt d x * 16) (sE d' y j) 24 :=
    fun {x} hx _ hs j hj h0 => by
      have hnz : (blkR d x 16).2 ≠ 0 := by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide)
      obtain ⟨m1, m2, -⟩ := own_of hx hnz
      have hO := notIn_of_sr hs m2 oN
      simp only [blkR, blkAt, h0, ↓reduceIte] at m1 m2 hO
      exact apart_new m1 m2 (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by decide))) (by decide) (hnew j hj) hO
  -- the entries' header words
  have hel : ∀ j < es.length, elem d' (ptrAt d' y) 3 j = elem d (ptrAt d y) 3 j := fun j hj => by
    have h1 := elem_of vE (Nat.lt_succ_of_lt hj)
    rw [List.getElem?_append_left (by simp [elems, hj])] at h1
    have h2 := elem_of (L := elems d (ptrAt d y) 3 es.length) rfl hj
    exact Option.some.inj (h1.trans h2.symm)
  have hwj : ∀ j < es.length, word d' (sE d' y j) = word d (sE d y j) ∧ ptrAt d' (sE d' y j) = ptrAt d (sE d y j) ∧
      lenAt d' (sE d' y j) = lenAt d (sE d y j) := fun j hj => by
    have := hel j hj
    rw [elem3 d (ptrAt d y) j] at this
    exact elem_words this
  have hwe : word d' (sE d' y es.length) = word d e ∧ ptrAt d' (sE d' y es.length) = ptrAt d e ∧
      lenAt d' (sE d' y es.length) = lenAt d e := by
    have h1 := elem_of vE (Nat.lt_succ_self _)
    rw [List.getElem?_append_right (by simp [elems]), show es.length - (elems d (ptrAt d y) 3 es.length).length = 0
      by simp [elems], List.getElem?_cons_zero] at h1
    exact elem_words (Option.some.inj h1)
  have hbE := hb _ List.mem_cons_self
  have hbj : ∀ j < es.length, BK d d' (blkR d (sE d y j) 16) ∧ SR (blkR d (sE d y j) 16) (blkR d y 24) :=
    fun j hj => hb _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  refine ⟨⟨vV, by rw [vL, List.length_append, List.length_singleton], fun j hj => ?_⟩, hc, ?_⟩
  · rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j es.length with hj' | hj'
    · obtain ⟨c, p, l⟩ := hwj j hj'
      obtain ⟨v1, v2⟩ := hent j hj'
      rw [List.getElem_append_left hj']
      exact ⟨vec_move v1 c p l (BM.of_bk (by decide) v1 (hbj j hj').1) (hap v1 (hbj j hj').1 (hbj j hj').2 j
        (Nat.le_of_lt hj')), (vecV_move v1 p l (hbj j hj').1).trans v2⟩
    · have e1 : j = es.length := by omega
      subst e1
      obtain ⟨c, p, l⟩ := hwe
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      exact ⟨vec_move he c p l (BM.of_bk (by decide) he hbE.1) (hap he hbE.1 hbE.2 _ (Nat.le_refl _)),
        vecV_move he p l hbE.1⟩
  · unfold sBlks
    rw [blk_of hc, show es.length + 1 = Nat.succ es.length from rfl, List.range_succ, List.map_append,
      List.map_singleton]
    congr 1
    congr 1
    · exact List.map_congr_left fun j hj => by
        obtain ⟨c, p, -⟩ := hwj j (List.mem_range.mp hj)
        exact blkR_eq c p 16
    · obtain ⟨c, p, -⟩ := hwe
      rw [blkR_eq c p 16]

end

end

end X86.Pilot.STHPush
