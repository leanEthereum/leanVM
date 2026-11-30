module

public import X86.Pilot.STHStr
public import X86.Pilot.STEModel2

/-!
# `Hints::extend`: an append onto a stream

`VApp y z k`: the `k` entries' headers of the stream at `z` appended to the stream at `y` (`grow_amortized` to room,
`memcpy`), `z`'s length set to zero. `str_app`: a stream at `y` holding `ys` and one at `z` holding `es`, apart, give
`y` holding `ys ++ es` (its blocks the new block, the old entries' and `z`'s entries', each kept and apart from the old
block, so from the new entries' headers) and `z` empty with its block.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

/-- **An append onto the vector at `y`** of the first `k` elements of the vector at `z`, from `d` to `d'`: still a
vector, its elements `d`'s with `z`'s appended, its block reallocated (`nb`), the registry otherwise kept; `z`'s length
zero; every byte outside both headers, the blocks, the registry and `X` as it was; data memory outside the old block
kept. -/
def VApp (y z : BitVec 64) (k : Nat) (d d' : DataMem) (X : BitVec 64 → Prop) : Prop :=
  VecAt d' y 24 ∧ lenAt d' y = lenAt d y + k ∧
    elems d' (ptrAt d' y) 3 (lenAt d y + k) = elems d (ptrAt d y) 3 (lenAt d y) ++ elems d (ptrAt d z) 3 k ∧
    (∀ i < capAt d' y * 24, ¬InRange (ptrAt d y) (blkAt d y 24) (ptrAt d' y + BitVec.ofNat 64 i) →
      d.get? (ptrAt d' y + BitVec.ofNat 64 i) = none) ∧
    (∀ a, (blkAt d y 24 ≠ 0 → a ≠ ptrAt d y) → (capAt d' y ≠ 0 → a ≠ ptrAt d' y) → live d' a = live d a) ∧
    word d' z = word d z ∧ ptrAt d' z = ptrAt d z ∧ lenAt d' z = 0 ∧
    SameOutside d d' (fun a => InRange y 24 a ∨ InRange z 24 a ∨ InRange (ptrAt d y) (blkAt d y 24) a ∨
      InRange (ptrAt d' y) (capAt d' y * 24) a ∨ InRange base size a ∨ X a) ∧
    KeptOut d d' (InRange (ptrAt d y) (blkAt d y 24))

/-- The entries' blocks of the streams at `y` (`n` entries). -/
def eB (d : DataMem) (y : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  (List.range n).map fun j => blkR d (sE d y j) 16

omit [AllocModel] in
theorem sBlks_eq (d : DataMem) (y : BitVec 64) (n : Nat) : sBlks d y n = blkR d y 24 :: eB d y n := rfl

/-- **An append onto a stream.** -/
theorem str_app {d d' : DataMem} {y z : BitVec 64} {ys es : List (List V)} {X : BitVec 64 → Prop}
    (hy : StrAt d y ys) (hz : StrAt d z es) (va : VApp y z es.length d d' X)
    (hb : ∀ r ∈ eB d y ys.length ++ eB d z es.length, BK d d' r ∧ SR r (blkR d y 24))
    (hzb : BK d d' (blkR d z 24)) :
    StrAt d' y (ys ++ es) ∧ sBlks d' y (ys ++ es).length = blkR d' y 24 :: (eB d y ys.length ++ eB d z es.length) ∧
      StrAt d' z [] ∧ sBlks d' z 0 = [blkR d z 24] := by
  obtain ⟨hv, hn, hent⟩ := hy
  obtain ⟨zv, zn, zent⟩ := hz
  obtain ⟨vV, vL, vE, vNb, -, cz, pz, lz, -, -⟩ := va
  rw [hn] at vL vE
  have hle := vV.le
  have oN : (blkR d y 24).2 ≠ 0 → NoWrap (blkR d y 24).1 (blkR d y 24).2 := fun h0 => (own_of hv h0).2.1
  -- the new block's bytes: in the old block or not data memory
  have hnew : ∀ j < ys.length + es.length, ∀ t < 24,
      InRange (blkR d y 24).1 (blkR d y 24).2 (sE d' y j + BitVec.ofNat 64 t) ∨
        d.get? (sE d' y j + BitVec.ofNat 64 t) = none := fun j hj t ht => by
    have e1 : sE d' y j + BitVec.ofNat 64 t = ptrAt d' y + BitVec.ofNat 64 (24 * j + t) := by
      unfold sE
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e1]
    by_cases ho : InRange (ptrAt d y) (blkAt d y 24) (ptrAt d' y + BitVec.ofNat 64 (24 * j + t))
    · exact .inl ho
    · exact .inr (vNb _ (by omega) ho)
  -- a block apart from the old one misses every new entry's header
  have hap : ∀ {x : BitVec 64}, VecAt d x 16 → SR (blkR d x 16) (blkR d y 24) →
      ∀ j < ys.length + es.length, capAt d x ≠ 0 → Apart (ptrAt d x) (capAt d x * 16) (sE d' y j) 24 :=
    fun {x} hx hs j hj h0 => by
      have hnz : (blkR d x 16).2 ≠ 0 := by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide)
      obtain ⟨m1, m2, -⟩ := own_of hx hnz
      have hO := notIn_of_sr hs m2 oN
      simp only [blkR, blkAt, h0, ↓reduceIte] at m1 m2 hO
      exact apart_new m1 m2 (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by decide))) (by decide) (hnew j hj) hO
  have hwj : ∀ j < ys.length, word d' (sE d' y j) = word d (sE d y j) ∧ ptrAt d' (sE d' y j) = ptrAt d (sE d y j) ∧
      lenAt d' (sE d' y j) = lenAt d (sE d y j) := fun j hj => by
    have h1 := elem_of vE (j := j) (by omega)
    rw [List.getElem?_append_left (by simp [elems, hj])] at h1
    have h2 := elem_of (L := elems d (ptrAt d y) 3 ys.length) rfl hj
    have := Option.some.inj (h1.trans h2.symm)
    rw [elem3 d (ptrAt d y) j] at this
    exact elem_words this
  have hwz : ∀ j < es.length, word d' (sE d' y (ys.length + j)) = word d (sE d z j) ∧
      ptrAt d' (sE d' y (ys.length + j)) = ptrAt d (sE d z j) ∧
      lenAt d' (sE d' y (ys.length + j)) = lenAt d (sE d z j) := fun j hj => by
    have h1 := elem_of vE (j := ys.length + j) (by omega)
    rw [List.getElem?_append_right (by simp [elems]), STPush.elems_len, Nat.add_sub_cancel_left] at h1
    have h2 := elem_of (L := elems d (ptrAt d z) 3 es.length) rfl hj
    have := Option.some.inj (h1.trans h2.symm)
    rw [elem3 d (ptrAt d z) j] at this
    exact elem_words this
  have hbj : ∀ j < ys.length, BK d d' (blkR d (sE d y j) 16) ∧ SR (blkR d (sE d y j) 16) (blkR d y 24) :=
    fun j hj => hb _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hbz : ∀ j < es.length, BK d d' (blkR d (sE d z j) 16) ∧ SR (blkR d (sE d z j) 16) (blkR d y 24) :=
    fun j hj => hb _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  have hc' : capAt d' z = capAt d z := by unfold capAt; rw [cz]
  refine ⟨⟨vV, by rw [vL, List.length_append], fun j hj => ?_⟩, ?_, ⟨⟨by rw [lz]; exact Nat.zero_le _,
    by rw [hc']; exact zv.capOk, fun h0 => ?_⟩, lz, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, ?_⟩
  · rw [List.length_append] at hj
    rcases Nat.lt_or_ge j ys.length with hj' | hj'
    · obtain ⟨c, p, l⟩ := hwj j hj'
      obtain ⟨v1, v2⟩ := hent j hj'
      rw [List.getElem_append_left hj']
      exact ⟨vec_move v1 c p l (BM.of_bk (by decide) v1 (hbj j hj').1) (hap v1 (hbj j hj').2 j (by omega)),
        (vecV_move v1 p l (hbj j hj').1).trans v2⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = ys.length + j' := ⟨j - ys.length, by omega⟩
      have hj2 : j' < es.length := by omega
      obtain ⟨c, p, l⟩ := hwz j' hj2
      obtain ⟨v1, v2⟩ := zent j' hj2
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ⟨vec_move v1 c p l (BM.of_bk (by decide) v1 (hbz j' hj2).1) (hap v1 (hbz j' hj2).2 _ (by omega)),
        (vecV_move v1 p l (hbz j' hj2).1).trans v2⟩
  · rw [sBlks_eq, List.length_append, eB, List.range_add, List.map_append, List.map_map]
    congr 2
    · exact List.map_congr_left fun j hj => by
        obtain ⟨c, p, -⟩ := hwj j (List.mem_range.mp hj)
        exact blkR_eq c p 16
    · exact List.map_congr_left fun j hj => by
        obtain ⟨c, p, -⟩ := hwz j (List.mem_range.mp hj)
        exact blkR_eq c p 16
  · rw [hc'] at h0 ⊢
    rw [pz]
    obtain ⟨o1, o2, -, o4, o5, o6⟩ := zv.own h0
    obtain ⟨k1, k2⟩ := BM.of_bk (by decide) zv hzb h0
    exact ⟨o1, by rw [k2]; exact o2, k1, o4, o5, o6⟩
  · show [blkR d' z 24] = [blkR d z 24]
    rw [blkR_eq cz pz]

end

end X86.Pilot.STE
