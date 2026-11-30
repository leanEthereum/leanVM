module

public import X86.Pilot.STHList

/-!
# `Hints::push`'s postcondition: vectors and entries through writes

`KB`: bytes kept; `BK`: a nonempty block's bytes and registry entry kept. A vector whose header words are read at a
new address, its block still data memory and its registry entry kept, is a vector there (`vec_move`), holding the
same elements or bytes when its block is kept (`vecV_move`, `bytes_move`); so are a stream (`str_move`) and a hints
entry (`ent_move`). `apart_new`: a range whose bytes are in an old block or were not data memory misses every mapped
range apart from the old block.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

/-- The `n` bytes at `a` kept. -/
def KB (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ k < n, d'.get? (a + BitVec.ofNat 64 k) = d.get? (a + BitVec.ofNat 64 k)

theorem word_at {d d' : DataMem} {x x' : BitVec 64} {n : Nat}
    (hw : ∀ k < n, d'.get? (x' + BitVec.ofNat 64 k) = d.get? (x + BitVec.ofNat 64 k)) {o : Nat} (ho : o + 8 ≤ n) :
    word d' (x' + BitVec.ofNat 64 o) = word d (x + BitVec.ofNat 64 o) :=
  word_shift fun k hk => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hw _ (by omega)

/-- A header's three words read at a new address. -/
theorem hdr_at {d d' : DataMem} {x x' : BitVec 64} {n : Nat}
    (hw : ∀ k < n, d'.get? (x' + BitVec.ofNat 64 k) = d.get? (x + BitVec.ofNat 64 k)) (hn : 24 ≤ n) :
    word d' x' = word d x ∧ ptrAt d' x' = ptrAt d x ∧ lenAt d' x' = lenAt d x := by
  refine ⟨?_, word_at hw (o := 8) (by omega), by unfold lenAt; rw [word_at hw (o := 16) (by omega)]⟩
  have := word_at hw (o := 0) (by omega)
  simpa only [BitVec.add_zero] using this

theorem shift_at {d d' : DataMem} {x x' : BitVec 64} {n : Nat}
    (hw : ∀ k < n, d'.get? (x' + BitVec.ofNat 64 k) = d.get? (x + BitVec.ofNat 64 k)) (o : Nat) :
    ∀ k < n - o, d'.get? (x' + BitVec.ofNat 64 o + BitVec.ofNat 64 k) =
      d.get? (x + BitVec.ofNat 64 o + BitVec.ofNat 64 k) := fun k hk => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hw _ (by omega)

theorem blkR_eq {d d' : DataMem} {x x' : BitVec 64} (hc : word d' x' = word d x) (hp : ptrAt d' x' = ptrAt d x)
    (e : Nat) : blkR d' x' e = blkR d x e := by
  unfold blkR blkAt capAt
  rw [hc, hp]

theorem blk_of {d : DataMem} {x : BitVec 64} {e : Nat} (hc : capAt d x ≠ 0) :
    blkR d x e = (ptrAt d x, capAt d x * e) := by
  simp only [blkR, blkAt, hc, ↓reduceIte]

/-- A range inside another. -/
theorem sr_sub {r : BitVec 64 × Nat} {a b : BitVec 64} {n k : Nat} (h : SR r (a, n))
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + k ≤ a.toNat + n) : SR r (b, k) := fun hr hk => by
  have := h hr (by dsimp only at hk ⊢; omega)
  unfold Apart at this ⊢
  dsimp only at this ⊢
  omega

/-- **A new range misses an old one**: every byte of `x`'s `k` in the old block `O` or not data memory, the range
`(a, n)` data memory apart from `O`. -/
theorem apart_new {d : DataMem} {a x : BitVec 64} {n k : Nat} {O : BitVec 64 × Nat} (hM : Mapped d a n)
    (hN : NoWrap a n) (hn : 0 < n) (hk : 0 < k)
    (hx : ∀ t < k, InRange O.1 O.2 (x + BitVec.ofNat 64 t) ∨ d.get? (x + BitVec.ofNat 64 t) = none)
    (hO : ∀ t < n, ¬InRange O.1 O.2 (a + BitVec.ofNat 64 t)) : Apart a n x k :=
  apart_of_out hN hn hk fun t ht hin => by
    obtain ⟨s, hs, e⟩ := PushSiteKit.of_inRange hin
    rcases hx t ht with h | h
    · rw [e] at h
      exact hO s hs h
    · rw [e] at h
      have := hM s hs
      rw [h] at this
      exact absurd this (by decide)

section
variable [AllocModel]

/-- A nonempty block's bytes and registry entry kept. -/
def BK (d d' : DataMem) (r : BitVec 64 × Nat) : Prop := r.2 ≠ 0 → KB d d' r.1 r.2 ∧ live d' r.1 = live d r.1

/-- A vector's block still data memory, its registry entry kept. -/
def BM (d d' : DataMem) (x : BitVec 64) (e : Nat) : Prop :=
  capAt d x ≠ 0 → Mapped d' (ptrAt d x) (capAt d x * e) ∧ live d' (ptrAt d x) = live d (ptrAt d x)

theorem BM.of_bk {d d' : DataMem} {x : BitVec 64} {e : Nat} (he : 0 < e) (h : VecAt d x e)
    (hb : BK d d' (blkR d x e)) : BM d d' x e := fun h0 => by
  obtain ⟨-, -, o3, -⟩ := h.own h0
  rw [blk_of h0] at hb
  obtain ⟨k1, k2⟩ := hb (Nat.mul_ne_zero h0 (by omega))
  exact ⟨fun t ht => by rw [k1 t ht]; exact o3 t ht, k2⟩

/-- A vector's block as a range: data memory, not wrapping, apart from the registry. -/
theorem own_of {d : DataMem} {x : BitVec 64} {e : Nat} (h : VecAt d x e) (h0 : (blkR d x e).2 ≠ 0) :
    Mapped d (blkR d x e).1 (blkR d x e).2 ∧ NoWrap (blkR d x e).1 (blkR d x e).2 ∧
      Apart (blkR d x e).1 (blkR d x e).2 base size := by
  have hc : capAt d x ≠ 0 := fun hc => h0 (by simp only [blkR, blkAt, hc, ↓reduceIte])
  obtain ⟨-, -, o3, o4, o5, -⟩ := h.own hc
  rw [blk_of hc]
  exact ⟨o3, o4, o5⟩

/-- **A vector read at a new address**: the same header words, its block still data memory with its registry entry,
apart from the new header. -/
theorem vec_move {d d' : DataMem} {x x' : BitVec 64} {e : Nat} (h : VecAt d x e)
    (hc : word d' x' = word d x) (hp : ptrAt d' x' = ptrAt d x) (hl : lenAt d' x' = lenAt d x)
    (hb : BM d d' x e) (ha : capAt d x ≠ 0 → Apart (ptrAt d x) (capAt d x * e) x' 24) : VecAt d' x' e := by
  have hc' : capAt d' x' = capAt d x := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, -, o4, o5, -⟩ := h.own h0
  obtain ⟨k1, k2⟩ := hb h0
  exact ⟨o1, by rw [k2]; exact o2, k1, o4, o5, ha h0⟩

/-- A vector through writes that keep its header and block. -/
theorem vec_keep {d d' : DataMem} {x : BitVec 64} {e : Nat} (h : VecAt d x e) (he : 0 < e)
    (hw : KB d d' x 24) (hb : BK d d' (blkR d x e)) : VecAt d' x e := by
  obtain ⟨c, p, l⟩ := hdr_at (x := x) (x' := x) hw (Nat.le_refl _)
  exact vec_move h c p l (BM.of_bk he h hb) fun h0 => (h.own h0).2.2.2.2.2

omit [AllocModel] in
theorem elV_keep {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : KB d d' p (16 * n)) : elV d' p n = elV d p n :=
  List.map_congr_left fun t ht => word128_congr fun k hk => by
    have := List.mem_range.mp ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)

/-- The elements of a vector read at a new address. -/
theorem vecV_move {d d' : DataMem} {x x' : BitVec 64} (h : VecAt d x 16) (hp : ptrAt d' x' = ptrAt d x)
    (hl : lenAt d' x' = lenAt d x) (hb : BK d d' (blkR d x 16)) : vecV d' x' = vecV d x := by
  unfold vecV
  rw [hp, hl]
  have hle := h.le
  by_cases h0 : capAt d x = 0
  · rw [show lenAt d x = 0 by omega]
    simp only [elV, List.range_zero, List.map_nil]
  · rw [blk_of h0] at hb
    exact elV_keep fun k hk => (hb (Nat.mul_ne_zero h0 (by decide))).1 k (by omega)

/-- The bytes of a byte vector read at a new address. -/
theorem bytes_move {d d' : DataMem} {x x' : BitVec 64} (h : VecAt d x 1) (hp : ptrAt d' x' = ptrAt d x)
    (hl : lenAt d' x' = lenAt d x) (hb : BK d d' (blkR d x 1)) :
    bytesAt d' (ptrAt d' x') (lenAt d' x') = bytesAt d (ptrAt d x) (lenAt d x) := by
  rw [hp, hl]
  have hle := h.le
  by_cases h0 : capAt d x = 0
  · rw [show lenAt d x = 0 by omega]
    simp only [bytesAt, List.range_zero, List.map_nil]
  · rw [blk_of h0] at hb
    exact List.map_congr_left fun k hk => by
      rw [(hb (Nat.mul_ne_zero h0 (by decide))).1 k (by have := List.mem_range.mp hk; omega)]

omit [AllocModel] in
theorem mem_sE {d : DataMem} {y : BitVec 64} {n j : Nat} (hj : j < n) : blkR d (sE d y j) 16 ∈ sBlks d y n :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- An entry's header words, in its stream's block. -/
theorem sE_kb {d d' : DataMem} {y : BitVec 64} {es : List (List V)} (h : StrAt d y es)
    (hb : BK d d' (blkR d y 24)) {j : Nat} (hj : j < es.length) : KB d d' (sE d y j) 24 := by
  obtain ⟨hv, hn, -⟩ := h
  have hle := hv.le
  have h0 : capAt d y ≠ 0 := by omega
  rw [blk_of h0] at hb
  intro k hk
  unfold sE
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (hb (Nat.mul_ne_zero h0 (by decide))).1 _ (by omega)

/-- **A stream read at a new address**: the same header words, its blocks kept, its block apart from the new
header. -/
theorem str_move {d d' : DataMem} {y y' : BitVec 64} {es : List (List V)} (h : StrAt d y es)
    (hc : word d' y' = word d y) (hp : ptrAt d' y' = ptrAt d y) (hl : lenAt d' y' = lenAt d y)
    (hb : ∀ r ∈ sBlks d y es.length, BK d d' r)
    (ha : capAt d y ≠ 0 → Apart (ptrAt d y) (capAt d y * 24) y' 24) :
    StrAt d' y' es ∧ sBlks d' y' es.length = sBlks d y es.length := by
  have hs : ∀ j, sE d' y' j = sE d y j := fun j => by unfold sE; rw [hp]
  have hw : ∀ j < es.length, word d' (sE d y j) = word d (sE d y j) ∧ ptrAt d' (sE d y j) = ptrAt d (sE d y j) ∧
      lenAt d' (sE d y j) = lenAt d (sE d y j) := fun j hj =>
    hdr_at (x := sE d y j) (x' := sE d y j) (sE_kb h (hb _ List.mem_cons_self) hj) (Nat.le_refl _)
  obtain ⟨hv, hn, he⟩ := h
  refine ⟨⟨vec_move hv hc hp hl (BM.of_bk (by decide) hv (hb _ List.mem_cons_self)) ha, by rw [hl]; exact hn,
    fun j hj => ?_⟩, ?_⟩
  · rw [hs j]
    obtain ⟨c, p, l⟩ := hw j hj
    obtain ⟨v1, v2⟩ := he j hj
    exact ⟨vec_move v1 c p l (BM.of_bk (by decide) v1 (hb _ (mem_sE hj))) fun h0 => (v1.own h0).2.2.2.2.2,
      (vecV_move v1 p l (hb _ (mem_sE hj))).trans v2⟩
  · unfold sBlks
    rw [blkR_eq hc hp]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨c, p, -⟩ := hw j (List.mem_range.mp hj)
    rw [hs j]
    exact blkR_eq c p 16

/-- **A hints entry read at a new address**: its six header words copied, its blocks kept and apart from the new
entry. -/
theorem ent_move_w {d d' : DataMem} {x x' : BitVec 64} {s : Strm} (h : EntAt d x s)
    (c1 : word d' x' = word d x) (p1 : ptrAt d' x' = ptrAt d x) (l1 : lenAt d' x' = lenAt d x)
    (c2 : word d' (x' + BitVec.ofNat 64 24) = word d (x + BitVec.ofNat 64 24))
    (p2 : ptrAt d' (x' + BitVec.ofNat 64 24) = ptrAt d (x + BitVec.ofNat 64 24))
    (l2 : lenAt d' (x' + BitVec.ofNat 64 24) = lenAt d (x + BitVec.ofNat 64 24))
    (hb : ∀ r ∈ eBlks d x s.2.length, BK d d' r) (hN : NoWrap x' 48)
    (ha : ∀ r ∈ eBlks d x s.2.length, SR r (x', 48)) :
    EntAt d' x' s ∧ eBlks d' x' s.2.length = eBlks d x s.2.length := by
  obtain ⟨hv, hby, hst⟩ := h
  have ha1 : capAt d x ≠ 0 → Apart (ptrAt d x) (capAt d x * 1) x' 24 := fun h0 => by
    have := ha _ List.mem_cons_self (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide)) (by dsimp only; omega)
    rw [blk_of h0] at this
    exact this.mono (Nat.le_refl _) (by dsimp only; omega)
  have ha2 : capAt d (x + BitVec.ofNat 64 24) ≠ 0 → Apart (ptrAt d (x + BitVec.ofNat 64 24))
      (capAt d (x + BitVec.ofNat 64 24) * 24) (x' + BitVec.ofNat 64 24) 24 := fun h0 => by
    have := ha _ (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide))
      (by dsimp only; omega)
    rw [blk_of h0] at this
    unfold Apart at this ⊢
    unfold NoWrap at hN
    dsimp only at this
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨s1, s2⟩ := str_move hst c2 p2 l2 (fun r hr => hb r (List.mem_cons_of_mem _ hr)) ha2
  refine ⟨⟨vec_move hv c1 p1 l1 (BM.of_bk (by decide) hv (hb _ List.mem_cons_self)) ha1,
    (bytes_move hv p1 l1 (hb _ List.mem_cons_self)).trans hby, s1⟩, ?_⟩
  unfold eBlks
  rw [blkR_eq c1 p1, s2]

/-- **A hints entry read at a new address**: its 48 bytes copied, its blocks kept and apart from the new entry. -/
theorem ent_move {d d' : DataMem} {x x' : BitVec 64} {s : Strm} (h : EntAt d x s)
    (hw : ∀ k < 48, d'.get? (x' + BitVec.ofNat 64 k) = d.get? (x + BitVec.ofNat 64 k))
    (hb : ∀ r ∈ eBlks d x s.2.length, BK d d' r) (hN : NoWrap x' 48)
    (ha : ∀ r ∈ eBlks d x s.2.length, SR r (x', 48)) :
    EntAt d' x' s ∧ eBlks d' x' s.2.length = eBlks d x s.2.length := by
  obtain ⟨c1, p1, l1⟩ := hdr_at hw (by decide)
  obtain ⟨c2, p2, l2⟩ := hdr_at (shift_at hw 24) (by decide)
  exact ent_move_w h c1 p1 l1 c2 p2 l2 hb hN ha

end

end

end X86.Pilot.STHPush
