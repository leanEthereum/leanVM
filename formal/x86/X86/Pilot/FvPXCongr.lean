module

public import X86.Pilot.FvPNodeMem
public import X86.Pilot.FvPHdPost

/-!
# `leanvm_fv_prove`: what the node's callees read, by their footprints

Two memories agreeing on a footprint's bytes (`Ag`) read the same values through it: the guest as `prove` reads it
(`progV`) and its footprint (`guestFoot`) (`progV_congr`); a child's proof (`proofOf`) and its footprint
(`proofFoot`) (`proofOf_congr`).
-/

namespace X86.Pilot.FvPX

open X86 X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees
open X86.Sym (add_ofNat_add)

@[expose] public section

/-- The `n` bytes at `a` the same in `d` and `d'`. -/
def Ag (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- Every range of `L` the same in `d` and `d'`. -/
def AgL (d d' : DataMem) (L : List (BitVec 64 × Nat)) : Prop := ∀ x ∈ L, Ag d d' x.1 x.2

variable {d d' : DataMem}

theorem Ag.mono {a : BitVec 64} {n k : Nat} (h : Ag d d' a n) (hk : k ≤ n) : Ag d d' a k := fun i hi => h i (by omega)

theorem Ag.sub {a : BitVec 64} {n o k : Nat} (h : Ag d d' a n) (hk : o + k ≤ n) : Ag d d' (a + BitVec.ofNat 64 o) k :=
  fun i hi => by rw [← add_ofNat_add]; exact h _ (by omega)

theorem Ag.el {a : BitVec 64} {e n j : Nat} (h : Ag d d' a (e * n)) (hj : j < n) :
    Ag d d' (a + BitVec.ofNat 64 (e * j)) e :=
  h.sub (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left e hj)

theorem Ag.wd {a : BitVec 64} {n : Nat} (h : Ag d d' a n) (hn : 8 ≤ n) : word d' a = word d a :=
  word_congr fun i hi => h i (by omega)

theorem Ag.wdo {a : BitVec 64} {n o : Nat} (h : Ag d d' a n) (hn : o + 8 ≤ n) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  (h.sub hn).wd (Nat.le_refl 8)

theorem Ag.wdN {a : BitVec 64} {n k : Nat} (h : Ag d d' a n) (hn : k ≤ n) : wordN d' a k = wordN d a k :=
  wordN_congr fun i hi => h i (by omega)

theorem Ag.bytes {a : BitVec 64} {n k : Nat} (h : Ag d d' a n) (hk : k ≤ n) : bytesAt d' a k = bytesAt d a k := by
  unfold bytesAt
  exact List.map_congr_left fun i hi => by rw [h i (by have := List.mem_range.mp hi; omega)]

theorem Ag.bOf {a : BitVec 64} {n k : Nat} (h : Ag d d' a n) (hk : k ≤ n) :
    X86.bytesOf d' a k = X86.bytesOf d a k := by
  unfold X86.bytesOf
  exact List.map_congr_left fun i hi => by rw [h i (by have := List.mem_range.mp hi; omega)]

/-- A vector's header. -/
theorem Ag.hdr {v : BitVec 64} {n : Nat} (h : Ag d d' v n) (hn : 24 ≤ n) :
    ptrAt d' v = ptrAt d v ∧ lenAt d' v = lenAt d v :=
  ⟨h.wdo (o := 8) (by omega), congrArg _ (h.wdo (o := 16) (by omega))⟩

theorem fm_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem fl_congr {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ x ∈ l, f x = g x) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons]
    rw [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem cls_le {t x : Nat} (h : Drop4.cls t = some x) : x ≤ 16 := by
  unfold Drop4.cls at h
  by_cases h1 : t = 4 ∨ t = 6 ∨ t = 7
  · simp [h1] at h; omega
  · by_cases h2 : t = 15
    · simp [h2] at h; omega
    · simp [h1, h2] at h

theorem rhVec_le {t o e : Nat} (h : rhVec t = some (o, e)) : o ≤ 16 := by
  unfold rhVec at h
  obtain ⟨x, hx, hxe⟩ := Option.map_eq_some_iff.mp h
  have := cls_le hx
  simp only [Prod.mk.injEq] at hxe
  omega

/-- The vector an `RHint` at `h` owns. -/
def rhOwn (d : DataMem) (h : BitVec 64) (v : Nat × Nat) : BitVec 64 × Nat :=
  (word d (h + BitVec.ofNat 64 (v.1 + 8)), v.2 * (word d (h + BitVec.ofNat 64 (v.1 + 16))).toNat)

/-- **An `RHint`'s view** reads its 40 bytes and its vector's. -/
theorem rhView_congr {h : BitVec 64} (hh : Ag d d' h 40)
    (hv : ∀ v, rhVec (Drop4.tg d h) = some v → Ag d d' (rhOwn d h v).1 (rhOwn d h v).2) :
    rhView d' h = rhView d h ∧ Drop4.tg d' h = Drop4.tg d h := by
  have ht : Drop4.tg d' h = Drop4.tg d h := by unfold Drop4.tg; rw [hh.wdN (k := 4) (by omega)]
  refine ⟨?_, ht⟩
  unfold rhView
  rw [ht]
  rcases hr : rhVec (Drop4.tg d h) with _ | ⟨o, e⟩
  · exact congrArg (·, []) (hh.bytes (Nat.le_refl 40))
  · have ho := rhVec_le hr
    have h1 := hv _ hr
    simp only [rhOwn] at h1
    simp only
    rw [hh.bytes (k := o) (by omega), (hh.sub (o := o + 16) (k := 24 - o) (by omega)).bytes (Nat.le_refl _),
      hh.wdo (o := o + 8) (by omega), hh.wdo (o := o + 16) (by omega), h1.bytes (Nat.le_refl _)]

/-! ## The guest -/

/-- **The guest and its footprint** read the same where the footprint's bytes agree. -/
theorem progV_congr (F : Fns) {p : BitVec 64} (hA : AgL d d' (guestFoot d p)) :
    progV F d' p = progV F d p ∧ guestFoot d' p = guestFoot d p := by
  have m0 : ∀ x ∈ [(p, 160), (ptrAt d p, 40 * lenAt d p), (ptrAt d (p + 24#64), 32 * lenAt d (p + 24#64)),
      (ptrAt d (p + 104#64), 8 * lenAt d (p + 104#64))], Ag d d' x.1 x.2 := fun x hx =>
    hA x (List.mem_append_left _ hx)
  have h0 : Ag d d' p 160 := m0 _ List.mem_cons_self
  have hO : Ag d d' (ptrAt d p) (40 * lenAt d p) := m0 (ptrAt d p, 40 * lenAt d p) (by simp)
  have hG : Ag d d' (ptrAt d (p + 24#64)) (32 * lenAt d (p + 24#64)) :=
    m0 (ptrAt d (p + 24#64), 32 * lenAt d (p + 24#64)) (by simp)
  have hT : Ag d d' (ptrAt d (p + 104#64)) (8 * lenAt d (p + 104#64)) :=
    m0 (ptrAt d (p + 104#64), 8 * lenAt d (p + 104#64)) (by simp)
  obtain ⟨p0, l0⟩ := (h0.mono (k := 24) (by omega)).hdr (Nat.le_refl 24)
  obtain ⟨p24, l24⟩ := (h0.sub (o := 24) (k := 24) (by omega)).hdr (Nat.le_refl 24)
  obtain ⟨p104, l104⟩ := (h0.sub (o := 104) (k := 24) (by omega)).hdr (Nat.le_refl 24)
  have hgE : ∀ g, gEnt d' p g = gEnt d p g := fun g => by unfold gEnt; rw [p24]
  -- A group's fields and its `RHint`s.
  have hgA : ∀ g < lenAt d (p + 24#64), Ag d d' (gEnt d p g) 32 := fun g hg => hG.el hg
  have hgH : ∀ g < lenAt d (p + 24#64), ptrAt d' (gEnt d p g + 8#64) = ptrAt d (gEnt d p g + 8#64) ∧
      lenAt d' (gEnt d p g + 8#64) = lenAt d (gEnt d p g + 8#64) := fun g hg =>
    ((hgA g hg).sub (o := 8) (k := 24) (by omega)).hdr (Nat.le_refl 24)
  have hgF : ∀ g < lenAt d (p + 24#64), (ptrAt d (gEnt d p g + 8#64), 40 * lenAt d (gEnt d p g + 8#64)) ::
      (List.range (lenAt d (gEnt d p g + 8#64))).filterMap (fun j =>
        (rhVec (Drop4.tg d (gRh d (gEnt d p g) j))).map fun v =>
          (word d (gRh d (gEnt d p g) j + BitVec.ofNat 64 (v.1 + 8)),
            v.2 * (word d (gRh d (gEnt d p g) j + BitVec.ofNat 64 (v.1 + 16))).toNat)) ⊆ guestFoot d p :=
    fun g hg x hx => List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, List.mem_range.mpr hg, hx⟩)
  have hgR : ∀ g < lenAt d (p + 24#64), ∀ j < lenAt d (gEnt d p g + 8#64),
      gRh d' (gEnt d p g) j = gRh d (gEnt d p g) j ∧
        rhView d' (gRh d (gEnt d p g) j) = rhView d (gRh d (gEnt d p g) j) ∧
        Drop4.tg d' (gRh d (gEnt d p g) j) = Drop4.tg d (gRh d (gEnt d p g) j) := fun g hg j hj => by
    have hR : Ag d d' (ptrAt d (gEnt d p g + 8#64)) (40 * lenAt d (gEnt d p g + 8#64)) :=
      hA _ (hgF g hg List.mem_cons_self)
    have hj40 : Ag d d' (gRh d (gEnt d p g) j) 40 := hR.el hj
    refine ⟨by unfold gRh; rw [(hgH g hg).1], rhView_congr hj40 fun v hv => hA _ (hgF g hg ?_)⟩
    refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩)
    rw [hv]; rfl
  refine ⟨?_, ?_⟩
  · unfold progV
    congr 1
    · rw [(h0.sub (o := 96) (k := 4) (by omega)).wdN (Nat.le_refl 4)]
    · rw [l0, p0]
      exact List.map_congr_left fun i hi => FvPHd.opAt_keep (hO.el (List.mem_range.mp hi))
    · rw [l24]
      refine List.map_congr_left fun g hg => ?_
      have hg' := List.mem_range.mp hg
      rw [hgE, (hgA g hg').wdN (k := 4) (by omega), (hgH g hg').2]
      refine Prod.ext rfl (List.map_congr_left fun j hj => ?_)
      obtain ⟨e1, e2, -⟩ := hgR g hg' j (List.mem_range.mp hj)
      rw [e1, e2]
    · rw [l104, p104]
      exact List.map_congr_left fun i hi => (hT.el (List.mem_range.mp hi)).wd (Nat.le_refl 8)
    · exact (h0.sub (o := 128) (k := 32) (by omega)).bytes (Nat.le_refl 32)
  · unfold guestFoot
    rw [p0, l0, p24, l24, p104, l104]
    congr 1
    refine fm_congr fun g hg => ?_
    have hg' := List.mem_range.mp hg
    rw [hgE, (hgH g hg').1, (hgH g hg').2]
    congr 1
    refine fl_congr fun j hj => ?_
    obtain ⟨e1, -, e3⟩ := hgR g hg' j (List.mem_range.mp hj)
    rw [e1, e3]
    rcases hv : rhVec (Drop4.tg d (gRh d (gEnt d p g) j)) with _ | ⟨o, e⟩
    · rfl
    · have hR : Ag d d' (ptrAt d (gEnt d p g + 8#64)) (40 * lenAt d (gEnt d p g + 8#64)) :=
        hA _ (hgF g hg' List.mem_cons_self)
      have hj40 : Ag d d' (gRh d (gEnt d p g) j) 40 := hR.el (List.mem_range.mp hj)
      have ho := rhVec_le hv
      simp only [Option.map_some]
      rw [hj40.wdo (o := o + 8) (by omega), hj40.wdo (o := o + 16) (by omega)]

/-! ## A child's proof -/

/-- A Merkle path reads its 56 bytes, its leaf's words and its siblings' bytes. -/
theorem pathAt_congr {a : BitVec 64} (h : Ag d d' a 56)
    (hl : Ag d d' (word d (a + BitVec.ofNat 64 8)) (8 * (word d (a + BitVec.ofNat 64 16)).toNat))
    (hs : Ag d d' (word d (a + BitVec.ofNat 64 32)) (32 * (word d (a + BitVec.ofNat 64 40)).toNat)) :
    ToBytes.pathAt d' a = ToBytes.pathAt d a := by
  unfold ToBytes.pathAt
  rw [h.wdo (o := 48) (by omega), h.wdo (o := 16) (by omega), h.wdo (o := 8) (by omega), h.wdo (o := 40) (by omega),
    h.wdo (o := 32) (by omega)]
  congr 1
  · exact List.map_congr_left fun j hj => (hl.el (List.mem_range.mp hj)).wd (Nat.le_refl 8)
  · exact List.map_congr_left fun j hj => (hs.el (List.mem_range.mp hj)).bOf (Nat.le_refl 32)

/-- **A proof and its footprint** read the same where the footprint's bytes agree. -/
theorem proofOf_congr {o : BitVec 64} (hA : AgL d d' (proofFoot d o)) :
    proofOf d' o = proofOf d o ∧ proofFoot d' o = proofFoot d o := by
  have h0 : Ag d d' o 48 := hA _ List.mem_cons_self
  have hS : Ag d d' (word d (o + 8#64)) (16 * (word d (o + 16#64)).toNat) :=
    hA _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hP : Ag d d' (word d (o + 32#64)) (24 * (word d (o + 40#64)).toNat) :=
    hA _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hF : ∀ k < (word d (o + 40#64)).toNat, ∀ x ∈ (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64),
      56 * (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 16#64)).toNat) ::
        (List.range (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 16#64)).toNat).flatMap (fun j =>
          [(word d (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (56 * j) + 8#64),
            8 * (word d (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (56 * j) +
              16#64)).toNat),
          (word d (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (56 * j) + 32#64),
            32 * (word d (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (56 * j) +
              40#64)).toNat)]), Ag d d' x.1 x.2 := fun k hk x hx =>
    hA x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, hx⟩))))
  have w8 := h0.wdo (o := 8) (by omega)
  have w16 := h0.wdo (o := 16) (by omega)
  have w32 := h0.wdo (o := 32) (by omega)
  have w40 := h0.wdo (o := 40) (by omega)
  -- A phase's header, its paths.
  have hph : ∀ k < (word d (o + 40#64)).toNat,
      word d' (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) =
        word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) ∧
      word d' (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 16#64) =
        word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 16#64) := fun k hk =>
    ⟨(hP.el hk).wdo (o := 8) (by omega), (hP.el hk).wdo (o := 16) (by omega)⟩
  have hpa : ∀ k < (word d (o + 40#64)).toNat,
      ∀ j < (word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 16#64)).toNat,
      let a := word d (word d (o + 32#64) + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (56 * j)
      ToBytes.pathAt d' a = ToBytes.pathAt d a ∧ word d' (a + 8#64) = word d (a + 8#64) ∧
        word d' (a + 16#64) = word d (a + 16#64) ∧ word d' (a + 32#64) = word d (a + 32#64) ∧
        word d' (a + 40#64) = word d (a + 40#64) := fun k hk j hj => by
    have hR := hF k hk _ List.mem_cons_self
    have h56 := hR.el hj
    have hl := hF k hk _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_cons_self⟩))
    have hs := hF k hk _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
      List.mem_cons_of_mem _ List.mem_cons_self⟩))
    exact ⟨pathAt_congr h56 hl hs, h56.wdo (o := 8) (by omega), h56.wdo (o := 16) (by omega),
      h56.wdo (o := 32) (by omega), h56.wdo (o := 40) (by omega)⟩
  refine ⟨?_, ?_⟩
  · unfold proofOf
    rw [w8, w16, w32, w40]
    congr 1
    · unfold pairsAt
      exact List.map_congr_left fun i hi => by
        have := hS.el (List.mem_range.mp hi)
        have e2 := this.wdo (o := 8) (by omega)
        rw [← add_ofNat_add] at e2
        rw [this.wd (by omega), e2]
    · refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.mp hk
      dsimp only
      rw [(hph k hk').1, (hph k hk').2]
      exact List.map_congr_left fun j hj => (hpa k hk' j (List.mem_range.mp hj)).1
  · unfold proofFoot
    rw [w8, w16, w32, w40]
    congr 3
    refine fm_congr fun k hk => ?_
    have hk' := List.mem_range.mp hk
    dsimp only
    rw [(hph k hk').1, (hph k hk').2]
    congr 1
    refine fm_congr fun j hj => ?_
    obtain ⟨-, e8, e16, e32, e40⟩ := hpa k hk' j (List.mem_range.mp hj)
    rw [e8, e16, e32, e40]

end

end X86.Pilot.FvPX
