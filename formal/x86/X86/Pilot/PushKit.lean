module

public import X86.Pilot.GrowNNOne
public import X86.Pilot.MallocKit
import all Kraken.Mem

/-!
# A push site: `Vec::push`, through a `grow_one` copy when full

A `Vec<T>` header at `v` holds the capacity (`capAt`), the pointer (`ptrAt`) and the length (`lenAt`); its contents
are `elems d p w n`, element `j` the `w` words at `p + 8 w j` (`T` of `e = 8 w` bytes). A push calls `grow_one` when
`len = cap` (`growPre` gives its `PreNN`, `growPost` reads its `Post` back: the header's new capacity, the length and
the contents kept, the block moved), then writes the element at `p + e len` and the length; `elems_push` gives the
contents with the element appended. The caller's frame words go through the call by `CallFrame.reset` (the old
block's bytes are no longer data memory, so `Kept` from the entry becomes `KeptOut`).
-/

namespace X86.Pilot.PushKit

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit X86.Pilot.GrowOne

@[expose] public section

/-- A word read through equal bytes elsewhere. -/
theorem word_shift {d d' : DataMem} {a a' : BitVec 64}
    (h : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a' = word d a := by
  unfold word Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun i hi => h i (List.mem_range.mp hi)]

/-- Element `j` of `w` words at `p`. -/
def elem (d : DataMem) (p : BitVec 64) (w j : Nat) : List (BitVec 64) :=
  (List.range w).map fun i => word d (p + BitVec.ofNat 64 (8 * (w * j + i)))

/-- The first `n` elements at `p`. -/
def elems (d : DataMem) (p : BitVec 64) (w n : Nat) : List (List (BitVec 64)) := (List.range n).map (elem d p w)

theorem bound {w n j i k : Nat} (hj : j < n) (hi : i < w) (hk : k < 8) : 8 * (w * j + i) + k < 8 * (w * n) := by
  have : w * j + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  omega

/-- **The contents through a copy** of their bytes. -/
theorem elems_moved {d d' : DataMem} {p p' : BitVec 64} {w n : Nat}
    (h : ∀ i < 8 * (w * n), d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    elems d' p' w n = elems d p w n := by
  unfold elems elem
  refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => word_shift fun k hk => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (bound (List.mem_range.mp hj) (List.mem_range.mp hi) hk)

/-- **The contents through writes** that miss them. -/
theorem elems_keep {d d' : DataMem} {p : BitVec 64} {w n : Nat} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < 8 * (w * n), ¬X (p + BitVec.ofNat 64 i)) : elems d' p w n = elems d p w n :=
  elems_moved fun i hi => hf _ (hX i hi)

/-- **A push**: the slot after the first `n` elements written, the rest kept. -/
theorem elems_push {d d' : DataMem} {p : BitVec 64} {w n : Nat} (hw : 0 < w)
    (hnw : NoWrap p (8 * (w * n) + 8 * w))
    (hf : SameOutside d d' (InRange (p + BitVec.ofNat 64 (8 * (w * n))) (8 * w))) :
    elems d' p w (n + 1) = elems d p w n ++ [elem d' p w n] := by
  unfold elems
  rw [List.range_succ, List.map_append]
  congr 1
  refine elems_keep hf fun i hi hin => ?_
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **A push** under a wider frame that misses the first `n` elements. -/
theorem elems_push' {d d' : DataMem} {p : BitVec 64} {w n : Nat} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ i < 8 * (w * n), ¬X (p + BitVec.ofNat 64 i)) :
    elems d' p w (n + 1) = elems d p w n ++ [elem d' p w n] := by
  unfold elems
  rw [List.range_succ, List.map_append]
  congr 1
  exact elems_keep hf hX

/-- **A write to element `j`** of the first `n`. -/
theorem elems_set {d d' : DataMem} {p : BitVec 64} {w n j : Nat} (hj : j < n) (hnw : NoWrap p (8 * (w * n)))
    (hf : SameOutside d d' (InRange (p + BitVec.ofNat 64 (8 * (w * j))) (8 * w))) :
    elems d' p w n = (elems d p w n).set j (elem d' p w j) := by
  apply List.ext_getElem
  · simp [elems]
  · intro t h1 h2
    simp only [elems, List.length_map, List.length_range] at h1
    rw [List.getElem_set]
    split
    · next h => subst h; simp [elems]
    · next h =>
      simp only [elems, List.getElem_map, List.getElem_range]
      unfold elem
      refine List.map_congr_left fun i hi => hf.word fun k hk hin => ?_
      have hi' := List.mem_range.mp hi
      have b1 := bound h1 hi' hk
      have b2 : w * j + w ≤ w * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      have b3 : t < j → w * t + w ≤ w * j := fun h => by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      have b4 : j < t → w * j + w ≤ w * t := fun h => by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      unfold NoWrap at hnw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hin
      rcases Nat.lt_or_gt_of_ne h with h' | h'
      · have := b4 h'; omega
      · have := b3 h'; omega

/-- A three-word element. -/
theorem elem3 (d : DataMem) (p : BitVec 64) (j : Nat) :
    elem d p 3 j = [word d (p + BitVec.ofNat 64 (24 * j)),
      word d (p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 8),
      word d (p + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 16)] := by
  show [word d (p + BitVec.ofNat 64 (8 * (3 * j + 0))), word d (p + BitVec.ofNat 64 (8 * (3 * j + 1))),
    word d (p + BitVec.ofNat 64 (8 * (3 * j + 2)))] = _
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    show 8 * (3 * j + 0) = 24 * j by omega, show 8 * (3 * j + 1) = 24 * j + 8 by omega,
    show 8 * (3 * j + 2) = 24 * j + 16 by omega]

/-- Element `j` as words at its slot. -/
theorem elem_eq (d : DataMem) (p : BitVec 64) (w j : Nat) :
    elem d p w j =
      (List.range w).map fun i => word d (p + BitVec.ofNat 64 (8 * (w * j)) + BitVec.ofNat 64 (8 * i)) := by
  unfold elem
  refine List.map_congr_left fun i _ => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The header at `v`. -/
def capAt (d : DataMem) (v : BitVec 64) : Nat := (word d v).toNat
def ptrAt (d : DataMem) (v : BitVec 64) : BitVec 64 := word d (v + BitVec.ofNat 64 8)
def lenAt (d : DataMem) (v : BitVec 64) : Nat := (word d (v + BitVec.ofNat 64 16)).toNat
/-- The block's size, zero for none. -/
def blkAt (d : DataMem) (v : BitVec 64) (e : Nat) : Nat := if capAt d v = 0 then 0 else capAt d v * e
/-- `grow_one`'s new capacity. -/
def ncap (e c : Nat) : Nat := max (GrowAmortized.minNZ e) (max (2 * c) (c + 1))

/-- No byte of `b`'s range in `a`'s: apart. -/
theorem apart_of_out {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hn : 0 < n) (hn' : 0 < n')
    (h : ∀ i < n', ¬InRange a n (b + BitVec.ofNat 64 i)) : Apart a n b n' := by
  unfold NoWrap at ha
  unfold Apart
  by_cases h1 : a.toNat + n ≤ b.toNat
  · exact .inl h1
  by_cases h2 : b.toNat + n' ≤ a.toNat
  · exact .inr h2
  exfalso
  by_cases hab : a.toNat ≤ b.toNat
  · have := h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at this
    omega
  · have := h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- What a byte outside the old block keeps across a call: data memory stays data memory. -/
def KeptOut (d d' : DataMem) (R : BitVec 64 → Prop) : Prop := ∀ q, ¬R q → (d.get? q).isSome → (d'.get? q).isSome

theorem KeptOut.of_kept {d d' : DataMem} (h : Kept d d') (R : BitVec 64 → Prop) : KeptOut d d' R := fun q _ => h q

theorem KeptOut.trans {d₁ d₂ d₃ : DataMem} {R : BitVec 64 → Prop} (h₁ : KeptOut d₁ d₂ R) (h₂ : Kept d₂ d₃) :
    KeptOut d₁ d₃ R := fun q hq h => h₂ q (h₁ q hq h)

theorem KeptOut.trans' {d₁ d₂ d₃ : DataMem} {R : BitVec 64 → Prop} (h₁ : Kept d₁ d₂) (h₂ : KeptOut d₂ d₃ R) :
    KeptOut d₁ d₃ R := fun q hq h => h₂ q hq (h₁ q h)

section
variable [AllocModel]

/-- What a caller sees of a vector's block across a push: the bytes of the block `(p, n)` outside the old one
`(p0, n0)` were not data memory, the old one left the registry if it moved, every other entry kept. -/
def Realloc (d d' : DataMem) (p0 : BitVec 64) (n0 : Nat) (p : BitVec 64) (n : Nat) : Prop :=
  (∀ i < n, ¬InRange p0 n0 (p + BitVec.ofNat 64 i) → d.get? (p + BitVec.ofNat 64 i) = none) ∧
    (n0 ≠ 0 → p0 ≠ p → live d' p0 = none) ∧ (∀ q, (n0 ≠ 0 → q ≠ p0) → q ≠ p → live d' q = live d q)

theorem Realloc.of_moved {d d' : DataMem} {p0 p : BitVec 64} {n0 n al : Nat} (h : Moved d d' p0 n0 p n al) :
    Realloc d d' p0 n0 p n := ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

theorem Realloc.keep {d d1 d2 : DataMem} {p0 p : BitVec 64} {n0 n : Nat} (h : Realloc d d1 p0 n0 p n)
    (hl : ∀ q, live d2 q = live d1 q) : Realloc d d2 p0 n0 p n :=
  ⟨h.1, fun a b => (hl p0).trans (h.2.1 a b), fun q a b => (hl q).trans (h.2.2 q a b)⟩

/-- No move. -/
theorem Realloc.refl {d d' : DataMem} {p : BitVec 64} {n : Nat} (hn : NoWrap p n) (hl : ∀ q, live d' q = live d q) :
    Realloc d d' p n p n := by
  refine ⟨fun i hi h => absurd ?_ h, fun _ h => absurd rfl h, fun q _ _ => hl q⟩
  unfold NoWrap at hn
  rw [inRange_iff hn, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A moved block is apart from data memory outside the old block. -/
theorem moved_apart {d d' : DataMem} {p0 p X : BitVec 64} {n0 n nX al : Nat} (h : Moved d d' p0 n0 p n al)
    (hX : Mapped d X nX) (hn : 0 < n) (hnX : 0 < nX) (hout : ∀ i < nX, ¬InRange p0 n0 (X + BitVec.ofNat 64 i)) :
    Apart p n X nX :=
  apart_of_out h.2.1 hn hnX fun i hi => h.not_new (hX i hi) (hout i hi)

/-- **A vector at `v`** of `e`-byte elements: the length at most the capacity, the capacity's bytes below `2 ^ 63`,
for a nonzero capacity the block owned, mapped, not wrapping, apart from the registry and the header. -/
structure VecAt (d : DataMem) (v : BitVec 64) (e : Nat) : Prop where
  le : lenAt d v ≤ capAt d v
  capOk : capAt d v * e < 2 ^ 63
  own : capAt d v ≠ 0 → ptrAt d v ≠ 0 ∧ live d (ptrAt d v) = some (capAt d v * e) ∧
    Mapped d (ptrAt d v) (capAt d v * e) ∧ NoWrap (ptrAt d v) (capAt d v * e) ∧
    Apart (ptrAt d v) (capAt d v * e) base size ∧ Apart (ptrAt d v) (capAt d v * e) v 24

/-- **A vector through writes** that keep its header, the registry and its data memory. -/
theorem VecAt.keep {d d' : DataMem} {v : BitVec 64} {e : Nat} (h : VecAt d v e) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v) (hlive : ∀ q, live d' q = live d q)
    (hk : Kept d d') : VecAt d' v e := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, by rw [hlive]; exact o2, o3.of_kept hk, o4, o5, o6⟩

omit [AllocModel] in
/-- **A caller's frame words through a callee** that may free: kept by its frame, the callee's result the new base. -/
theorem CallFrame.reset {m0 d d' : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)}
    (h : CallFrame m0 B ws d) {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X)
    (hX : ∀ p ∈ ws, ∀ i < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) : CallFrame d' B ws d' :=
  ⟨h.words.keep hf hX, rfl, Kept.refl _⟩

/-- **`grow_one`'s precondition** at a push site: `self` the header at `v`, full; the stack window, the header and the
block apart. -/
theorem growPre {m : MachineData} {v : BitVec 64} {a e : Nat} (hv : reg m .rdi = v) (hV : VecAt m.dmem v e)
    (hfit : ncap e (capAt m.dmem v) * e ≤ 2 ^ 63 - a) (hsp : stack + 216 ≤ (rspOf m).toNat)
    (hal : (rspOf m).toNat % 16 = 8) (hwM : Mapped m.dmem (W m) (stack + 224))
    (hwN : NoWrap (W m) (stack + 224)) (hwG : Apart (W m) (stack + 224) base size) (hvM : Mapped m.dmem v 24)
    (hvN : NoWrap v 24) (hvG : Apart v 24 base size) (hvW : Apart v 24 (W m) (stack + 224))
    (hbW : capAt m.dmem v ≠ 0 → Apart (ptrAt m.dmem v) (capAt m.dmem v * e) (W m) (stack + 224))
    (hdf : m.df = false) : PreNN a e m := by
  have hs : selfOf m = v := hv
  have hc : capOf m = capAt m.dmem v := by unfold capOf capAt; rw [hs]
  have hp : ptrOf m = ptrAt m.dmem v := by unfold ptrOf ptrAt; rw [hs]
  refine ⟨⟨by rw [hc]; exact hV.capOk, hsp, hal, hwM, hwN, hwG, ?_, ?_, ?_, ?_, fun h0 => ?_, hdf⟩, ?_⟩
  · rw [hs]; exact hvM.mono (by decide)
  · rw [hs]; exact hvN.mono (by decide)
  · rw [hs]; exact hvG.mono (by decide) (Nat.le_refl _)
  · rw [hs]; exact hvW.mono (by decide) (Nat.le_refl _)
  · rw [hc] at h0 ⊢
    rw [hp, hs]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own h0
    exact ⟨o1, o2, o3, o4, o5, hbW h0, o6.mono (Nat.le_refl _) (by decide)⟩
  · unfold newCap
    rw [hc]
    exact hfit

/-- The header's bytes from `o` (the length) miss `grow_one`'s frame. -/
theorem hdr_out {m m' : MachineData} {v : BitVec 64} {a e : Nat} (hv : reg m .rdi = v) (hV : VecAt m.dmem v e)
    (hvM : Mapped m.dmem v 24) (hvN : NoWrap v 24) (hvG : Apart v 24 base size) (hvW : Apart v 24 (W m) (stack + 224))
    (hwN : NoWrap (W m) (stack + 224)) (hq : Post a e m m') {o : Nat} (ho : o + 8 ≤ 24) (hn : 16 ≤ o) :
    ∀ i < 8, ¬(InRange (selfOf m) 16 (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (ptrOf m) (osz e m) (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (newCap e m * e)
        (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange base size (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      InRange (W m) (stack + 216) (v + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
  have hs : selfOf m = v := hv
  have hc : capOf m = capAt m.dmem v := by unfold capOf capAt; rw [hs]
  have hp : ptrOf m = ptrAt m.dmem v := by unfold ptrOf ptrAt; rw [hs]
  have b0 := base_nw (self := ‹AllocModel›)
  have w0 := hvN
  unfold NoWrap at w0
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hold : ¬InRange (ptrOf m) (osz e m) (v + BitVec.ofNat 64 (o + i)) := by
    unfold osz
    rw [hc, hp]
    split
    · intro h
      rw [inRange_iff (by have := (ptrAt m.dmem v).isLt; omega)] at h
      omega
    · next h0 =>
      obtain ⟨-, -, -, o4, -, o6⟩ := hV.own h0
      exact not_inRange_of_apart o6.symm hvN o4 (by omega)
  rintro (h | h | h | h | h)
  · rw [hs, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    omega
  · exact hold h
  · exact hq.2.1.not_new (hvM _ (by omega)) hold h
  · exact not_inRange_of_apart hvG hvN b0 (by omega) h
  · exact not_inRange_of_apart (hvW.mono (Nat.le_refl _) (by omega)) hvN (hwN.mono (by omega)) (by omega) h

/-- **Back from `grow_one`** at a push site: the header's capacity the new one, the length and the contents kept, the
block moved (`Moved`), still a vector; `grow_one`'s frame and `SavedOut` over the header. -/
theorem growPost {m m' : MachineData} {v : BitVec 64} {a e w : Nat} (hv : reg m .rdi = v) (hV : VecAt m.dmem v e)
    (hfull : lenAt m.dmem v = capAt m.dmem v) (hfit : ncap e (capAt m.dmem v) * e ≤ 2 ^ 63 - a) (ha : 0 < a)
    (he : e = 8 * w) (hw : 0 < w) (hvM : Mapped m.dmem v 24) (hvN : NoWrap v 24) (hvG : Apart v 24 base size)
    (hvW : Apart v 24 (W m) (stack + 224)) (hwN : NoWrap (W m) (stack + 224)) (hq : Post a e m m') :
    VecAt m'.dmem v e ∧ capAt m'.dmem v = ncap e (capAt m.dmem v) ∧ lenAt m'.dmem v = lenAt m.dmem v ∧
    elems m'.dmem (ptrAt m'.dmem v) w (lenAt m.dmem v) = elems m.dmem (ptrAt m.dmem v) w (lenAt m.dmem v) ∧
    Moved m.dmem m'.dmem (ptrAt m.dmem v) (blkAt m.dmem v e) (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) a ∧
    SameOutside m.dmem m'.dmem (fun q => InRange v 16 q ∨ InRange (ptrAt m.dmem v) (blkAt m.dmem v e) q ∨
      InRange (ptrAt m'.dmem v) (ncap e (capAt m.dmem v) * e) q ∨ InRange base size q ∨
      InRange (W m) (stack + 216) q) ∧
    SavedOut m m' (InRange (ptrAt m.dmem v) (blkAt m.dmem v e)) := by
  have hs : selfOf m = v := hv
  have hc : capOf m = capAt m.dmem v := by unfold capOf capAt; rw [hs]
  have hp : ptrOf m = ptrAt m.dmem v := by unfold ptrOf ptrAt; rw [hs]
  have hos : osz e m = blkAt m.dmem v e := by unfold osz blkAt; rw [hc]
  have hnc : newCap e m = ncap e (capAt m.dmem v) := by unfold newCap ncap; rw [hc]
  have hlen := (hq.2.2.1).word (hdr_out hv hV hvM hvN hvG hvW hwN hq (o := 16) (by decide) (by decide))
  obtain ⟨h1, hM, hF, hS⟩ := hq
  rw [hp, hos, hnc, hs] at hM hF
  rw [hs, hnc] at h1
  rw [hp, hos] at hS
  have hvN' := hvN
  unfold NoWrap at hvN'
  have he8 : 8 ≤ e := by omega
  have hn1 : capAt m.dmem v + 1 ≤ ncap e (capAt m.dmem v) := by unfold ncap; omega
  have hle : ncap e (capAt m.dmem v) ≤ ncap e (capAt m.dmem v) * e := Nat.le_mul_of_pos_right _ (by omega)
  have hcap : capAt m'.dmem v = ncap e (capAt m.dmem v) := by
    unfold capAt
    rw [h1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hl : lenAt m'.dmem v = lenAt m.dmem v := by unfold lenAt; rw [hlen]
  have hpos : 0 < ncap e (capAt m.dmem v) * e := Nat.mul_pos (by omega) (by omega)
  have hold : ∀ i < 24, ¬InRange (ptrAt m.dmem v) (blkAt m.dmem v e) (v + BitVec.ofNat 64 i) := by
    intro i hi
    unfold blkAt
    split
    · intro h
      rw [inRange_iff (by have := (ptrAt m.dmem v).isLt; omega)] at h
      omega
    · next h0 =>
      obtain ⟨-, -, -, o4, -, o6⟩ := hV.own h0
      exact not_inRange_of_apart o6.symm hvN o4 hi
  refine ⟨⟨by rw [hl, hcap]; have := hV.le; omega, by rw [hcap]; omega, fun _ => ?_⟩, hcap, hl, ?_, hM, hF, hS⟩
  · rw [hcap]
    refine ⟨hM.1, hM.2.2.2.2.2.2.2.2.1, hM.2.2.1, hM.2.1, hM.2.2.2.1, ?_⟩
    exact apart_of_out hM.2.1 hpos (by decide) fun i hi => hM.not_new (hvM i hi) (hold i hi)
  · refine elems_moved fun i hi => hM.2.2.2.2.2.1 i ?_
    have e1 : 8 * (w * lenAt m.dmem v) = capAt m.dmem v * e := by
      rw [hfull, he, Nat.mul_comm (capAt m.dmem v), Nat.mul_assoc]
    have e2 : capAt m.dmem v * e ≤ ncap e (capAt m.dmem v) * e := Nat.mul_le_mul_right _ (by omega)
    unfold blkAt
    split
    · next h0 => rw [h0] at e1; omega
    · omega

end

end

end X86.Pilot.PushKit
