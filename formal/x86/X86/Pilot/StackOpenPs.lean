module

public import X86.Pilot.StackOpenDefs

/-!
# `stack_open::open`: the transcript's state reads only its bytes

`psOf_congr`: two memories that agree at every byte `PsBytes` names give one prover state. Every step of `open` that
writes only the frame, fresh blocks, the registry or blocks apart from the transcript's keeps the state it reads.
-/

namespace X86.Pilot.StackOpenPs

open X86 X86.Model X86.Pilot.PushKit X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs

@[expose] public section

/-- The byte at offset `o < n` lies in the `n` bytes from `a`. -/
theorem inR {a : BitVec 64} {o n : Nat} (h : o < n) : InRange a n (a + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-- A word at offset `o` with `o + 8 ≤ n` of a range on which the memories agree. -/
theorem word_in {d d' : DataMem} {a : BitVec 64} {o n : Nat} (ho : o + 8 ≤ n)
    (h : ∀ q, InRange a n q → d'.get? q = d.get? q) : word d' (at' a o) = word d (at' a o) :=
  word_congr fun i hi => h _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inR (by omega))

/-- A vector's header (24 bytes) inside a range on which the memories agree. -/
theorem hdr_in {d d' : DataMem} {a : BitVec 64} {o n : Nat} (ho : o + 24 ≤ n)
    (h : ∀ q, InRange a n q → d'.get? q = d.get? q) :
    ptrAt d' (at' a o) = ptrAt d (at' a o) ∧ lenAt d' (at' a o) = lenAt d (at' a o) := by
  have h8 := word_in (o := o + 8) (by omega) h
  have h16 := word_in (o := o + 16) (by omega) h
  rw [at', BitVec.ofNat_add, ← BitVec.add_assoc] at h8 h16
  exact ⟨h8, by unfold lenAt; rw [h16]⟩

/-- The `n` elements of `w` words at `p`, the memories agreeing on their bytes. -/
theorem elems_in {d d' : DataMem} {p : BitVec 64} {w n : Nat}
    (h : ∀ q, InRange p (8 * w * n) q → d'.get? q = d.get? q) : elems d' p w n = elems d p w n := by
  unfold elems elem
  refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => ?_
  have hj := List.mem_range.mp hj
  have hi := List.mem_range.mp hi
  have hle : 8 * (w * j + i) + 8 ≤ 8 * w * n := by
    have : w * j + i + 1 ≤ w * n := by
      have : w * (j + 1) ≤ w * n := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at this
      omega
    rw [Nat.mul_assoc]
    omega
  exact word_in hle h

/-- `wsAt`'s words, the memories agreeing on their bytes. -/
theorem wsAt_in {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : ∀ q, InRange p (8 * n) q → d'.get? q = d.get? q) :
    wsAt d' p n = wsAt d p n :=
  List.map_congr_left fun i hi => word_in (by have := List.mem_range.mp hi; omega) h

/-- A byte of the `m` bytes at `a + o` lies in the `n` bytes at `a` when `o + m ≤ n`. -/
theorem inR_shift {a q : BitVec 64} {o m n : Nat} (h : InRange (a + BitVec.ofNat 64 o) m q) (hle : o + m ≤ n) :
    InRange a n q := by
  unfold InRange at *
  have e : q - a = (q - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le ((q - (a + BitVec.ofNat 64 o)).toNat + o % 2 ^ 64) (2 ^ 64)
  have h2 := Nat.mod_le o (2 ^ 64)
  omega

/-- A path, the memories agreeing on its header, leaf and siblings. -/
theorem pathAt_in {d d' : DataMem} {a : BitVec 64} (h0 : ∀ q, InRange a 56 q → d'.get? q = d.get? q)
    (hl : ∀ q, InRange (ptrAt d a) (8 * lenAt d a) q → d'.get? q = d.get? q)
    (hs : ∀ q, InRange (ptrAt d (at' a 24)) (32 * lenAt d (at' a 24)) q → d'.get? q = d.get? q) :
    pathAt d' a = pathAt d a := by
  obtain ⟨p0, l0⟩ := hdr_in (o := 0) (by decide) h0
  obtain ⟨p24, l24⟩ := hdr_in (o := 24) (by decide) h0
  have h48 := word_in (o := 48) (by decide) h0
  simp only [at', BitVec.add_zero] at p0 l0
  unfold pathAt vecW
  simp only [at'] at h48 p24 l24 hs ⊢
  rw [h48, p0, l0, l24, p24, wsAt_in hl]
  congr 1
  refine List.map_congr_left fun j hj => wsAt_in fun q hq => hs q (inR_shift hq ?_)
  have hj := List.mem_range.mp hj
  omega

/-- A vector of paths, the memories agreeing on its header, its elements and each path's leaf and siblings. -/
theorem pathsAt_in {d d' : DataMem} {v : BitVec 64} (hp : ptrAt d' v = ptrAt d v) (hn : lenAt d' v = lenAt d v)
    (h0 : ∀ q, InRange (ptrAt d v) (56 * lenAt d v) q → d'.get? q = d.get? q)
    (hj : ∀ j < lenAt d v, let a := at' (ptrAt d v) (56 * j);
      (∀ q, InRange (ptrAt d a) (8 * lenAt d a) q → d'.get? q = d.get? q) ∧
      ∀ q, InRange (ptrAt d (at' a 24)) (32 * lenAt d (at' a 24)) q → d'.get? q = d.get? q) :
    pathsAt d' v = pathsAt d v := by
  unfold pathsAt
  rw [hp, hn]
  refine List.map_congr_left fun j hm => ?_
  have hm := List.mem_range.mp hm
  exact pathAt_in (fun q hq => h0 q (inR_shift hq (by omega))) (hj j hm).1 (hj j hm).2

/-- **The prover state reads only `PsBytes`.** -/
theorem psOf_congr {d d' : DataMem} {p : BitVec 64} (h : ∀ q, PsBytes d p q → d'.get? q = d.get? q) :
    psOf d' p = psOf d p := by
  have h280 : ∀ q, InRange p 280 q → d'.get? q = d.get? q := fun q hq => h q (.inl hq)
  obtain ⟨sp, sl⟩ := hdr_in (o := 232) (by decide) h280
  obtain ⟨mp, ml⟩ := hdr_in (o := 256) (by decide) h280
  have hg : d'.get? p = d.get? p := by
    have := h280 (p + BitVec.ofNat 64 0) (inR (by decide))
    rwa [BitVec.add_zero] at this
  have hw : ∀ o, o + 8 ≤ 280 → word d' (at' p o) = word d (at' p o) := fun o ho => word_in ho h280
  unfold psOf
  simp only [hg, hw 8 (by decide), hw 16 (by decide), hw 224 (by decide), sp, sl, mp, ml]
  have ht : (fun j => if j < 25 then word d' (at' p (24 + 8 * j)) else 0) =
      (fun j => if j < 25 then word d (at' p (24 + 8 * j)) else 0) := by
    funext j
    split
    · exact hw _ (by omega)
    · rfl
  have hs : ∀ q, InRange (ptrAt d (at' p 232)) (8 * 2 * lenAt d (at' p 232)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inl (by rwa [show 8 * 2 * lenAt d (at' p 232) = 16 * lenAt d (at' p 232) from
      by omega] at hq)))
  rw [ht, elems_in hs]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hv : ∀ q, InRange (ptrAt d (at' p 256)) (24 * lenAt d (at' p 256)) q → d'.get? q = d.get? q :=
    fun q hq => h q (.inr (.inr (.inl hq)))
  obtain ⟨vp, vl⟩ := hdr_in (o := 24 * i) (by omega) hv
  exact pathsAt_in vp vl (fun q hq => h q (.inr (.inr (.inr ⟨i, hi, .inl hq⟩))))
    fun j hj => ⟨fun q hq => h q (.inr (.inr (.inr ⟨i, hi, .inr ⟨j, hj, .inl hq⟩⟩))),
      fun q hq => h q (.inr (.inr (.inr ⟨i, hi, .inr ⟨j, hj, .inr hq⟩⟩)))⟩

end

end X86.Pilot.StackOpenPs
