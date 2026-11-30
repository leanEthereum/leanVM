module

public import X86.Pilot.SdHead
public import X86.Pilot.ByteVecKit

/-!
# `statement_digest`: places as numbers

A byte of the frame or of a callee's stack as a number (`zr`, `zr'`), in the stack below the return address (`inK`); a
range apart from the stack misses it (`outK`); a walk's writes within one window (`walkIv`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- A walk's writes within `[lo, hi)` of its region. -/
theorem walkIv {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun p => decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) {b : Nat} {q : BitVec 64}
    (h : ∃ p ∈ lim, b + p.2.1 ≤ q.toNat ∧ q.toNat < b + p.2.2) : b + lo ≤ q.toNat ∧ q.toNat < b + hi := by
  obtain ⟨p, hp, h1, h2⟩ := h
  have := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  omega

section
variable [AllocModel]

/-- A byte at an offset of the frame, as a number. -/
theorem zr {m : MachineData} (g : Geo m) {o n : Nat} (ho : o + n ≤ 288) {q : BitVec 64}
    (h : InRange (Z m + BitVec.ofNat 64 o) n q) : (Z m).toNat + o ≤ q.toNat ∧ q.toNat < (Z m).toNat + o + n := by
  have hZ := g.hZ; have h0 := g.h0; have e0 := g.e0
  by_cases hn : n = 0
  · subst hn; unfold InRange at h; omega
  have hz := zN g (a := o) (by omega)
  rw [inRange_iff (by rw [hz]; omega_only [hZ, h0, e0, ho]), hz] at h
  exact ⟨h.1, by omega⟩

/-- A byte below the frame, as a number. -/
theorem zr' {m : MachineData} (g : Geo m) {a n : Nat} (ha : a ≤ stack + 2144) (hn : n ≤ a + 288) {q : BitVec 64}
    (h : InRange (Z m - BitVec.ofNat 64 a) n q) : (Z m).toNat - a ≤ q.toNat ∧ q.toNat < (Z m).toNat - a + n := by
  have hZ := g.hZ; have h0 := g.h0; have e0 := g.e0
  have hz := zSub g ha
  rw [inRange_iff (by rw [hz]; omega_only [hZ, h0, e0, ha, hn]), hz] at h
  exact h

/-- A byte of the stack below the return address. -/
theorem inK {m : MachineData} (g : Geo m) {q : BitVec 64} (h1 : (Z m).toNat - (stack + 2144) ≤ q.toNat)
    (h2 : q.toNat < (Z m).toNat + 280) : InRange (K m) (stack + 2424) q := by
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0
  rw [inRange_iff (by omega_only [hK, k0])]
  omega_only [h1, h2, hZ, hK, h0]

/-- A range apart from the stack misses it. -/
theorem outK {m : MachineData} (g : Geo m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (hA : Apart a n (K m) (stack + 2432)) {j : Nat} (hj : j < n) :
    ¬InRange (K m) (stack + 2424) (a + BitVec.ofNat 64 j) := by
  have hK := g.hK; have h0 := g.h0; have k0 := g.k0
  unfold NoWrap at hn
  unfold Apart at hA
  rw [inRange_iff (by omega_only [hK, k0]), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A word of a range apart from the stack, as at the entry. -/
theorem wordK {m : MachineData} (g : Geo m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (K m) (stack + 2424)))
    {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (hA : Apart a n (K m) (stack + 2432)) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by rw [← add_ofNat_add]; exact outK g hn hA (by omega)

/-- The bytes of a range apart from the stack, as at the entry. -/
theorem bytesK {m : MachineData} (g : Geo m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (K m) (stack + 2424)))
    {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (hA : Apart a n (K m) (stack + 2432)) :
    bytesOf d a n = bytesOf m.dmem a n :=
  ByteVecKit.bytesOf_congr hf fun _ hj => outK g hn hA hj

/-- Known bytes of a range apart from the stack, kept. -/
theorem bytesAtK {m : MachineData} (g : Geo m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (K m) (stack + 2424))) {a : BitVec 64} {bs : List UInt8}
    (hb : BytesAt m.dmem a bs) (hn : NoWrap a bs.length) (hA : Apart a bs.length (K m) (stack + 2432)) :
    BytesAt d a bs := fun i hi => by rw [hf _ (outK g hn hA hi)]; exact hb i hi

/-- `q` in `[a, b)`, as numbers. -/
def Iv (a b : Nat) (q : BitVec 64) : Prop := a ≤ q.toNat ∧ q.toNat < b

/-- A word of the frame kept through a change within two windows it misses. -/
theorem keepIv {m : MachineData} (g : Geo m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {a b a' b' : Nat} (hX : ∀ q, X q → Iv a b q ∨ Iv a' b' q) {o : Nat} (ho : o + 8 ≤ 288)
    (h1 : (Z m).toNat + o + 8 ≤ a ∨ b ≤ (Z m).toNat + o) (h2 : (Z m).toNat + o + 8 ≤ a' ∨ b' ≤ (Z m).toNat + o) :
    word d' (Z m + BitVec.ofNat 64 o) = word d (Z m + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => by
    have e := zN g (a := o + j) (by omega)
    rw [← add_ofNat_add] at hx
    rcases hX _ hx with ⟨x1, x2⟩ | ⟨x1, x2⟩ <;> rw [e] at x1 x2 <;> omega

/-- Words of the frame kept through a change within two windows they miss. -/
theorem wordsIv {m : MachineData} (g : Geo m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {a b a' b' : Nat} (hX : ∀ q, X q → Iv a b q ∨ Iv a' b' q) {xs : List (Nat × BitVec 64)} (h : WordsAt d (Z m) xs)
    (hxs : ∀ p ∈ xs, p.1 + 8 ≤ 288 ∧ ((Z m).toNat + p.1 + 8 ≤ a ∨ b ≤ (Z m).toNat + p.1) ∧
      ((Z m).toNat + p.1 + 8 ≤ a' ∨ b' ≤ (Z m).toNat + p.1)) : WordsAt d' (Z m) xs := fun p hp => by
  obtain ⟨h0, h1, h2⟩ := hxs p hp
  rw [keepIv g hf hX h0 h1 h2]
  exact h p hp

/-- The stack below the return address through a change within two windows inside it. -/
theorem frIv {m : MachineData} (g : Geo m) {d d' : DataMem}
    (hfr : SameOutside m.dmem d (InRange (K m) (stack + 2424))) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {a b a' b' : Nat} (hX : ∀ q, X q → Iv a b q ∨ Iv a' b' q) (ha : (Z m).toNat - (stack + 2144) ≤ a)
    (hb : b ≤ (Z m).toNat + 280) (ha' : (Z m).toNat - (stack + 2144) ≤ a') (hb' : b' ≤ (Z m).toNat + 280) :
    SameOutside m.dmem d' (InRange (K m) (stack + 2424)) :=
  (hfr.trans hf).mono fun q hq => hq.elim id fun hq => by
    rcases hX q hq with ⟨x1, x2⟩ | ⟨x1, x2⟩
    · exact inK g (by omega) (by omega)
    · exact inK g (by omega) (by omega)

/-- `hash_from_state`'s change, as windows. -/
theorem ivHfs {m : MachineData} (g : Geo m) :
    ∀ q, (InRange (Z m + BitVec.ofNat 64 72) 32 q ∨ InRange (Z m - BitVec.ofNat 64 824) 832 q) →
      Iv ((Z m).toNat + 72) ((Z m).toNat + 104) q ∨ Iv ((Z m).toNat - 824) ((Z m).toNat + 8) q := fun q hq => by
  have hZ := g.hZ; have h0 := g.h0
  rcases hq with hq | hq
  · have := zr g (o := 72) (by omega) hq
    exact .inl ⟨this.1, by omega⟩
  · have := zr' g (a := 824) (by omega) (by omega) hq
    exact .inr ⟨this.1, by omega⟩

/-- `hash_to_scalars`'s change, as windows. -/
theorem ivHts {m : MachineData} (g : Geo m) {o : Nat} (ho : o + 32 ≤ 288) :
    ∀ q, (InRange (Z m + BitVec.ofNat 64 o) 32 q ∨ InRange (Z m - BitVec.ofNat 64 56) 64 q) →
      Iv ((Z m).toNat + o) ((Z m).toNat + o + 32) q ∨ Iv ((Z m).toNat - 56) ((Z m).toNat + 8) q := fun q hq => by
  have hZ := g.hZ; have h0 := g.h0
  rcases hq with hq | hq
  · exact .inl (zr g ho hq)
  · have := zr' g (a := 56) (by omega) (by omega) hq
    exact .inr ⟨this.1, by omega⟩

omit [AllocModel] in
/-- A walk's writes within `[lo, hi)` of the frame, as windows. -/
theorem ivWalk {m : MachineData} {lim : List (Nat × Nat × Nat)} {lo hi : Nat}
    (hl : lim.all (fun p => decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) :
    ∀ q, (∃ p ∈ lim, (Z m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (Z m).toNat + p.2.2) →
      Iv ((Z m).toNat + lo) ((Z m).toNat + hi) q ∨ Iv ((Z m).toNat + lo) ((Z m).toNat + hi) q :=
  fun _ hq => .inl (walkIv hl hq)

end

end

end X86.Pilot.Sd
