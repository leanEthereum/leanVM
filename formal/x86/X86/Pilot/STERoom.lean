module

public import X86.Pilot.STEApp
public import X86.Pilot.GrowAmortized
public import X86.Pilot.GrowKit
public import X86.Pilot.STKAt

/-!
# `Hints::extend`: room for the append

`AG y z k d X`: the streams' headers at `y` and `z` (`z` holding `k` entries), their blocks, all apart, `X` (the
window, data memory) missing them. `Room y k d d1 X`: at `memcpy`'s call `y` has room for `k` more entries, its first
entries as at `d`, its block reallocated (`room_keep`: no growth; `room_grow`: `grow_amortized`'s postcondition).
`elems_bytes`, `elems_app`: three-word elements from bytes.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

theorem elems_bytes {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ u < 24 * n, d'.get? (p' + BitVec.ofNat 64 u) = d.get? (p + BitVec.ofNat 64 u)) :
    elems d' p' 3 n = elems d p 3 n :=
  List.map_congr_left fun j hj => List.map_congr_left fun i hi => word_shift fun k hk => by
    have := List.mem_range.mp hj
    have := List.mem_range.mp hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (by omega)

theorem elems_app {d d' : DataMem} {p p' q : BitVec 64} {n k : Nat}
    (h1 : ∀ u < 24 * n, d'.get? (p' + BitVec.ofNat 64 u) = d.get? (p + BitVec.ofNat 64 u))
    (h2 : ∀ u < 24 * k, d'.get? (p' + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 u) = d.get? (q + BitVec.ofNat 64 u)) :
    elems d' p' 3 (n + k) = elems d p 3 n ++ elems d q 3 k := by
  unfold elems
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · exact elems_bytes h1
  · refine List.map_congr_left fun j hj => List.map_congr_left fun i hi => word_shift fun b hb => ?_
    have := List.mem_range.mp hj
    have := List.mem_range.mp hi
    have e : p' + BitVec.ofNat 64 (8 * (3 * (n + j) + i)) + BitVec.ofNat 64 b =
        p' + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 (8 * (3 * j + i) + b) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [e, h2 _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel]

/-- **The two stream headers and their blocks**, apart; `X` (data memory) missing them. -/
structure AG (y z : BitVec 64) (k : Nat) (d : DataMem) (X : BitVec 64 → Prop) : Prop where
  yv : VecAt d y 24
  zv : VecAt d z 24
  zl : lenAt d z = k
  yM : Mapped d y 24
  yN : NoWrap y 24
  yG : Apart y 24 base size
  zM : Mapped d z 24
  zN : NoWrap z 24
  zG : Apart z 24 base size
  yz : Apart y 24 z 24
  Yz : SR (blkR d y 24) (z, 24)
  yZ : SR (y, 24) (blkR d z 24)
  YZ : SR (blkR d y 24) (blkR d z 24)
  yX : ∀ u < 24, ¬X (y + BitVec.ofNat 64 u)
  zX : ∀ u < 24, ¬X (z + BitVec.ofNat 64 u)
  YX : ∀ u < (blkR d y 24).2, ¬X ((blkR d y 24).1 + BitVec.ofNat 64 u)
  ZX : ∀ u < (blkR d z 24).2, ¬X ((blkR d z 24).1 + BitVec.ofNat 64 u)
  Xd : ∀ q, X q → (d.get? q).isSome
  XG : ∀ q, X q → ¬InRange base size q

/-- **Room for `k` entries** at `memcpy`'s call `d1`, from `d`. -/
def Room (y : BitVec 64) (k : Nat) (d d1 : DataMem) (X : BitVec 64 → Prop) : Prop :=
  VecAt d1 y 24 ∧ lenAt d1 y = lenAt d y ∧ lenAt d y + k ≤ capAt d1 y ∧
    (∀ u < 24 * lenAt d y, d1.get? (ptrAt d1 y + BitVec.ofNat 64 u) = d.get? (ptrAt d y + BitVec.ofNat 64 u)) ∧
    (∀ i < capAt d1 y * 24, ¬InRange (ptrAt d y) (blkAt d y 24) (ptrAt d1 y + BitVec.ofNat 64 i) →
      d.get? (ptrAt d1 y + BitVec.ofNat 64 i) = none) ∧
    (∀ a, (blkAt d y 24 ≠ 0 → a ≠ ptrAt d y) → (capAt d1 y ≠ 0 → a ≠ ptrAt d1 y) → live d1 a = live d a) ∧
    SameOutside d d1 (fun a => InRange y 24 a ∨ InRange (ptrAt d y) (blkAt d y 24) a ∨
      InRange (ptrAt d1 y) (capAt d1 y * 24) a ∨ InRange base size a ∨ X a) ∧
    KeptOut d d1 (InRange (ptrAt d y) (blkAt d y 24))

section
variable {y z : BitVec 64} {k : Nat} {d d1 : DataMem} {X : BitVec 64 → Prop}

theorem AG.live_eq (g : AG y z k d X) (hso : SameOutside d d1 X) : ∀ a, live d1 a = live d a := fun a => by
  rw [live_congr fun i hi => hso _ fun h => g.XG _ h (inRange_self hi)]

theorem AG.blkN (g : AG y z k d X) : (blkR d y 24).2 ≠ 0 → NoWrap (blkR d y 24).1 (blkR d y 24).2 :=
  fun h0 => (own_of g.yv h0).2.1

/-- **No growth**: writes into `X` only. -/
theorem room_keep (g : AG y z k d X) (hso : SameOutside d d1 X) (hk : Kept d d1)
    (hc : lenAt d y + k ≤ capAt d y) : Room y k d d1 X := by
  have kh : KB d d1 y 24 := fun u hu => hso _ (g.yX u hu)
  obtain ⟨cw, pw, lw⟩ := hdr_at (x := y) (x' := y) kh (Nat.le_refl _)
  have hcap : capAt d1 y = capAt d y := by unfold capAt; rw [cw]
  have hl := g.live_eq hso
  have hb : BK d d1 (blkR d y 24) := fun h0 => ⟨fun u hu => hso _ (g.YX u hu), hl _⟩
  have hle := g.yv.le
  refine ⟨vec_keep g.yv (by decide) kh hb, lw, by rw [hcap]; exact hc, fun u hu => ?_, fun i hi hn => ?_,
    fun a _ _ => hl a, fun a ha => hso a fun h => ha (.inr (.inr (.inr (.inr h)))), KeptOut.of_kept hk _⟩
  · have h0 : capAt d y ≠ 0 := by omega
    rw [pw]
    have := hb (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide))
    rw [blk_of h0] at this
    exact this.1 u (by omega)
  · rw [hcap] at hi
    have h0 : capAt d y ≠ 0 := by omega
    exfalso
    apply hn
    rw [pw]
    unfold blkAt
    simp only [h0, ↓reduceIte]
    exact inRange_self hi

end

end

end X86.Pilot.STE
