module

public import X86.Pilot.RHintDefs
public import X86.Pilot.NodeAggCallees

/-!
# `rhintOf` over an `RHint` in memory

`NodeAggCallees.rhView` clears only the owned vector's capacity and pointer, which no field overlaps (`lay_ok`), so
each field `rhintOf` reads of the view is the memory's `u32` there (`u32M`, `fields`), the memory's `wordN` where
mapped. `rhintOf_fst`, `rhintOf_fstN`: the kept words; `rhintOf_snd`: the sizes and the name, the view's vector bytes
(`view_snd`); `u32s_bytesAt`: an `AllocArm`'s sizes as the memory's `u32`s.
-/

namespace X86.Pilot.RHint

open X86 X86.Sym X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees
open X86.Pilot.ADCallees (bytesAt)

@[expose] public section

/-- The `u32` at `a`, an unmapped byte read as 0. -/
def u32M (d : DataMem) (a : BitVec 64) : Nat :=
  Nat.ofBytes ((List.range 4).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)

theorem addr (h : BitVec 64) (a b : Nat) : h + BitVec.ofNat 64 (a + b) = h + BitVec.ofNat 64 a + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem cls_val {t c : Nat} (h : Drop4.cls t = some c) : c = 8 ∨ c = 16 := by
  unfold Drop4.cls at h
  split at h
  · cases h
    exact Or.inr rfl
  · split at h
    · cases h
      exact Or.inl rfl
    · cases h

theorem bytesAt_get {d : DataMem} {a : BitVec 64} {n i : Nat} (hi : i < n) :
    (bytesAt d a n)[i]? = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  simp [bytesAt, hi]

theorem bytesAt_len (d : DataMem) (a : BitVec 64) (n : Nat) : (bytesAt d a n).length = n := by
  simp [bytesAt]

/-- **The view's byte `i`** outside the cleared capacity and pointer is the memory's. -/
theorem view_getD {d : DataMem} {h : BitVec 64} {i : Nat} (hi : i < 40)
    (hk : (Drop4.cls (Drop4.tg d h)).all (fun c => i < c || c + 16 ≤ i)) :
    (rhView d h).1.getD i 0 = (d.get? (h + BitVec.ofNat 64 i)).getD 0 := by
  unfold rhView rhVec
  rw [List.getD_eq_getElem?_getD]
  cases hc : Drop4.cls (Drop4.tg d h) with
  | none =>
    simp only [Option.map_none]
    rw [bytesAt_get hi, Option.getD_some]
  | some c =>
    rw [hc] at hk
    simp only [Option.all_some, Bool.or_eq_true, decide_eq_true_eq] at hk
    simp only [Option.map_some]
    have hc' := cls_val hc
    rcases hk with hk | hk
    · rw [List.getElem?_append_left (by simp [bytesAt_len]; omega),
        List.getElem?_append_left (by simp [bytesAt_len]; omega), bytesAt_get hk, Option.getD_some]
    · rw [List.getElem?_append_right (by simp [bytesAt_len]; omega), List.length_append, bytesAt_len,
        List.length_replicate, bytesAt_get (by omega), Option.getD_some, ← addr,
        show c + 16 + (i - (c + 16)) = i by omega]

/-- **The view's `u32` at `o`** outside the cleared capacity and pointer is the memory's. -/
theorem view_u32 {d : DataMem} {h : BitVec 64} {o : Nat} (ho : o + 4 ≤ 40)
    (hk : (Drop4.cls (Drop4.tg d h)).all (fun c => o + 4 ≤ c || c + 16 ≤ o)) :
    u32 (rhView d h).1 o = u32M d (h + BitVec.ofNat 64 o) := by
  unfold u32 u32M
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi4 := List.mem_range.mp hi
  rw [view_getD (by omega) ?_, addr]
  cases hc : Drop4.cls (Drop4.tg d h) with
  | none => rfl
  | some c =>
    rw [hc] at hk
    simp only [Option.all_some, Bool.or_eq_true, decide_eq_true_eq] at hk ⊢
    omega

theorem u32M_wordN {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : u32M d a = (wordN d a 4).toNat := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  have hl := natOfBytes_lt ((List.range 4).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simp only [List.length_map, List.length_range] at hl
  unfold wordN u32M
  rw [h, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by decide)))]

/-- Four little-endian bytes of a `u32`. -/
def le4 (x : Nat) : List UInt8 := (List.range 4).map fun i => byteOf (BitVec.ofNat 64 x) i

theorem ofBytes_le4 {x : Nat} (hx : x < 2 ^ 32) : Nat.ofBytes (le4 x) = x := by
  have h := ofBytes_byteOf (BitVec.ofNat 64 x) 0 4
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat] at h
  rw [ofBytes_natCast] at h
  have h2 : Nat.ofBytes (le4 x) = x % 2 ^ 64 % 2 ^ (8 * 4) := by exact_mod_cast h
  rw [h2, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hx]

/-- A `u32` stored at `a` reads back. -/
theorem u32M_stored {d : DataMem} {a : BitVec 64} {x : Nat} (hx : x < 2 ^ 32)
    (h : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 x) i)) : u32M d a = x := by
  unfold u32M
  rw [List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi), Option.getD_some]]
  exact ofBytes_le4 hx

/-- **Each field** the layout keeps is the memory's `u32` at its offset. -/
theorem fields {d : DataMem} {h : BitVec 64} (ht : Drop4.tg d h < 16) (f : Bool) :
    ∀ p ∈ lay (Drop4.tg d h) f, u32 (rhView d h).1 p.2 = u32M d (h + BitVec.ofNat 64 p.2) := fun p hp =>
  view_u32 (lay_ok _ ht f p hp).1 (lay_ok _ ht f p hp).2

/-- The tag, at 0. -/
theorem view_tag {d : DataMem} {h : BitVec 64} (hm : Mapped d h 4) : u32 (rhView d h).1 0 = Drop4.tg d h := by
  rw [view_u32 (by decide) ?_, show h + BitVec.ofNat 64 0 = h from BitVec.add_zero h, u32M_wordN hm]
  · rfl
  · cases hc : Drop4.cls (Drop4.tg d h) with
    | none => rfl
    | some c =>
      have := cls_val hc
      simp only [Option.all_some, Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- **The kept words**: the tag, then each field's `u32`. -/
theorem rhintOf_fst {d : DataMem} {h : BitVec 64} (hm : Mapped d h 4) (ht : Drop4.tg d h < 16) :
    (rhintOf (rhView d h).1 (rhView d h).2).1 = Drop4.tg d h ::
      (lay (Drop4.tg d h) (u32M d (h + BitVec.ofNat 64 32) = 1)).map fun p => u32M d (h + BitVec.ofNat 64 p.2) := by
  unfold rhintOf
  rw [view_tag hm]
  have hf : lay (Drop4.tg d h) (u32 (rhView d h).1 32 = 1) =
      lay (Drop4.tg d h) (u32M d (h + BitVec.ofNat 64 32) = 1) := by
    by_cases h11 : Drop4.tg d h = 11
    · rw [fields ht true (8, 32) (by rw [h11]; exact lay_11 _)]
    · exact (lay_flag _ ht _ h11).trans (lay_flag _ ht _ h11).symm
  rw [hf]
  exact congrArg (Drop4.tg d h :: ·) (List.map_congr_left fun p hp => fields ht _ p hp)

/-- **The kept words** of a mapped `RHint`: the tag, then each field's `wordN`. -/
theorem rhintOf_fstN {d : DataMem} {h : BitVec 64} {n : Nat} (hm : Mapped d h n) (h4 : 4 ≤ n)
    (ht : Drop4.tg d h < 16) (hn : ∀ f, ∀ p ∈ lay (Drop4.tg d h) f, p.2 + 4 ≤ n) :
    (rhintOf (rhView d h).1 (rhView d h).2).1 = Drop4.tg d h ::
      (lay (Drop4.tg d h) ((wordN d (h + BitVec.ofNat 64 32) 4).toNat = 1)).map
        fun p => (wordN d (h + BitVec.ofNat 64 p.2) 4).toNat := by
  rw [rhintOf_fst (fun i hi => hm i (by omega)) ht]
  have hf : lay (Drop4.tg d h) (u32M d (h + BitVec.ofNat 64 32) = 1) =
      lay (Drop4.tg d h) ((wordN d (h + BitVec.ofNat 64 32) 4).toNat = 1) := by
    by_cases h11 : Drop4.tg d h = 11
    · rw [u32M_wordN (hm.shift (hn true (8, 32) (by rw [h11]; exact lay_11 _)))]
    · exact (lay_flag _ ht _ h11).trans (lay_flag _ ht _ h11).symm
  rw [hf]
  exact congrArg (Drop4.tg d h :: ·) (List.map_congr_left fun p hp => u32M_wordN (hm.shift (hn _ p hp)))

/-- The view's vector bytes, where the tag owns one. -/
theorem view_snd {d : DataMem} {h : BitVec 64} {o e : Nat} (hv : rhVec (Drop4.tg d h) = some (o, e)) :
    (rhView d h).2 =
      bytesAt d (word d (h + BitVec.ofNat 64 (o + 8))) (e * (word d (h + BitVec.ofNat 64 (o + 16))).toNat) := by
  unfold rhView
  rw [hv]

/-- **The sizes and the name**: the view's vector, as `u32`s for tag 4, as bytes for tags 6, 7, 15. -/
theorem rhintOf_snd {d : DataMem} {h : BitVec 64} (hm : Mapped d h 4) :
    (rhintOf (rhView d h).1 (rhView d h).2).2 = (if Drop4.tg d h = 4 then u32s (rhView d h).2 else [],
      if Drop4.tg d h = 6 ∨ Drop4.tg d h = 7 ∨ Drop4.tg d h = 15 then (rhView d h).2 else []) := by
  unfold rhintOf
  rw [view_tag hm]

theorem bytesAt_add (d : DataMem) (p : BitVec 64) (a b : Nat) :
    bytesAt d p (a + b) = bytesAt d p a ++ bytesAt d (p + BitVec.ofNat 64 a) b := by
  unfold bytesAt
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i _ => by simp only [Function.comp_apply, addr]

/-- **An `AllocArm`'s sizes**: the `u32`s of a mapped vector. -/
theorem u32s_bytesAt (d : DataMem) : ∀ (n : Nat) (p : BitVec 64), Mapped d p (4 * n) →
    u32s (bytesAt d p (4 * n)) = (List.range n).map fun K => (wordN d (p + BitVec.ofNat 64 (4 * K)) 4).toNat
  | 0, _, _ => rfl
  | n + 1, p, hm => by
    have h0 : u32s (bytesAt d p 4 ++ bytesAt d (p + BitVec.ofNat 64 4) (4 * n)) =
        u32M d p :: u32s (bytesAt d (p + BitVec.ofNat 64 4) (4 * n)) := rfl
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, bytesAt_add, h0, u32s_bytesAt d n _ (fun i hi => by
      rw [← addr]; exact hm _ (by omega)), List.range_succ_eq_map, List.map_cons, List.map_map,
      u32M_wordN (fun i hi => hm i (by omega)), show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p]
    exact congrArg (_ :: ·) (List.map_congr_left fun K _ => by
      simp only [Function.comp_apply, ← addr, Nat.mul_succ, Nat.add_comm])

/-- **Stored sizes** read back. -/
theorem u32s_le4 : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 32) → u32s (l.flatMap le4) = l
  | [], _ => rfl
  | x :: l, hl => by
    have h0 : u32s ((x :: l).flatMap le4) = Nat.ofBytes (le4 x) :: u32s (l.flatMap le4) := rfl
    rw [h0, ofBytes_le4 (hl x List.mem_cons_self), u32s_le4 l fun y hy => hl y (List.mem_cons_of_mem x hy)]

end

end X86.Pilot.RHint
