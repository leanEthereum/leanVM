module

public import Mathlib.Data.Nat.Bitwise

/-!
# hashbrown's `RawTable` and its lookup

A segment's overlay (`Segment.overlay`, `segments.rs:513`) is a `FastMap<u32, Over>`: a hashbrown
table hashed by `Fold` (`execute.rs:20`). `finish`'s fixups (`segments.rs:451`) look each fixup's
cell up in it. This module is that lookup on the table's values, in the shape of the machine code:

- `foldHash`: `Fold`'s hash of a `u32` key, `write_u32` from `Fold(0)`; `h2`, its top 7 bits, the
  control byte of a full bucket.
- `RawTable`: the buckets' count less one (`mask`), the count of entries (`items`), the control
  bytes (`ctrl`, the `mask + 16` a group load at a bucket reads: the buckets', then the trailing
  group's; hashbrown's static empty table has only these 16), and each bucket's key and value.
- `RawTable.probe`, `RawTable.find`: hashbrown's `find` on SSE2 groups of 16 control bytes: in the
  group at `pos`, the first byte (lowest bit first) equal to `h2` whose bucket holds the key; else
  absent if the group holds an `EMPTY` byte; else the next group, triangularly (`probeAt`).
- `RawTable.Rep t m`: `t` holds the map `m`: a full control byte in any group names a bucket of
  `m`, and each key of `m` lies in its probe sequence before any group with an `EMPTY` byte
  (hashbrown's insertion invariant, `Reach`), and a table of no entries holds none.
- `find_some`, `find_of_mem`, `find_of_not_mem`: on a table holding `m`, `find` finds a key of `m`
  at a bucket holding it, finds nothing it does not hold, and finds every key `m` holds.
-/

namespace ProverAsm.Model.Segments

@[expose] public section

/-- hashbrown's `EMPTY` control byte. -/
def ctrlEmpty : UInt8 := 0xFF

/-- `Fold`'s hash of a `u32` key (`execute.rs:34`): the 128-bit product with
`0x9e3779b97f4a7c15`, its halves xored. -/
def foldHash (k : Nat) : Nat :=
  let p := k % 2 ^ 32 * 0x9e3779b97f4a7c15
  (p % 2 ^ 64) ^^^ (p / 2 ^ 64)

/-- hashbrown's `h2`: a hash's top 7 bits, a full bucket's control byte. -/
def h2 (h : Nat) : UInt8 := UInt8.ofNat (h / 2 ^ 57)

/-- A `RawTable<(u32, V)>`'s values: `mask + 1` buckets, the count of full ones (`items`), the
control bytes `ctrl i` for `i < mask + 16` (the bytes a group load at a bucket reads), and bucket
`i`'s key and value. -/
structure RawTable (V : Type) where
  mask : Nat
  items : Nat
  ctrl : Nat → UInt8
  key : Nat → Nat
  val : Nat → V

variable {V : Type}

namespace RawTable

/-- Byte `j` of the group at `pos` matches `k`: it is `k`'s `h2` and its bucket holds `k`. -/
def hit (t : RawTable V) (k pos j : Nat) : Bool :=
  t.ctrl (pos + j) == h2 (foldHash k) && t.key ((pos + j) &&& t.mask) == k

/-- hashbrown's probe for `k` from the group at `pos`, `stride` its triangular step so far, for at
most `fuel` groups: the first matching byte's bucket; none at a group with an `EMPTY` byte;
else the next group, at `pos + stride + 16`. -/
def probe (t : RawTable V) (k : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pos, stride =>
    match (List.range 16).find? (t.hit k pos) with
    | some j => some ((pos + j) &&& t.mask)
    | none =>
      if (List.range 16).any fun j ↦ t.ctrl (pos + j) == ctrlEmpty then none
      else t.probe k fuel ((pos + stride + 16) &&& t.mask) (stride + 16)

/-- hashbrown's `find` for `k`: the probe from its hash's group, for as many groups as buckets. -/
def find (t : RawTable V) (k : Nat) : Option Nat :=
  t.probe k (t.mask + 1) (foldHash k &&& t.mask) 0

/-- The probe sequence from hash `h`: group `n`'s position. -/
def probeAt (t : RawTable V) (h : Nat) : Nat → Nat
  | 0 => h &&& t.mask
  | n + 1 => (t.probeAt h n + 16 * n + 16) &&& t.mask

/-- **`t` holds the map `m`**: a full control byte (below `0x80`) in any group names a bucket
holding a key of `m` with its value; each key of `m` lies in a group of its probe sequence, at a
byte equal to its `h2`, with no `EMPTY` byte in the groups before; with no entries, `m` is
empty. -/
structure Rep (t : RawTable V) (m : Nat → Option V) : Prop where
  full : ∀ i < t.mask + 16, (t.ctrl i).toNat < 0x80 →
    m (t.key (i &&& t.mask)) = some (t.val (i &&& t.mask))
  reach : ∀ k v, m k = some v → ∃ n < t.mask + 1, ∃ j < 16,
    t.ctrl (t.probeAt (foldHash k) n + j) = h2 (foldHash k) ∧
    t.key ((t.probeAt (foldHash k) n + j) &&& t.mask) = k ∧
    ∀ n' < n, ∀ j' < 16, t.ctrl (t.probeAt (foldHash k) n' + j') ≠ ctrlEmpty
  items : t.items = 0 → ∀ k, m k = none

theorem foldHash_lt (k : Nat) : foldHash k < 2 ^ 64 := by
  unfold foldHash
  refine Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.div_lt_of_lt_mul ?_)
  have := Nat.mod_lt k (show 0 < 2 ^ 32 by decide)
  calc k % 2 ^ 32 * 0x9e3779b97f4a7c15 < 2 ^ 32 * 0x9e3779b97f4a7c15 :=
        Nat.mul_lt_mul_of_pos_right this (by decide)
    _ ≤ 2 ^ 64 * 2 ^ 64 := by decide

/-- A key's `h2` is a full control byte. -/
theorem h2_lt (k : Nat) : (h2 (foldHash k)).toNat < 0x80 := by
  have h := foldHash_lt k
  have : foldHash k / 2 ^ 57 < 0x80 := Nat.div_lt_of_lt_mul (by omega)
  rw [h2, UInt8.toNat_ofNat']
  omega

theorem probeAt_le (t : RawTable V) (h : Nat) : ∀ n, t.probeAt h n ≤ t.mask
  | 0 => Nat.and_le_right
  | _ + 1 => Nat.and_le_right

/-- What the probe finds is a matching byte's bucket, in a group at or below `mask`. -/
theorem probe_some (t : RawTable V) (k : Nat) :
    ∀ fuel pos stride i, pos ≤ t.mask → t.probe k fuel pos stride = some i →
      ∃ p ≤ t.mask, ∃ j < 16, t.hit k p j = true ∧ i = (p + j) &&& t.mask
  | 0, _, _, _, _, h => by simp [probe] at h
  | fuel + 1, pos, stride, i, hp, h => by
    simp only [probe] at h
    split at h
    · rename_i j hj
      cases h
      exact ⟨pos, hp, j, List.mem_range.1 (List.mem_of_find?_eq_some hj),
        List.find?_some hj, rfl⟩
    · split at h
      · cases h
      · exact probe_some t k fuel _ _ i Nat.and_le_right h

/-- The probe finds a key that lies in a group of its sequence from group `s` on, with no `EMPTY`
byte in the groups before it. -/
theorem probe_reach (t : RawTable V) (k h : Nat) :
    ∀ fuel s, (∃ n, s ≤ n ∧ n < s + fuel ∧ (∃ j < 16, t.hit k (t.probeAt h n) j = true) ∧
        ∀ n', s ≤ n' → n' < n → ∀ j < 16, t.ctrl (t.probeAt h n' + j) ≠ ctrlEmpty) →
      ∃ i, t.probe k fuel (t.probeAt h s) (16 * s) = some i
  | 0, _, ⟨_, h1, h2, _⟩ => by omega
  | fuel + 1, s, ⟨n, h1, h2, ⟨j, hj, hh⟩, hne⟩ => by
    simp only [probe]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      have hs : s ≠ n := by
        rintro rfl
        exact List.find?_eq_none.1 hn j (List.mem_range.2 hj) hh
      have hany : ((List.range 16).any fun j ↦ t.ctrl (t.probeAt h s + j) == ctrlEmpty) =
          false := by
        rw [List.any_eq_false]
        intro j' hj' he
        exact hne s le_rfl (by omega) j' (List.mem_range.1 hj') (beq_iff_eq.1 he)
      rw [hany]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := probe_reach t k h fuel (s + 1)
        ⟨n, by omega, by omega, ⟨j, hj, hh⟩, fun n' h1' h2' ↦ hne n' (by omega) h2'⟩
      rwa [show t.probeAt h (s + 1) = (t.probeAt h s + 16 * s + 16) &&& t.mask from rfl,
        show 16 * (s + 1) = 16 * s + 16 by omega] at this

/-- **`find` finds a key of `m` at a bucket holding it.** -/
theorem find_some {t : RawTable V} {m : Nat → Option V} (hr : t.Rep m) {k i : Nat}
    (h : t.find k = some i) : t.key i = k ∧ m k = some (t.val i) := by
  obtain ⟨p, hp, j, hj, hh, rfl⟩ := probe_some t k _ _ _ _ Nat.and_le_right h
  simp only [hit, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨hc, hk⟩ := hh
  refine ⟨hk, ?_⟩
  have := hr.full (p + j) (by omega) (by rw [hc]; exact h2_lt k)
  rwa [hk] at this

/-- **`find` finds nothing `m` does not hold.** -/
theorem find_of_not_mem {t : RawTable V} {m : Nat → Option V} (hr : t.Rep m) {k : Nat}
    (hk : m k = none) : t.find k = none := by
  rcases h : t.find k with _ | i
  · rfl
  · rw [(find_some hr h).2] at hk
    cases hk

/-- **`find` finds every key `m` holds**, at a bucket holding its value. -/
theorem find_of_mem {t : RawTable V} {m : Nat → Option V} (hr : t.Rep m) {k : Nat} {v : V}
    (hk : m k = some v) : ∃ i, t.find k = some i ∧ t.key i = k ∧ t.val i = v := by
  obtain ⟨n, hn, j, hj, hc, hkey, hne⟩ := hr.reach k v hk
  obtain ⟨i, hi⟩ := probe_reach t k (foldHash k) (t.mask + 1) 0
    ⟨n, Nat.zero_le _, by omega, ⟨j, hj, by simp [hit, hc, hkey]⟩,
      fun n' _ h' ↦ hne n' h'⟩
  have hf : t.find k = some i := hi
  obtain ⟨h1, h2⟩ := find_some hr hf
  rw [hk] at h2
  exact ⟨i, hf, h1, (Option.some.inj h2).symm⟩

end RawTable

end

end ProverAsm.Model.Segments
