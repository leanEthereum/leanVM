module

public import X86Bridge.PinChildRoomB
public import X86.Pilot.EndGate
public import X86.Pilot.ImageFacts
public import X86.Pilot.NewCall0XKit4

/-!
# Byte layouts for a machine holding a child's values

`blocks N L f`: `N` blocks of `L` bytes, block `u` holding `f u` padded with zeros (`blocks_at`: block `u` is at
`u * L`); `wl vs`: words little-endian (`word_at`: word `i` is at `8 i`). Addresses are `aN o`, `o` bytes past `2 ^ 42`
(`EndGate`'s input address, where nothing of the image lies).
-/

@[expose] public section

namespace X86Bridge.Pin

open X86 X86.Pilot.ImageFacts

/-- `xs` padded with zeros to `n` bytes. -/
def padZ (n : ℕ) (xs : List UInt8) : List UInt8 := xs ++ List.replicate (n - xs.length) 0

theorem padZ_length {n : ℕ} {xs : List UInt8} (h : xs.length ≤ n) : (padZ n xs).length = n := by
  simp only [padZ, List.length_append, List.length_replicate]
  omega

/-- `N` blocks of `L` bytes, block `u` holding `f u`. -/
def blocks (N L : ℕ) (f : ℕ → List UInt8) : List UInt8 := (List.range N).flatMap fun u => padZ L (f u)

theorem blocks_succ (N L : ℕ) (f : ℕ → List UInt8) : blocks (N + 1) L f = blocks N L f ++ padZ L (f N) := by
  simp only [blocks, List.range_succ, List.flatMap_append, List.flatMap_singleton]

theorem blocks_length {L : ℕ} {f : ℕ → List UInt8} (hf : ∀ u, (f u).length ≤ L) :
    ∀ N, (blocks N L f).length = N * L
  | 0 => by simp [blocks]
  | N + 1 => by
    rw [blocks_succ, List.length_append, blocks_length hf N, padZ_length (hf N), Nat.succ_mul]

/-- **Bytes at a concatenation with a padded head**: the head at `a`, the rest `n` bytes on. -/
theorem seg {d : DataMem} {a : BitVec 64} {n : ℕ} {xs rest : List UInt8} (h : BytesAt d a (padZ n xs ++ rest))
    (hn : xs.length ≤ n) : BytesAt d a xs ∧ BytesAt d (a + BitVec.ofNat 64 n) rest := by
  obtain ⟨h1, h2⟩ := X86.Pilot.EndGate.BytesAt.split h
  rw [padZ_length hn] at h2
  exact ⟨(X86.Pilot.EndGate.BytesAt.split h1).1, h2⟩

/-- **Block `u`** of bytes at `a`. -/
theorem blocks_at {d : DataMem} {a : BitVec 64} {L : ℕ} {f : ℕ → List UInt8} (hf : ∀ u, (f u).length ≤ L) :
    ∀ {N u : ℕ}, BytesAt d a (blocks N L f) → u < N → BytesAt d (a + BitVec.ofNat 64 (u * L)) (f u)
  | 0, _, _, hu => absurd hu (Nat.not_lt_zero _)
  | N + 1, u, h, hu => by
    rw [blocks_succ] at h
    obtain ⟨h1, h2⟩ := X86.Pilot.EndGate.BytesAt.split h
    by_cases e : u < N
    · exact blocks_at hf h1 e
    · obtain rfl : u = N := by omega
      rw [blocks_length hf] at h2
      exact (X86.Pilot.EndGate.BytesAt.split h2).1

/-- Words, little-endian. -/
def wl (vs : List (BitVec 64)) : List UInt8 := vs.flatMap (leBytesOf 8)

theorem le8_length (v : BitVec 64) : (leBytesOf 8 v).length = 8 := by simp [leBytesOf]

theorem wl_length (vs : List (BitVec 64)) : (wl vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [wl, List.flatMap_cons, List.length_append, le8_length, List.length_cons] at ih ⊢
    rw [ih]
    ring

theorem word_le8 {d : DataMem} {a v : BitVec 64} {rest : List UInt8} (h : BytesAt d a (leBytesOf 8 v ++ rest)) :
    word d a = v := by
  rw [word_of_bytesAt h (by simp [leBytesOf]), List.take_left' (le8_length v), ofBytes_leBytesOf,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Word `i`** of words at `a`. -/
theorem words_at {d : DataMem} : ∀ {vs : List (BitVec 64)} {a : BitVec 64}, BytesAt d a (wl vs) →
    ∀ i (hi : i < vs.length), word d (a + BitVec.ofNat 64 (8 * i)) = vs[i]
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | v :: vs, a, h, i, hi => by
    have h' : BytesAt d a (leBytesOf 8 v ++ wl vs) := h
    cases i with
    | zero =>
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact word_le8 h'
    | succ i =>
      have := words_at (X86.Pilot.EndGate.BytesAt.split h').2 i (by simpa using hi)
      rw [le8_length, BitVec.add_assoc, ← BitVec.ofNat_add] at this
      rw [show 8 * (i + 1) = 8 + 8 * i by ring]
      exact this

/-! ## Addresses past `2 ^ 42` -/

/-- `o` bytes past `2 ^ 42`. -/
def aN (o : ℕ) : BitVec 64 := BitVec.ofNat 64 (2 ^ 42 + o)

theorem aN_add {x y z : ℕ} (h : x + y = z) : aN x + BitVec.ofNat 64 y = aN z := by
  rw [aN, ← BitVec.ofNat_add, Nat.add_assoc, h]
  rfl

theorem aN_toNat {o : ℕ} (h : o < 2 ^ 63) : (aN o).toNat = 2 ^ 42 + o := by
  rw [aN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Word `i`** of words at `aN o`, at its address. -/
theorem word_at {d : DataMem} {o : ℕ} {vs : List (BitVec 64)} (h : BytesAt d (aN o) (wl vs)) (i : ℕ)
    (hi : i < vs.length) {a : BitVec 64} (ha : a = aN (o + 8 * i)) : word d a = vs[i] := by
  rw [ha, ← aN_add rfl]
  exact words_at h i hi

theorem blocks_atN {d : DataMem} {o L : ℕ} {f : ℕ → List UInt8} (hf : ∀ u, (f u).length ≤ L) {N u : ℕ}
    (h : BytesAt d (aN o) (blocks N L f)) (hu : u < N) : BytesAt d (aN (o + u * L)) (f u) := by
  rw [← aN_add rfl]
  exact blocks_at hf h hu

theorem segN {d : DataMem} {o n : ℕ} {xs rest : List UInt8} (h : BytesAt d (aN o) (padZ n xs ++ rest))
    (hn : xs.length ≤ n) : BytesAt d (aN o) xs ∧ BytesAt d (aN (o + n)) rest := by
  obtain ⟨h1, h2⟩ := seg h hn
  rw [aN_add rfl] at h2
  exact ⟨h1, h2⟩

theorem segA {d : DataMem} {o n o' : ℕ} {xs rest : List UInt8} (h : BytesAt d (aN o) (padZ n xs ++ rest))
    (hn : xs.length ≤ n) (he : o + n = o') : BytesAt d (aN o) xs ∧ BytesAt d (aN o') rest := by
  subst he
  exact segN h hn

theorem splitA {d : DataMem} {o o' : ℕ} {xs ys : List UInt8} (h : BytesAt d (aN o) (xs ++ ys))
    (he : o + xs.length = o') : BytesAt d (aN o) xs ∧ BytesAt d (aN o') ys := by
  obtain ⟨h1, h2⟩ := X86.Pilot.EndGate.BytesAt.split h
  rw [aN_add he] at h2
  exact ⟨h1, h2⟩

theorem blockA {d : DataMem} {o L o' : ℕ} {f : ℕ → List UInt8} (hf : ∀ u, (f u).length ≤ L) {N u : ℕ}
    (h : BytesAt d (aN o) (blocks N L f)) (hu : u < N) (he : o + u * L = o') : BytesAt d (aN o') (f u) := by
  subst he
  exact blocks_atN hf h hu

theorem mapped_le {d : DataMem} {a : BitVec 64} {n n' : ℕ} (h : Mapped d a n) (hn : n' ≤ n) : Mapped d a n' :=
  fun i hi => h i (by omega)

theorem toNat_ofNat_lt {n : ℕ} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end X86Bridge.Pin

end
