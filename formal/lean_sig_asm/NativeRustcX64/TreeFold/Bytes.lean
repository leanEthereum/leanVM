module

public import NativeRustcX64.TreeFold.Bswap
public import NativeRustcX64.Hasher.Bytes
public import Elf.X64.Sym
public import NativeRustc.Digest
public import NativeRustcX64.Hasher.FinalizeInv

/-!
# Bytes of loads, stores and shifts for `tree_fold`

The bytes of an environment load are a slice of the region's bytes (`map_byteOf_load`); the byte of a
truncated or zero-extended value (`byteOf_ext_low`, `byteOf_zext`); bytes in memory append
(`bytesAt_append`, `bytesOf_append`).
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher

@[expose] public section

theorem byteOf_ofNat_eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  exact h

theorem bits_le (w : Width) : w.bits ≤ 64 := by cases w <;> decide

theorem mod_mod_pow (x a b : Nat) (h : a ≤ b) : x % 2 ^ a % 2 ^ b = x % 2 ^ a :=
  Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) h))

/-- A truncation keeps the bytes below its width. -/
theorem byteOf_ext_low (w : Width) (x : BitVec 64) (t : Nat) (ht : 8 * t + 8 ≤ w.bits) :
    byteOf (ext w (low w x)) t = byteOf x t := by
  unfold byteOf
  apply byteOf_ofNat_eq
  simp only [ext, low, BitVec.toNat_setWidth]
  rw [mod_mod_pow _ _ _ (bits_le w)]
  exact div_mod_256_of_mod ht

/-- A zero extension keeps the bytes of the narrower width. -/
theorem byteOf_zext (w' w : Width) (x : BitVec 64) (t : Nat) (ht : 8 * t + 8 ≤ w'.bits)
    (hw : w'.bits ≤ w.bits) :
    byteOf (UnOp.apply (.zext w') w x) t = byteOf x t := by
  unfold byteOf
  apply byteOf_ofNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth]
  rw [mod_mod_pow _ _ _ (bits_le w), mod_mod_pow _ _ _ hw]
  exact div_mod_256_of_mod ht

theorem getElem_getD (l : List UInt8) {p : Nat} (h : p < l.length) : l[p] = l.getD p 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The `n` bytes of a load are a slice of the region's bytes. -/
theorem map_byteOf_load [Labels] (env : Env) {r off n N : Nat} (hN : off + n ≤ N) (hn : n ≤ 8) :
    (List.range n).map (byteOf (env.load r off n)) =
      ((bytesOf env.mem0 (env.base r) N).drop off).take n := by
  apply List.ext_getElem (by simp [length_bytesOf]; omega)
  intro i h1 h2
  have hi : i < n := by simpa using h1
  have hl : off + i < (bytesOf env.mem0 (env.base r) N).length := by rw [length_bytesOf]; omega
  rw [List.getElem_map, List.getElem_range, byteOf_load hi hn, List.getElem_take, List.getElem_drop,
    getElem_getD _ hl, getD_bytesOf _ _ (by omega)]

/-- The `n` bytes of a load, as `bytesOf` reads them. -/
theorem map_byteOf_load' [Labels] (env : Env) {r off n : Nat} (hn : n ≤ 8) :
    (List.range n).map (byteOf (env.load r off n)) =
      bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) n := by
  apply List.ext_getElem (by simp [length_bytesOf])
  intro i h1 h2
  have hi : i < n := by simpa using h1
  rw [List.getElem_map, List.getElem_range, byteOf_load hi hn,
    getElem_getD _ (by rw [length_bytesOf]; exact hi), getD_bytesOf _ _ hi, add_ofNat_add]

/-- The bytes of a two-byte `bytes` extraction. -/
theorem byteOf_bytes02 (w : Width) (x : BitVec 64) {t : Nat} (ht : t < 2) :
    byteOf (UnOp.apply (.bytes 0 2) w x) t = byteOf x t := by
  unfold byteOf
  apply byteOf_ofNat_eq
  simp only [UnOp.apply, NativeRustcX64.Sym.bytesOf, BitVec.toNat_ofNat]
  have h64 : x.toNat / 2 ^ (8 * 0) % 2 ^ (8 * 2) % 2 ^ 64 = x.toNat % 2 ^ 16 := by
    rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, show 8 * 2 = 16 from rfl]
    exact mod_mod_pow _ 16 64 (by decide)
  rw [h64]
  exact div_mod_256_of_mod (N := 16) (by omega)

/-- A slice of bytes read from memory. -/
theorem slice_eq {d : DataMem} {a a' : BitVec 64} {A : List UInt8} {n c t : Nat}
    (hA : bytesOf d a n = A) (h : a + BitVec.ofNat 64 c = a') (hct : c + t ≤ n) :
    bytesOf d a' t = (A.drop c).take t := by
  rw [← h, bytesOf_add d a hct, hA]

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {l₁ l₂ : List UInt8} (h₁ : BytesAt d a l₁)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 l₁.length) l₂) : BytesAt d a (l₁ ++ l₂) := by
  intro i hi
  by_cases h : i < l₁.length
  · rw [List.getElem_append_left h]
    exact h₁ i h
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - l₁.length) (by simp at hi; omega)
    rw [add_ofNat_add, show l₁.length + (i - l₁.length) = i by omega] at this
    exact this

theorem bytesOf_append (d : DataMem) (a : BitVec 64) (n k : Nat) :
    bytesOf d a (n + k) = bytesOf d a n ++ bytesOf d (a + BitVec.ofNat 64 n) k := by
  apply ext_getD (by simp [length_bytesOf])
  intro i hi
  rw [length_bytesOf] at hi
  rw [getD_bytesOf _ _ hi]
  by_cases h : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_bytesOf]; exact h),
      ← List.getD_eq_getElem?_getD, getD_bytesOf _ _ h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_bytesOf]; omega),
      ← List.getD_eq_getElem?_getD, length_bytesOf, getD_bytesOf _ _ (by omega), add_ofNat_add,
      show n + (i - n) = i by omega]

theorem natOfBytes_eq_leNat (l : List UInt8) : Nat.ofBytes l = leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show Nat.ofBytes l * 256 + b.toNat = b.toNat + 256 * leNat l
    rw [ih]
    omega

/-- A load is the number of the region's little-endian bytes. -/
theorem load_eq_leNat [Labels] (env : Env) (r off n : Nat) :
    env.load r off n =
      BitVec.ofNat 64 (leNat (bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) n)) := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, natOfBytes_eq_leNat]
  have h : (List.range n).map (fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0) =
      bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) n := by
    unfold bytesOf
    apply List.map_congr_left
    intro i _
    rw [add_ofNat_add]
  rw [h]

theorem byteOf_trunc (w : Width) (x : BitVec 64) (t : Nat) (ht : 8 * t + 8 ≤ w.bits) :
    byteOf (UnOp.apply .trunc w x) t = byteOf x t := byteOf_ext_low w x t ht

/-- A two-byte value truncated and extended. -/
theorem byteOf_tz16 (x : BitVec 64) {t : Nat} (ht : t < 2) :
    byteOf (UnOp.apply .trunc .W16 (UnOp.apply (.zext .W16) .W32 x)) t = byteOf x t :=
  (byteOf_ext_low .W16 _ t (by simp only [Width.bits]; omega)).trans
    (byteOf_zext .W16 .W32 x t (by simp only [Width.bits]; omega) (by decide))

/-- The three pieces of an 18-byte digest. -/
theorem take_drop3 {L : List UInt8} (h : L.length = 18) :
    (L.drop 0).take 8 ++ (L.drop 8).take 8 ++ (L.drop 16).take 2 = L := by
  have e1 : L.take 16 = L.take 8 ++ (L.drop 8).take 8 := by
    rw [show 16 = 8 + 8 from rfl, List.take_add]
  have e2 : L.take 18 = L.take 16 ++ (L.drop 16).take 2 := by
    rw [show 18 = 16 + 2 from rfl, List.take_add]
  rw [List.drop_zero, ← e1, ← e2]
  exact List.take_of_length_le (by omega)

/-- An 18-byte value from three pieces. -/
theorem bytesAt_three {d : DataMem} {a a₂ a₃ : BitVec 64} {L : List UInt8} (hL : L.length = 18)
    (h₁ : BytesAt d a ((L.drop 0).take 8)) (h₂ : BytesAt d a₂ ((L.drop 8).take 8))
    (e₂ : a + BitVec.ofNat 64 8 = a₂) (h₃ : BytesAt d a₃ ((L.drop 16).take 2))
    (e₃ : a + BitVec.ofNat 64 16 = a₃) : BytesAt d a L := by
  have l1 : ((L.drop 0).take 8).length = 8 := by simp [hL]
  have l2 : ((L.drop 8).take 8).length = 8 := by simp [hL]
  rw [← take_drop3 hL]
  refine bytesAt_append (bytesAt_append h₁ ?_) ?_
  · rw [l1, e₂]; exact h₂
  · rw [List.length_append, l1, l2, show 8 + 8 = 16 from rfl, e₃]; exact h₃

/-- The byte of a one-byte number. -/
theorem byteOf_leNat_one {l : List UInt8} (h : l.length = 1) :
    byteOf (BitVec.ofNat 64 (leNat l)) 0 = (leNat l).toUInt8 := by
  match l, h with
  | [x], _ =>
    have hx : leNat [x] = x.toNat := by simp [leNat]
    rw [hx, Hasher.Finalize.byteOf_ofNat_lt _ x.toNat_lt]

theorem addr_eq {a : BitVec 64} {c d e : Nat} (h : c + d = e) :
    a + BitVec.ofNat 64 c + BitVec.ofNat 64 d = a + BitVec.ofNat 64 e := by
  rw [add_ofNat_add, h]

end

end NativeRustcX64.TreeFold
