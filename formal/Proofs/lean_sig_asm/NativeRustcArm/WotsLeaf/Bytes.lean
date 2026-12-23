module

public import Elf.Arm.Sym
public import NativeRustc.Sphincs.Model
public import NativeRustcArm.Hasher.Bytes

/-!
# Bytes of stored values and of a block's writes

`BytesAt` of concatenations and slices; the bytes a block's write leaves (`bytesAt_write_load`,
`bytesAt_write_lit`, `bytesAt_write_val`); the bytes of an 8-byte store and of `REV`
(`bytes_word`, `bytes_rev32`, `bytes_rev64`).
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym LeanVM.Protocol.KeccakHash

public section


/-- Two bytes of values are equal when their bits are. -/
theorem byteOf_eq_of_getLsbD {x y : BitVec 64} {t u : Nat}
    (h : ∀ j < 8, x.getLsbD (8 * t + j) = y.getLsbD (8 * u + j)) : byteOf x t = byteOf y u := by
  rw [byteOf_mod, byteOf_mod]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < 8
  · simp only [hj, decide_true, Bool.true_and]
    have := h j hj
    rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat] at this
    rwa [Nat.add_comm j, Nat.add_comm j]
  · simp [hj]

theorem revW64_getLsbD (x : BitVec 64) (i : Nat) (hi : i < 64) :
    (revW .W64 x).getLsbD i = x.getLsbD (8 * (7 - i / 8) + i % 8) := by
  simp only [revW]
  interval_cases i <;> simp

theorem revW32_getLsbD (x : BitVec 32) (i : Nat) (hi : i < 32) :
    (revW .W32 x).getLsbD i = x.getLsbD (8 * (3 - i / 8) + i % 8) := by
  simp only [revW]
  interval_cases i <;> simp

/-- **`REV` (64-bit)** reverses the bytes. -/
theorem byteOf_rev64 (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf (UnOp.apply .rev .W64 x) t = byteOf x (7 - t) := by
  apply byteOf_eq_of_getLsbD
  intro j hj
  simp only [UnOp.apply, low_W64, ext_W64]
  rw [revW64_getLsbD _ _ (by omega)]
  congr 1
  omega

/-- **`REV` (32-bit)** reverses the low four bytes. -/
theorem byteOf_rev32 (x : BitVec 64) {t : Nat} (ht : t < 4) :
    byteOf (UnOp.apply .rev .W32 x) t = byteOf x (3 - t) := by
  apply byteOf_eq_of_getLsbD
  intro j hj
  simp only [UnOp.apply, ext_W32, low_W32]
  rw [BitVec.getLsbD_setWidth, revW32_getLsbD _ _ (by omega), BitVec.getLsbD_setWidth,
    show 8 * (3 - (8 * t + j) / 8) + (8 * t + j) % 8 = 8 * (3 - t) + j by omega]
  simp [show 8 * (3 - t) + j < 32 by omega, show 8 * t + j < 64 by omega]

theorem div_mod_256_of_mod {a k N : Nat} (h : 8 * k + 8 ≤ N) :
    a % 2 ^ N / 2 ^ (8 * k) % 256 = a / 2 ^ (8 * k) % 256 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < 8
  · simp [hj, show j + 8 * k < N by omega]
  · simp [hj]

/-- A value's byte `t < 8` is its `u64`'s. -/
theorem byteOf_eq_toUInt64 (x : BitVec 64) {t : Nat} (ht : t < 8) :
    byteOf x t = (UInt64.ofBitVec x >>> (8 * t).toUInt64).toUInt8 := by
  rw [byteOf_mod]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt64.toNat_ofBitVec, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 256),
    show (8 * t).toUInt64.toNat % 64 = 8 * t by simp; omega]

/-- A value's byte `t < 4` is its `u32`'s. -/
theorem byteOf_eq_toUInt32 (x : BitVec 64) {t : Nat} (ht : t < 4) :
    byteOf x t = ((UInt32.ofNat x.toNat) >>> (8 * t).toUInt32).toUInt8 := by
  rw [byteOf_mod]
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat', UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
    UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 256),
    Nat.mod_eq_of_lt (show 8 * t < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show 8 * t < 32 by omega), show (2 : Nat) ^ 8 = 256 from rfl]
  exact (div_mod_256_of_mod (N := 32) (by omega)).symm

/-- **An 8-byte store** writes the value's `wordBytes`. -/
theorem bytes_word (x : BitVec 64) :
    (List.range 8).map (byteOf x) = wordBytes (UInt64.ofBitVec x) := by
  unfold wordBytes
  apply List.map_congr_left
  intro t ht
  exact byteOf_eq_toUInt64 x (List.mem_range.mp ht)

/-- **A stored `REV` (32-bit)** is the big-endian bytes of the low word. -/
theorem bytes_rev32 (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .rev .W32 x)) = be32 (UInt32.ofNat x.toNat) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, byteOf_rev32 x (show 0 < 4 by native_decide), byteOf_rev32 x (show 1 < 4 by native_decide),
    byteOf_rev32 x (show 2 < 4 by native_decide), byteOf_rev32 x (show 3 < 4 by native_decide),
    byteOf_eq_toUInt32 x (show 3 < 4 by native_decide), byteOf_eq_toUInt32 x (show 2 < 4 by native_decide),
    byteOf_eq_toUInt32 x (show 1 < 4 by native_decide), byteOf_eq_toUInt32 x (show 0 < 4 by native_decide), be32]
  rfl

/-- **A stored `REV` (64-bit)** is the big-endian bytes of the value. -/
theorem bytes_rev64 (x : BitVec 64) :
    (List.range 8).map (byteOf (UnOp.apply .rev .W64 x)) = be64 (UInt64.ofBitVec x) := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, byteOf_rev64 x (show 0 < 8 by native_decide), byteOf_rev64 x (show 1 < 8 by native_decide),
    byteOf_rev64 x (show 2 < 8 by native_decide), byteOf_rev64 x (show 3 < 8 by native_decide),
    byteOf_rev64 x (show 4 < 8 by native_decide), byteOf_rev64 x (show 5 < 8 by native_decide),
    byteOf_rev64 x (show 6 < 8 by native_decide), byteOf_rev64 x (show 7 < 8 by native_decide),
    byteOf_eq_toUInt64 x (show 0 < 8 by native_decide), byteOf_eq_toUInt64 x (show 1 < 8 by native_decide),
    byteOf_eq_toUInt64 x (show 2 < 8 by native_decide), byteOf_eq_toUInt64 x (show 3 < 8 by native_decide),
    byteOf_eq_toUInt64 x (show 4 < 8 by native_decide), byteOf_eq_toUInt64 x (show 5 < 8 by native_decide),
    byteOf_eq_toUInt64 x (show 6 < 8 by native_decide), byteOf_eq_toUInt64 x (show 7 < 8 by native_decide), be64]
  rfl


section


/-! ## `BytesAt` -/

theorem addr_add_add (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem BytesAt.append {d : DataMem} {a : BitVec 64} {bs cs : List UInt8} (h₁ : BytesAt d a bs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 bs.length) cs) : BytesAt d a (bs ++ cs) := by
  intro i hi
  by_cases h : i < bs.length
  · rw [List.getElem_append_left h]
    exact h₁ i h
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - bs.length) (by simp at hi; omega)
    rwa [addr_add_add, show bs.length + (i - bs.length) = i by omega] at this

theorem BytesAt.slice {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (o n : Nat) : BytesAt d (a + BitVec.ofNat 64 o) ((bs.drop o).take n) := by
  intro i hi
  simp only [List.length_take, List.length_drop] at hi
  rw [addr_add_add, h (o + i) (by omega)]
  simp

theorem BytesAt.left {d : DataMem} {a : BitVec 64} {bs cs : List UInt8}
    (h : BytesAt d a (bs ++ cs)) : BytesAt d a bs := fun i hi ↦ by
  rw [h i (by simp; omega), List.getElem_append_left hi]

/-! ## A literal write the memory has -/

variable [Labels]

/-- **A state with a write the memory already holds**: where `S` has no write, the state with
`v`'s low `n` bytes at `o` in region `r` describes `m` too, when `m` has those bytes there. -/
theorem Match.withWrite {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (hS : S.mem = []) {r o n : Nat} {v : Sym} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz))
    (hv : ∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf (v.eval env) i)) :
    Match env { S with mem := [⟨r, o, n, v⟩] } m where
  regs := hm.regs
  sp := hm.sp
  flags := hm.flags
  regions := hm.regions
  labels := hm.labels
  bounds := hm.bounds
  aliases := hm.aliases
  outside := hm.outside
  mem r' b' n' hb' i hi := by
    have h0 := hm.mem r' b' n' hb' i hi
    rw [hS] at h0
    show _ = memByte env [⟨r, o, n, v⟩] r' b' i
    by_cases hc : r = r' ∧ o ≤ i ∧ i < o + n
    · obtain ⟨rfl, h1, h2⟩ := hc
      rw [hb] at hb'
      cases hb'
      have := hv (i - o) (by omega)
      rw [show o + (i - o) = i by omega] at this
      rw [this]
      simp [memByte, findWrite, h1, h2]
    · rw [h0]
      simp only [memByte, findWrite, hc, ↓reduceIte]

/-! ## The bytes a block writes -/

/-- The newest write covering each of the `n` bytes at `o` in region `r` is `v`'s, from its byte
0 (decided on a literal state). -/
@[expose] def covers (ws : List Write) (r o n : Nat) (v : Sym) : Bool :=
  (List.range n).all fun i ↦ findWrite r (o + i) ws == some (v, i)

omit [Labels] in
theorem findWrite_of_covers {ws : List Write} {r o n : Nat} {v : Sym}
    (h : covers ws r o n v = true) : ∀ i < n, findWrite r (o + i) ws = some (v, i) := by
  intro i hi
  simp only [covers, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h i hi

/-- **A load written back**: where a block's newest write of the `n ≤ 8` bytes at `o` in region
`r` is the load of the `n` bytes at `o'` of region `r'`, and those were `bs`, they are `bs`. -/
theorem bytesAt_write_load {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {r' o' : Nat} (hw : covers S.mem r o n (.load r' o' n) = true)
    {bs : List UInt8} (hlen : bs.length = n) (hn : n ≤ 8)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers hw)
  intro i hi
  have h1 := this i (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (env.load r' o' n) i) = _
  rw [byteOf_load (by omega) hn, ← addr_add_add, h i hi]
  rfl

/-- **A literal written**: the bytes of the literal `c`. -/
theorem bytesAt_write_lit {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {c : Nat} (hw : covers S.mem r o n (.lit c) = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (BitVec.ofNat 64 c))) :=
  hm.bytesAt_write hb hle (findWrite_of_covers hw)

/-- **A value written**: the bytes of the value. -/
theorem bytesAt_write_val {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {v : Sym} (hw : covers S.mem r o n v = true) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) ((List.range n).map (byteOf (v.eval env))) :=
  hm.bytesAt_write hb hle (findWrite_of_covers hw)



omit [Labels] in
/-- Bytes side by side at offsets from one base. -/
theorem BytesAt.cat' {d : DataMem} {a : BitVec 64} {o o' : Nat} {A B : List UInt8}
    (h1 : BytesAt d (a + BitVec.ofNat 64 o) A) (h2 : BytesAt d (a + BitVec.ofNat 64 o') B)
    (ho : o' = o + A.length) : BytesAt d (a + BitVec.ofNat 64 o) (A ++ B) :=
  BytesAt.append h1 (by rw [addr_add_add, ← ho]; exact h2)

omit [Labels] in
/-- A list in three slices. -/
theorem split3 (L : List UInt8) {a b c : Nat} (h : L.length = a + b + c) :
    (L.drop 0).take a ++ ((L.drop a).take b ++ (L.drop (a + b)).take c) = L := by
  apply List.ext_getElem (by simp [h]; omega)
  intro i h1 h2
  simp only [List.getElem_append, List.length_take, List.length_drop, List.getElem_take,
    List.getElem_drop, h]
  split
  · congr 1; omega
  · split
    · congr 1; omega
    · congr 1; omega

omit [Labels] in
/-- The bytes of a load. -/
theorem bytes_load {env : Env} {r off n : Nat} (hn : n ≤ 8) :
    (List.range n).map (byteOf (env.load r off n)) =
      NativeRustcArm.bytesOf env.mem0 (env.base r + BitVec.ofNat 64 off) n := by
  apply List.ext_getElem (by simp [Hasher.length_bytesOf])
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, byteOf_load h1 hn]
  simp only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range]
  rw [addr_add_add]

omit [Labels] in
theorem sum_le_of_forall (l : List Nat) (c : Nat) (h : ∀ x ∈ l, x ≤ c) : l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    have := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have := h a List.mem_cons_self
    rw [Nat.succ_mul]
    omega

end

end

end NativeRustcArm.WotsLeaf
