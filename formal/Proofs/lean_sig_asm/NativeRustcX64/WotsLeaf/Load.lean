module

public import NativeRustcX64.WotsLeaf.Bytes
public import NativeRustcX64.WotsLeaf.Bswap
public import NativeRustcX64.InlineTh.ByteNF

/-!
# Bytes loaded, truncated and swapped by the executor's values (x86-64)

A loaded word's value is the little-endian number of its bytes (`ofBytes_eq_leNat`); a narrow
register store of a zero-extended load keeps the loaded bytes (`bytes_tz`, `bytesAt_write_tz`); a
swapped load stored is the big-endian bytes of the loaded number (`bytes_bswap_load64`,
`bytes_bswap_load32`).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

theorem leNat_eq_ofBytes (bs : List UInt8) : NativeRustc.leNat bs = Nat.ofBytes bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    show b.toNat + 256 * NativeRustc.leNat bs = Nat.ofBytes bs * 256 + b.toNat
    rw [ih]
    omega

theorem ofBytes_eq_leNat (bs : List UInt8) :
    BitVec.ofInt 64 (Int.ofBytes bs) = BitVec.ofNat 64 (NativeRustc.leNat bs) := by
  rw [Sym.ofBytes_natCast, BitVec.ofInt_natCast, leNat_eq_ofBytes]

/-- A loaded value's number, for at most 8 bytes: the little-endian number. -/
theorem toNat_ofBytes {bs : List UInt8} (h : bs.length ≤ 8) :
    (BitVec.ofInt 64 (Int.ofBytes bs)).toNat = NativeRustc.leNat bs := by
  rw [ofBytes_eq_leNat, BitVec.toNat_ofNat, leNat_eq_ofBytes]
  have := Sym.natOfBytes_lt bs
  have h2 : 2 ^ (8 * bs.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

theorem trunc_zext (w : Width) (hw : w.bits ≤ 32) (x : BitVec 64) :
    UnOp.apply .trunc w (UnOp.apply (.zext w) .W32 x) = ext w (low w x) := by
  simp only [UnOp.apply]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have e : Width.W32.bits = 32 := rfl
  have h1 : x.toNat % 2 ^ w.bits < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hw)
  rw [toNat_low, toNat_ext, BitVec.toNat_setWidth, toNat_low, e,
    Nat.mod_eq_of_lt h1, Nat.mod_mod]

/-- **A narrow store of a zero-extended value** keeps the value's low bytes. -/
theorem bytes_tz (w : Width) (hw : w.bits ≤ 32) (x : BitVec 64) {t : Nat} (ht : t < w.bytes) :
    byteOf (UnOp.apply .trunc w (UnOp.apply (.zext w) .W32 x)) t = byteOf x t := by
  rw [trunc_zext w hw]
  exact InlineTh.byteOf_ext_low w x ht

section
variable [Kraken.Labels]

/-- **A narrow store of a zero-extended load** writes the loaded bytes. -/
theorem bytesAt_write_tz {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hle : o + n ≤ sz) {w : Width} (hwn : w.bytes = n) (hw32 : w.bits ≤ 32) {r' o' : Nat}
    (hw : covers S.mem r o n (.un .trunc w (.un (.zext w) .W32 (.load r' o' n))) = true)
    {bs : List UInt8} (hlen : bs.length = n) (hn : n ≤ 8)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (b + BitVec.ofNat 64 o) bs := by
  have := hm.bytesAt_write hb hle (findWrite_of_covers hw)
  intro i hi
  have h1 := this i (by simp; omega)
  simp only [List.getElem_map, List.getElem_range] at h1
  rw [h1]
  show some (byteOf (UnOp.apply .trunc w (UnOp.apply (.zext w) .W32 (env.load r' o' n))) i) = _
  rw [bytes_tz w hw32 _ (by omega), byteOf_load (by omega) hn, ← addr_add_add, h i hi]
  rfl

omit [Kraken.Labels] in
/-- A swapped 64-bit load stored: the big-endian bytes of the loaded number. -/
theorem bytes_bswap_load64 {env : Env} {r' o' : Nat} {bs : List UInt8} (hlen : bs.length = 8)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    (List.range 8).map (byteOf (UnOp.apply .bswap .W64 (env.load r' o' 8))) =
      be64 (UInt64.ofNat (NativeRustc.leNat bs)) := by
  rw [bytes_bswap64, Env.load_of_bytesAt hlen h, ofBytes_eq_leNat]
  rfl

omit [Kraken.Labels] in
/-- A swapped 32-bit value stored: the big-endian bytes of its low word. -/
theorem bytes_trunc_bswap32 (x : BitVec 64) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 x))) =
      be32 (UInt32.ofNat x.toNat) := by
  rw [← bytes_bswap32]
  apply List.map_congr_left
  intro t ht
  have ht' : t < 4 := List.mem_range.mp ht
  simp only [UnOp.apply]
  exact InlineTh.byteOf_ext_low .W32 _ (by simpa using ht')

omit [Kraken.Labels] in
/-- A swapped 32-bit load stored: the big-endian bytes of the loaded number. -/
theorem bytes_bswap_load32 {env : Env} {r' o' : Nat} {bs : List UInt8} (hlen : bs.length = 4)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    (List.range 4).map (byteOf (UnOp.apply .trunc .W32 (UnOp.apply .bswap .W32 (env.load r' o' 4)))) =
      be32 (UInt32.ofNat (NativeRustc.leNat bs)) := by
  have hx : (env.load r' o' 4).toNat = NativeRustc.leNat bs := by
    rw [Env.load_of_bytesAt hlen h, toNat_ofBytes (by omega)]
  rw [show be32 (UInt32.ofNat (NativeRustc.leNat bs)) = be32 (UInt32.ofNat (env.load r' o' 4).toNat)
    by rw [hx], ← bytes_bswap32]
  apply List.map_congr_left
  intro t ht
  have ht' : t < 4 := List.mem_range.mp ht
  simp only [UnOp.apply]
  exact InlineTh.byteOf_ext_low .W32 _ (by simpa using ht')

end

end

end NativeRustcX64.WotsLeafProof
