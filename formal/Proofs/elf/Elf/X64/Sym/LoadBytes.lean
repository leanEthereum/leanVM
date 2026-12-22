module

public import Elf.X64.Sym.VecMem

/-!
# The bytes of a load

A load that gives a value reads its bytes: byte `i` of an `n`-byte load of `v` is byte `i` of `v`
(`get?_of_loadInt`), and an eight-byte load of a word `x` reads `x`'s `byteOf`s
(`bytesAt_of_loadInt`).
-/

namespace NativeRustcX64.Sym

public section

/-- **Byte `i` of a load**: byte `i` of the value. -/
theorem get?_of_loadInt {d : DataMem} {a : BitVec 64} {n v : Nat}
    (h : Mem.loadInt d a n = some (v : Int)) {i : Nat} (hi : i < n) :
    d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 2 ^ (8 * i))) := by
  have hs := get?_isSome_of_loadInt (d := d) (A := a) (n := n) (by rw [h]; rfl)
  have hf : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs i hi)
    rw [hb, Option.getD_some]
  have hv := loadInt_of_get? d a n _ hf
  rw [h, Option.some.injEq, ofBytes_natCast, Int.ofNat_inj] at hv
  rw [hf i hi, hv]
  congr 1
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', show (2 : Nat) ^ 8 = 256 from rfl,
    natOfBytes_div _ i (by simpa using hi), List.getElem_map, List.getElem_range]

/-- **The bytes of an eight-byte load** of a word are its `byteOf`s. -/
theorem bytesAt_of_loadInt {d : DataMem} {a x : BitVec 64}
    (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : BytesAt d a ((List.range 8).map (byteOf x)) :=
  fun i hi => by
    rw [List.getElem_map, List.getElem_range]
    exact get?_of_loadInt h (by simpa using hi)

end

end NativeRustcX64.Sym
