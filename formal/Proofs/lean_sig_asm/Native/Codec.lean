module

public import Native.Keccak.LittleEndian

/-!
# Byte-slice codec primitives

Little-endian integer decoding (`leNatBytes`) and fixed-offset byte slicing (`sliceBytes`), which
the `Native.Sphincs` wire decoders use (`Native/Sphincs/Layout.lean`), with lemmas on their bounds,
lengths and injectivity.
-/

@[expose] public section

namespace Native.Codec

/-- Little-endian natural number of a byte list. -/
def leNatBytes (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Slice `bytes[off..off + len]`. -/
def sliceBytes (bytes : List UInt8) (off len : Nat) : List UInt8 := (bytes.drop off).take len

theorem leNatBytes_cons (b : UInt8) (bs : List UInt8) :
    leNatBytes (b :: bs) = b.toNat + 256 * leNatBytes bs := rfl

theorem leNatBytes_lt : ∀ bs : List UInt8, leNatBytes bs < 256 ^ bs.length
  | [] => by simp [leNatBytes]
  | b :: bs => by
    have ih := leNatBytes_lt bs
    have hb : b.toNat < 256 := b.toBitVec.isLt
    rw [leNatBytes_cons, List.length_cons, Nat.pow_succ]
    omega

theorem leNatBytes_inj : ∀ {a b : List UInt8},
    a.length = b.length → leNatBytes a = leNatBytes b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hval => by
    rw [leNatBytes_cons, leNatBytes_cons] at hval
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have hxy : x.toNat = y.toNat := by omega
    have hrest : leNatBytes xs = leNatBytes ys := by omega
    have hxeqy : x = y := by
      cases x
      cases y
      congr
      exact BitVec.eq_of_toNat_eq (by simpa using hxy)
    rw [hxeqy, leNatBytes_inj (by simpa using hlen) hrest]

theorem bitVec_ofNat_leNatBytes_inj {n : Nat} {a b : List UInt8}
    (ha : a.length = n) (hb : b.length = n)
    (h : BitVec.ofNat (8 * n) (leNatBytes a) = BitVec.ofNat (8 * n) (leNatBytes b)) : a = b := by
  have hltA : leNatBytes a < 2 ^ (8 * n) := by
    have h1 := leNatBytes_lt a
    rw [ha, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at h1
    exact h1
  have hltB : leNatBytes b < 2 ^ (8 * n) := by
    have h1 := leNatBytes_lt b
    rw [hb, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at h1
    exact h1
  have hnat := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hnat
  exact leNatBytes_inj (ha.trans hb.symm) hnat

theorem sliceBytes_length {bs : List UInt8} {off len : Nat} (h : off + len ≤ bs.length) :
    (sliceBytes bs off len).length = len := by
  simp only [sliceBytes, List.length_take, List.length_drop]
  omega

theorem sliceBytes_eq_of_bitVec {a b : List UInt8} {off len : Nat}
    (ha : off + len ≤ a.length) (hb : off + len ≤ b.length)
    (h : BitVec.ofNat (8 * len) (leNatBytes (sliceBytes a off len)) =
         BitVec.ofNat (8 * len) (leNatBytes (sliceBytes b off len))) :
    sliceBytes a off len = sliceBytes b off len :=
  bitVec_ofNat_leNatBytes_inj (sliceBytes_length ha) (sliceBytes_length hb) h

theorem sliceBytes_eq_of_bitVec_rev {a b : List UInt8} {off len : Nat}
    (ha : off + len ≤ a.length) (hb : off + len ≤ b.length)
    (h : BitVec.ofNat (8 * len) (leNatBytes (sliceBytes a off len).reverse) =
         BitVec.ofNat (8 * len) (leNatBytes (sliceBytes b off len).reverse)) :
    sliceBytes a off len = sliceBytes b off len := by
  have hrev := bitVec_ofNat_leNatBytes_inj
    (by rw [List.length_reverse]; exact sliceBytes_length ha)
    (by rw [List.length_reverse]; exact sliceBytes_length hb) h
  exact List.reverse_inj.mp hrev

theorem getElem_eq_of_sliceBytes {a b : List UInt8} {off len i : Nat}
    (hslice : sliceBytes a off len = sliceBytes b off len)
    (hlo : off ≤ i) (hhi : i < off + len) (ha : i < a.length) (hb : i < b.length) :
    a[i] = b[i] := by
  have h1 : (sliceBytes a off len)[i - off]? = (sliceBytes b off len)[i - off]? :=
    congrArg (·[i - off]?) hslice
  simp only [sliceBytes, List.getElem?_take, List.getElem?_drop,
    show i - off < len by omega, ↓reduceIte,
    show off + (i - off) = i by omega,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.some.injEq] at h1
  exact h1

end Native.Codec
