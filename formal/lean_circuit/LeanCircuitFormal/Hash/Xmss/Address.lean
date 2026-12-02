module

public import LeanCircuitFormal.Hash.Lanes
public import Statement.LeanXmss
public import LeanCircuit.Circuits.Xmss

/-!
# leanXMSS addresses in lanes

A leanXMSS address `lo || hi || (tag + 32 step) || 0^64` is the bytes of two lanes, the first
`lo + 2^32 hi + 2^56 (tag + 32 step)` (`addressBytes_tweakFields`), which is how the generator's
`address` builds it (`xor_address_toNat`).
-/

@[expose] public section

namespace LeanCircuitFormal.Hash

open LeanCircuit.Circuits.Xmss (address)

theorem nat_or_eq_add {a b i : Nat} (hb : b < 2 ^ i) (ha : a % 2 ^ i = 0) : a ||| b = a + b := by
  have h := Nat.two_pow_add_eq_or_of_lt hb (a / 2 ^ i)
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)] at h
  exact h.symm

theorem nat_or_eq_add' {a b i : Nat} (hb : b < 2 ^ i) (ha : a % 2 ^ i = 0) : b ||| a = b + a := by
  rw [Nat.or_comm, Nat.add_comm, nat_or_eq_add hb ha]

theorem nat_xor_eq_add {a b i : Nat} (hb : b < 2 ^ i) (ha : a % 2 ^ i = 0) : b ^^^ a = b + a := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero ha
  rw [Nat.add_comm]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add q hb, Nat.testBit_two_pow_mul]
  by_cases hj : j < i
  · simp [hj, Nat.not_le_of_lt hj]
  · have hij : i ≤ j := by omega
    have hb' : b.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hij))
    simp [hj, hij, hb']

/-- **An address's bytes**: two lanes, the first holding `lo`, `hi` and `tag + 32 step`. -/
theorem addressBytes_eq {f : LeanXmss.TweakFields} {w : UInt64}
    (hw : w.toNat = f.lo.toNat + 2 ^ 32 * f.hi.toNat + 2 ^ 56 * (f.step ++ f.tag).toNat) :
    LeanXmss.addressBytes f = wordsBytes [w, 0] := by
  have hlo := f.lo.isLt
  have hhi := f.hi.isLt
  have hst := (f.step ++ f.tag).isLt
  have h8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hz : HashSig.littleEndianBytes 8 0 = LeanVM.Protocol.KeccakHash.wordBytes 0 := by decide
  simp only [LeanXmss.addressBytes, hz, wordsBytes, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_cancel_right_eq]
  simp only [HashSig.littleEndianBytes, LeanVM.Protocol.KeccakHash.wordBytes, h8, List.map_cons,
    List.map_nil, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
    List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
  · apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      Fin.val_zero, Fin.val_succ, Nat.zero_add,
      Nat.reduceMul, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod, Nat.div_one, Nat.zero_mod] at *
    omega

/-- The bytes of `tweakFields` with fields in range. -/
theorem addressBytes_tweakFields {tag step hi lo : Nat} {w : UInt64} (ht : tag < 32) (hs : step < 8)
    (hh : hi < 2 ^ 24) (hl : lo < 2 ^ 32)
    (hw : w.toNat = lo + 2 ^ 32 * hi + 2 ^ 56 * (tag + 32 * step)) :
    LeanXmss.addressBytes (LeanXmss.tweakFields tag step hi lo) = wordsBytes [w, 0] := by
  apply addressBytes_eq
  simp only [LeanXmss.tweakFields, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht,
    nat_or_eq_add (i := 5) ht (by omega), hw]
  omega

/-- The generator's address lane, its low 32 bits `x`. -/
theorem xor_address_toNat {t s hi x : UInt64} (ht : t.toNat < 32) (hs : s.toNat < 8)
    (hh : hi.toNat < 2 ^ 24) (hx : x.toNat < 2 ^ 32) :
    (x ^^^ address t s hi 0).toNat = x.toNat + 2 ^ 32 * hi.toNat + 2 ^ 56 * (t.toNat + 32 * s.toNat) := by
  simp only [address, UInt64.toNat_xor, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_zero,
    Nat.zero_or, Nat.shiftLeft_eq]
  have h5 : (5 : UInt64).toNat % 64 = 5 := rfl
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  have h56 : (56 : UInt64).toNat % 64 = 56 := rfl
  rw [h5, h32, h56, Nat.mod_eq_of_lt (a := s.toNat * 2 ^ 5) (by omega),
    nat_or_eq_add' (i := 5) ht (by omega), Nat.mod_eq_of_lt (a := hi.toNat * 2 ^ 32) (by omega),
    Nat.mod_eq_of_lt (a := (t.toNat + s.toNat * 2 ^ 5) * 2 ^ 56) (by omega),
    nat_or_eq_add' (i := 56) (by omega) (by omega), nat_xor_eq_add (i := 32) hx (by omega)]
  omega

theorem toNat_toUInt64_of_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

/-- An address lane of a hash type `t` at step `0`. -/
theorem addressBytes_lane {tag hi lo : Nat} {t H x : UInt64} (ht : t.toNat = tag) (htag : tag < 32)
    (hH : H.toNat = hi) (hhi : hi < 2 ^ 24) (hx : x.toNat = lo) (hlo : lo < 2 ^ 32) :
    LeanXmss.addressBytes (LeanXmss.tweakFields tag 0 hi lo) = wordsBytes [x ^^^ address t 0 H 0, 0] :=
  addressBytes_tweakFields htag (by omega) hhi hlo (by
    rw [xor_address_toNat (by omega) (by decide) (by omega) (by omega), ht, hH, hx]
    rfl)

/-- A chain step's address lane: step `s` XORed into bits `61` to `63`. -/
theorem addressBytes_chain_lane {hi lo s : Nat} {H x : UInt64} (hH : H.toNat = hi) (hhi : hi < 2 ^ 24)
    (hx : x.toNat = lo) (hlo : lo < 2 ^ 32) (hs : s < 8) :
    LeanXmss.addressBytes (LeanXmss.tweakFields 1 s hi lo) =
      wordsBytes [(x ^^^ address 1 0 H 0) ^^^ (s.toUInt64 <<< 61), 0] := by
  apply addressBytes_tweakFields (by omega) hs hhi hlo
  have hA := xor_address_toNat (t := 1) (s := 0) (by decide) (by decide) (by omega : H.toNat < 2 ^ 24)
    (by omega : x.toNat < 2 ^ 32)
  have h61 : (61 : UInt64).toNat % 64 = 61 := rfl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h0 : (0 : UInt64).toNat = 0 := rfl
  rw [UInt64.toNat_xor, UInt64.toNat_shiftLeft, h61, toNat_toUInt64_of_lt (by omega),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (a := s * 2 ^ 61) (by omega), hA, h1, h0,
    nat_xor_eq_add (i := 61) (by omega) (by omega)]
  omega

theorem layerHi_toNat (θ : LeanXmss.Layer) :
    (LeanCircuit.Circuits.Xmss.layerHi θ.val).toNat = LeanXmss.layerHi θ 0 := by
  have h2 := θ.isLt
  unfold LeanXmss.layerCount at h2
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h23 : (23 : UInt64).toNat % 64 = 23 := rfl
  simp only [LeanCircuit.Circuits.Xmss.layerHi, LeanCircuit.Circuits.Xmss.TOP, LeanXmss.layerHi,
    UInt64.toNat_mul, UInt64.toNat_shiftLeft, h1, h23, toNat_toUInt64_of_lt (show θ.val < 2 ^ 64 by omega),
    Nat.shiftLeft_eq]
  omega

theorem layerHi_lt (θ : LeanXmss.Layer) {field : Nat} (h : field < 2 ^ 23) :
    LeanXmss.layerHi θ field < 2 ^ 24 := by
  have := θ.isLt
  unfold LeanXmss.layerCount at this
  unfold LeanXmss.layerHi
  omega

theorem addressBytes_message (θ : LeanXmss.Layer) {key : Nat} (hk : key < 2 ^ 32)
    (hkey : key < LeanXmss.lifetime) :
    LeanXmss.addressBytes (LeanXmss.hashDomainFields (.message θ ⟨key, hkey⟩)) =
      wordsBytes [key.toUInt64 ^^^ address 12 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] :=
  addressBytes_lane (tag := 12) rfl (by decide) (layerHi_toNat θ) (layerHi_lt θ (by decide))
    (toNat_toUInt64_of_lt (by omega)) hk

theorem addressBytes_leaf (θ : LeanXmss.Layer) {key : Nat} (hk : key < 2 ^ 32)
    (hkey : key < LeanXmss.lifetime) :
    LeanXmss.addressBytes (LeanXmss.hashDomainFields (.leaf θ ⟨key, hkey⟩)) =
      wordsBytes [key.toUInt64 ^^^ address 2 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] :=
  addressBytes_lane (tag := 2) rfl (by decide) (layerHi_toNat θ) (layerHi_lt θ (by decide))
    (toNat_toUInt64_of_lt (by omega)) hk

theorem addressBytes_chain (θ : LeanXmss.Layer) {key : Nat} (hk : key < 2 ^ 32)
    (hkey : key < LeanXmss.lifetime) (s : HashSig.ChainStep) :
    LeanXmss.addressBytes (LeanXmss.hashDomainFields (.chain θ ⟨key, hkey⟩ s)) =
      wordsBytes [(key.toUInt64 ^^^ address 1 0 (LeanCircuit.Circuits.Xmss.layerHi θ.val) 0) ^^^
        ((s : Nat).toUInt64 <<< 61), 0] :=
  addressBytes_chain_lane (layerHi_toNat θ) (layerHi_lt θ (by decide))
    (toNat_toUInt64_of_lt (by omega)) hk (by have := s.isLt; simp only [HashSig.chainLength, HashSig.winternitzBits] at this; omega)

theorem addressBytes_node (θ : LeanXmss.Layer) {key l : Nat} (hk : key < 2 ^ 32) (hl : l < 16) :
    LeanXmss.addressBytes (LeanXmss.hashDomainFields (.node θ (l + 1) (key / 2 ^ (l + 1)))) =
      wordsBytes [(key / 2 ^ (l + 1)).toUInt64 ^^^
        address 3 0 ((l + 1).toUInt64 ||| LeanCircuit.Circuits.Xmss.layerHi θ.val) 0, 0] := by
  have hθ := layerHi_toNat θ
  have h2 := θ.isLt
  unfold LeanXmss.layerCount at h2
  unfold LeanXmss.layerHi at hθ
  have hdiv : key / 2 ^ (l + 1) ≤ key := Nat.div_le_self _ _
  refine addressBytes_lane (tag := 3) rfl (by decide) ?_ (layerHi_lt θ (by omega))
    (toNat_toUInt64_of_lt (by omega)) (by omega)
  rw [UInt64.toNat_or, toNat_toUInt64_of_lt (by omega), hθ, nat_or_eq_add' (i := 23) (by omega) (by omega)]
  unfold LeanXmss.layerHi
  omega

end LeanCircuitFormal.Hash

end
