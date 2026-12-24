module

public import ProverAsm.Runtime.HashTable
import ProverAsm.Heavy

/-!
# SipHash-1-3, the hash of `std`'s `RandomState`

`std`'s `HashMap` hashes with `RandomState`, whose hasher is `core::hash::sip::SipHasher13`
(`library/core/src/hash/sip.rs`): SipHash with one compression round per 8-byte block and three
finalization rounds, keyed by `(k0, k1)`.

- `sipHash13 k0 k1 msg`: the hash of the bytes `msg` (`Hasher::write`, then `finish`): the whole
  8-byte little-endian blocks, then the tail word with the message's length (mod 256) in its top byte.
- `sipU32 k0 k1 k`: the hash of a `u32` key (`write_u32`: its 4 bytes, little-endian), the hasher
  `Shim/Start/Callees.lean`'s contracts take (`Hasher`); `sipU32_lt`: below `2^64`.
- `sipHash13_u32`: its closed form as the machine code schedules it: the message word
  `key | 4<<56`, `v3`'s constant pre-xored with the length byte (`0x7065646279746573` for
  `0x7465646279746573`), one c-round, then three d-rounds. `out_sipRound`: the last round's output
  without `v0`, which cancels.
- `rust_vectors`: Rust's `test_siphash_1_3` vectors (`library/coretests/tests/hash/sip.rs`) for a few
  lengths, and `sipU32` on the 4-byte one.
-/

namespace ProverAsm.Model.SipHash

open ProverAsm.Runtime.HashTable (u32Bytes)

@[expose] public section

/-- SipHash's state `(v0, v1, v2, v3)`. -/
structure SipState where
  v0 : BitVec 64
  v1 : BitVec 64
  v2 : BitVec 64
  v3 : BitVec 64

/-- One SipRound (`Sip13Rounds::c_rounds`/`d_rounds`' `compress!`). -/
def sipRound (s : SipState) : SipState :=
  let v0 := s.v0 + s.v1
  let v1 := s.v1.rotateLeft 13 ^^^ v0
  let v0 := v0.rotateLeft 32
  let v2 := s.v2 + s.v3
  let v3 := s.v3.rotateLeft 16 ^^^ v2
  let v0 := v0 + v3
  let v3 := v3.rotateLeft 21 ^^^ v0
  let v2 := v2 + v1
  let v1 := v1.rotateLeft 17 ^^^ v2
  let v2 := v2.rotateLeft 32
  ⟨v0, v1, v2, v3⟩

/-- The state of `Hasher::new_with_keys(k0, k1)`. -/
def sipInit (k0 k1 : BitVec 64) : SipState :=
  ⟨k0 ^^^ 0x736f6d6570736575#64, k1 ^^^ 0x646f72616e646f6d#64, k0 ^^^ 0x6c7967656e657261#64,
    k1 ^^^ 0x7465646279746573#64⟩

/-- One message word absorbed, with SipHash-1-3's single c-round. -/
def SipState.absorb (s : SipState) (m : BitVec 64) : SipState :=
  let s := sipRound { s with v3 := s.v3 ^^^ m }
  { s with v0 := s.v0 ^^^ m }

/-- The hash of a state: `v0 ^ v1 ^ v2 ^ v3`. -/
def SipState.out (s : SipState) : BitVec 64 := s.v0 ^^^ s.v1 ^^^ s.v2 ^^^ s.v3

/-- `finish`'s finalization after the last word: `v2 ^= 0xff`, three d-rounds, the output. -/
def SipState.finish (s : SipState) : BitVec 64 :=
  (sipRound (sipRound (sipRound { s with v2 := s.v2 ^^^ 0xff#64 }))).out

/-- The little-endian number of bytes. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc ↦ b.toNat + 256 * acc) 0

/-- The little-endian word of at most 8 bytes. -/
def leWord (bs : List UInt8) : BitVec 64 := BitVec.ofNat 64 (leNat bs)

/-- The message's whole 8-byte blocks absorbed; the state and the tail of fewer than 8 bytes. -/
def sipBlocks (s : SipState) : List UInt8 → SipState × List UInt8
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    sipBlocks (s.absorb (leWord [b0, b1, b2, b3, b4, b5, b6, b7])) rest
  | tail => (s, tail)

/-- **SipHash-1-3** of the bytes `msg` under the keys `(k0, k1)`, as one `write` and `finish`:
the blocks, then the tail word with the length's low byte at the top (`length << 56`). -/
def sipHash13 (k0 k1 : BitVec 64) (msg : List UInt8) : BitVec 64 :=
  let st := sipBlocks (sipInit k0 k1) msg
  (st.1.absorb (leWord st.2 ||| BitVec.ofNat 64 msg.length <<< 56)).finish

/-- **The hash of a `u32` key** under `RandomState`'s keys `(k0, k1)` (`write_u32`, `finish`): the
hasher of the hint map's contracts. -/
def sipU32 (k0 k1 : BitVec 64) (k : UInt32) : Nat := (sipHash13 k0 k1 (u32Bytes k)).toNat

theorem sipU32_lt (k0 k1 : BitVec 64) (k : UInt32) : sipU32 k0 k1 k < 2 ^ 64 :=
  (sipHash13 k0 k1 (u32Bytes k)).isLt

/-! ## The closed form for a `u32` -/

/-- A `u32` key's bytes, listed. -/
theorem u32Bytes_eq (k : UInt32) : u32Bytes k = [UInt8.ofNat (k.toNat / 256 ^ 0),
    UInt8.ofNat (k.toNat / 256 ^ 1), UInt8.ofNat (k.toNat / 256 ^ 2),
    UInt8.ofNat (k.toNat / 256 ^ 3)] := rfl

/-- A `u32` key's bytes, little-endian, read back. -/
theorem leNat_u32Bytes (k : UInt32) : leNat (u32Bytes k) = k.toNat := by
  have hk := k.toNat_lt
  simp only [u32Bytes_eq, leNat, List.foldr, UInt8.toNat_ofNat', Nat.pow_zero, Nat.div_one]
  omega

/-- The key's word and the length byte `4 << 56` share no bit: or is xor. -/
theorem u32Word_or (k : UInt32) :
    BitVec.ofNat 64 k.toNat ||| 0x0400000000000000#64 =
      BitVec.ofNat 64 k.toNat ^^^ 0x0400000000000000#64 := by
  have hk : k.toNat < 2 ^ 58 := by have := k.toNat_lt; omega
  rw [show (0x0400000000000000#64) = BitVec.twoPow 64 58 by decide +kernel]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, BitVec.getLsbD_ofNat]
  by_cases h : 58 = i
  · subst h
    rw [Nat.testBit_lt_two_pow hk]
    rfl
  · simp [h]

/-- **SipHash-1-3 of a `u32` key**, in the machine code's schedule: no whole block; `v3`'s
constant pre-xored with the length byte, so `v3` takes the key alone; one c-round; `v0` takes the
message word `key | 4<<56`; `v2 ^= 0xff`; three d-rounds. -/
theorem sipHash13_u32 (k0 k1 : BitVec 64) (k : UInt32) :
    sipHash13 k0 k1 (u32Bytes k) =
      (let w := BitVec.ofNat 64 k.toNat
       let s := sipRound ⟨k0 ^^^ 0x736f6d6570736575#64, k1 ^^^ 0x646f72616e646f6d#64,
         k0 ^^^ 0x6c7967656e657261#64, 0x7065646279746573#64 ^^^ w ^^^ k1⟩
       (sipRound (sipRound (sipRound
         ⟨s.v0 ^^^ (w ||| 0x0400000000000000#64), s.v1, s.v2 ^^^ 0xff#64, s.v3⟩))).out) := by
  have hb := u32Bytes_eq k
  have hw : leWord (u32Bytes k) = BitVec.ofNat 64 k.toNat := by rw [leWord, leNat_u32Bytes]
  have hlen : BitVec.ofNat 64 (u32Bytes k).length <<< 56 = 0x0400000000000000#64 := by
    rw [show (u32Bytes k).length = 4 by rw [hb]; rfl]
    decide +kernel
  have hblocks : sipBlocks (sipInit k0 k1) (u32Bytes k) = (sipInit k0 k1, u32Bytes k) := by
    rw [hb]; rfl
  have hc : 0x7065646279746573#64 = 0x7465646279746573#64 ^^^ 0x0400000000000000#64 := by
    decide +kernel
  have hv3 : 0x7465646279746573#64 ^^^ 0x0400000000000000#64 ^^^ BitVec.ofNat 64 k.toNat ^^^ k1 =
      k1 ^^^ 0x7465646279746573#64 ^^^ (BitVec.ofNat 64 k.toNat ^^^ 0x0400000000000000#64) := by
    ac_rfl
  simp only [sipHash13, hblocks]
  simp only [hw, hlen, SipState.absorb, SipState.finish, sipInit]
  rw [hc, hv3, ← u32Word_or]

/-- The output after a round, without `v0`: `v0` is xored into `v3`, so it cancels. With
`v1m = rotl(v1, 13) ^ (v0 + v1)`, `v3m = rotl(v3, 16) ^ (v2 + v3)` and `w = v2 + v3 + v1m`, it is
`rotl(v1m, 17) ^ w ^ rotl(w, 32) ^ rotl(v3m, 21)`. -/
theorem out_sipRound (s : SipState) :
    (sipRound s).out =
      (let v1m := s.v1.rotateLeft 13 ^^^ (s.v0 + s.v1)
       let v3m := s.v3.rotateLeft 16 ^^^ (s.v2 + s.v3)
       let w := s.v2 + s.v3 + v1m
       v1m.rotateLeft 17 ^^^ w ^^^ w.rotateLeft 32 ^^^ v3m.rotateLeft 21) := by
  simp only [sipRound, SipState.out]
  generalize (s.v0 + s.v1).rotateLeft 32 + (s.v3.rotateLeft 16 ^^^ (s.v2 + s.v3)) = y
  calc _ = (y ^^^ y) ^^^ ((s.v1.rotateLeft 13 ^^^ (s.v0 + s.v1)).rotateLeft 17 ^^^
          (s.v2 + s.v3 + (s.v1.rotateLeft 13 ^^^ (s.v0 + s.v1))) ^^^
          (s.v2 + s.v3 + (s.v1.rotateLeft 13 ^^^ (s.v0 + s.v1))).rotateLeft 32 ^^^
          (s.v3.rotateLeft 16 ^^^ (s.v2 + s.v3)).rotateLeft 21) := by ac_rfl
    _ = _ := by rw [BitVec.xor_self, BitVec.zero_xor]

/-! ## Rust's test vectors -/

/-- The keys of Rust's `test_siphash_1_3`. -/
def testK0 : BitVec 64 := 0x0706050403020100#64
def testK1 : BitVec 64 := 0x0f0e0d0c0b0a0908#64

/-- Its message of length `n`: the bytes `0, 1, …, n - 1`. -/
def testMsg (n : Nat) : List UInt8 := (List.range n).map UInt8.ofNat

theorem rust_vector_0 : sipHash13 testK0 testK1 (testMsg 0) =
    leWord [0xdc, 0xc4, 0x0f, 0x05, 0x58, 0x01, 0xac, 0xab] := by decide +kernel
theorem rust_vector_1 : sipHash13 testK0 testK1 (testMsg 1) =
    leWord [0x93, 0xca, 0x57, 0x7d, 0xf3, 0x9b, 0xf4, 0xc9] := by decide +kernel
theorem rust_vector_4 : sipHash13 testK0 testK1 (testMsg 4) =
    leWord [0x28, 0x83, 0xd3, 0x88, 0x60, 0x57, 0x75, 0xcf] := by decide +kernel
theorem rust_vector_7 : sipHash13 testK0 testK1 (testMsg 7) =
    leWord [0x40, 0x11, 0xb1, 0x9b, 0x98, 0x7d, 0x92, 0xd3] := by decide +kernel
theorem rust_vector_8 : sipHash13 testK0 testK1 (testMsg 8) =
    leWord [0x8e, 0x9a, 0x29, 0x8d, 0x11, 0x95, 0x90, 0x36] := by decide +kernel
theorem rust_vector_15 : sipHash13 testK0 testK1 (testMsg 15) =
    leWord [0x56, 0x99, 0x51, 0x2a, 0x6d, 0xd8, 0x20, 0xd3] := by decide +kernel
theorem rust_vector_63 : sipHash13 testK0 testK1 (testMsg 63) =
    leWord [0xa8, 0xb3, 0xbb, 0xb7, 0x62, 0x90, 0x19, 0x9d] := by decide +kernel

/-- `sipU32` on the key `0x03020100`, the bytes `0, 1, 2, 3`: Rust's vector of length 4. -/
theorem rust_vector_u32 : sipU32 testK0 testK1 0x03020100 =
    (leWord [0x28, 0x83, 0xd3, 0x88, 0x60, 0x57, 0x75, 0xcf]).toNat := by decide +kernel

end

#guard_axioms sipU32_lt
#guard_axioms sipHash13_u32
#guard_axioms out_sipRound
#guard_axioms rust_vector_63
#guard_axioms rust_vector_u32

end ProverAsm.Model.SipHash
