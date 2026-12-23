module

public import ProverAsm.Witness.X64.Tramp.Interfaces
public import ProverAsm.Model.KeccakGkr.Witness.Rounds
public import ProverAsm.Model.Keccak.Contract
public import ProverAsm.Runtime.Bytes
public import Elf.X64.Sym

/-!
# A round's words, as bytes

The machine proofs of a round see memory byte by byte, the round's contract (`RoundPost`) word by
word (`BufIs`, `bufOf`) and its model (`linearB`, `chi`, `iota`) on words of the Rust's buffers.
Here, `WordBytes d a x`: the 8 bytes of `d` at `a` are those of the 64-bit word `x`, little-endian;

- `wordBytes_wordOf`, `wordAt_of_wordBytes`, `load_of_wordBytes`: a mapped word's bytes, a word's
  bytes as `WordAt`, and as the executor's load;
- `linear_wordBytes`: the bytes of `linearSliced` of a state's bytes (what `positions::linear`
  writes, `LinearSpec`) are those of `linearB` of the state's words, whatever `u` held;
- `apart_of_not_inRange`: ranges apart from bytes not in a range.
-/

namespace ProverAsm.Witness.X64.Tramp.Round

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Witness ProverAsm.Statement.Keccak ProverAsm.Model.Keccak.Sponge
open ProverAsm.Model.Keccak.Contract (testBit_wordOfBits)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.KeccakGkr LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The 8 bytes of `d` at `a` are the word `x`'s, little-endian. -/
def WordBytes (d : DataMem) (a x : BitVec 64) : Prop :=
  ∀ t < 8, d.get? (a + BitVec.ofNat 64 t) = some (Sym.byteOf x t)

end

public section

/-- Byte `t < 8` of the word of the little-endian bytes `bs`, `8` of them. -/
theorem byteOf_ofBytes {bs : List UInt8} (hbs : bs.length = 8) {t : Nat} (ht : t < 8) :
    Sym.byteOf (BitVec.ofNat 64 (Nat.ofBytes bs)) t = bs[t]'(by omega) := by
  have hlt := natOfBytes_lt bs
  rw [hbs] at hlt
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, UInt8.toNat_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
    natOfBytes_div bs t (by omega)]

/-- The number `wordOf` reads, as `Nat.ofBytes` of the bytes. -/
theorem wordOf_eq_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : wordOf d a n = ((List.range n).map fun i ↦
        ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum := rfl
    rw [wordOf, List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [natOfBytes_append_single, List.length_map, List.length_range, ← hw, ih, Nat.mul_comm]

/-- **A mapped word's bytes** are those of the number `wordOf` reads. -/
theorem wordBytes_wordOf {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    WordBytes d a (BitVec.ofNat 64 (wordOf d a 8)) := by
  intro t ht
  rw [wordOf_eq_ofBytes, byteOf_ofBytes (by simp) ht]
  simp only [List.getElem_map, List.getElem_range]
  have := h t ht
  revert this
  cases d.get? (a + BitVec.ofNat 64 t) <;> simp

/-- **A word's bytes, as `WordAt`.** -/
theorem wordAt_of_wordBytes {d : DataMem} {a x : BitVec 64} (h : WordBytes d a x) :
    WordAt d a 8 x.toNat :=
  wordAt_of_digits (by have := x.isLt; simpa using this) fun i hi ↦ by
    rw [h i hi, Sym.byteOf, Nat.pow_mul]

/-- The word `WordAt` names, as the bytes. -/
theorem wordBytes_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    WordBytes d a (BitVec.ofNat 64 v) := h.2 ▸ wordBytes_wordOf h.1

theorem WordBytes.mapped {d : DataMem} {a x : BitVec 64} (h : WordBytes d a x) : Mapped d a 8 :=
  fun t ht ↦ by rw [h t ht]; rfl

/-- **The word of the buffer at `a`** whose bytes are `x`'s. -/
theorem bufOf_of_wordBytes {d : DataMem} {a x : BitVec 64} {k : Nat}
    (h : WordBytes d (a + BitVec.ofNat 64 (8 * k)) x) : bufOf d a k = UInt64.ofBitVec x := by
  have := (wordAt_of_wordBytes h).2
  unfold bufOf
  rw [this]
  apply UInt64.toBitVec_inj.mp
  simp

/-- **The executor's load** of a word whose bytes are `x`'s. -/
theorem load_of_wordBytes {env : Env} {r o : Nat} {x : BitVec 64}
    (h : ∀ t < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + t)) = some (Sym.byteOf x t)) :
    env.load r o 8 = x := by
  rw [Env.load_of_bytesAt (bs := (List.range 8).map (Sym.byteOf x)) (by simp) fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, h i hi]
    simp]
  have := ofBytes_byteOf x 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  rw [this, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  have := x.isLt
  omega

/-! ## Ranges -/

/-- Two ranges that do not wrap are apart when no byte of the first, which is not empty, is in the
second, which is not empty either. -/
theorem apart_of_not_inRange {a A : BitVec 64} {n N : Nat} (hn : 0 < n) (hN : 0 < N) (ha : NoWrap a n)
    (hA : NoWrap A N) (h : ∀ i < n, ¬ InRange A N (a + BitVec.ofNat 64 i)) : Apart a n A N := by
  unfold Apart
  unfold NoWrap at ha hA
  by_cases h1 : a.toNat + n ≤ A.toNat
  · exact .inl h1
  by_cases h2 : A.toNat + N ≤ a.toNat
  · exact .inr h2
  exfalso
  by_cases hle : A.toNat ≤ a.toNat
  · refine h 0 hn ?_
    rw [inRange_iff hA, BitVec.add_zero]
    omega
  · have hi := h (A.toNat - a.toNat) (by omega)
    rw [inRange_iff hA, toNat_add_ofNat _ _ (by omega)] at hi
    omega

/-! ## The bytes of `linearSliced` -/

/-- Byte `L·k + t` of a concatenation of lists of length `L` is byte `t` of list `k`. -/
theorem getElem_flatMap_range {f : Nat → List UInt8} {L : Nat} (hf : ∀ i, (f i).length = L) :
    ∀ (n k t : Nat), k < n → t < L →
      ((List.range n).flatMap f)[L * k + t]? = (f k)[t]?
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, t, hk, ht => by
    have hlen : ((List.range n).flatMap f).length = L * n := by
      clear hk
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih,
          List.flatMap_singleton, hf, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hkn : k < n
    · have := Nat.mul_le_mul_left L (show k + 1 ≤ n by omega)
      rw [List.getElem?_append_left (by rw [hlen, Nat.mul_succ] at *; omega),
        getElem_flatMap_range hf n k t hkn ht]
    · have : k = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show L * k + t - L * k = t by omega]

/-- Byte `t` of `wordBytes x` is byte `t` of its bits. -/
theorem wordBytes_getElem? (x : UInt64) {t : Nat} (ht : t < 8) :
    (wordBytes x)[t]? = some (Sym.byteOf x.toBitVec t) := by
  rw [wordBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some]
  congr 1
  apply UInt8.toNat_inj.mp
  rw [Sym.byteOf, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    show (8 * t).toUInt64.toNat % 64 = 8 * t by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega,
    Nat.shiftRight_eq_div_pow]
  rfl

/-- A lane of bytes whose bytes are those of the word `x` is `x`. -/
theorem laneOf_byteOf (x : BitVec 64) : laneOf (Sym.byteOf x) = UInt64.ofBitVec x :=
  eq_of_testBit fun t ht ↦ by
    rw [testBit_laneOf, Sym.byteOf, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp only [ht, decide_true, Bool.true_and, show t % 8 < 8 by omega]
    rw [show t % 8 + 8 * (t / 8) = t by omega]
    rfl

/-- **The positions of a state's bytes are its buffer's words**: lane `i` of `bytesOf d st 102400`
(`littleEndianLane`) is word `i` of `bufOf d st`, when the state is data memory. -/
theorem littleEndianLane_bytesOf {d : DataMem} {st : BitVec 64} (hm : Mapped d st 102400) {i : Nat}
    (hi : i < 12800) :
    littleEndianLane (bytesOf d st 102400) i = bufOf d st i := by
  have hw := wordBytes_wordOf (d := d) (a := st + BitVec.ofNat 64 (8 * i)) fun t ht ↦ by
    rw [addr_add]; exact hm _ (by omega)
  rw [bufOf_of_wordBytes hw, littleEndianLane_eq, ← laneOf_byteOf]
  refine laneOf_congr fun k hk ↦ ?_
  rw [List.getD_eq_getElem?_getD, NativeRustcX64.bytesOf, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, Option.getD_some, ← addr_add, hw k hk]
  rfl

theorem bitOf_unslice (bytes : List UInt8) {j : Nat} (hj : j < 1600) (x : Nat) :
    bitOf (unslice bytes x) j = slicedBit bytes j x := by
  rw [bitOf, lane_eq_getElem _ (by omega), unslice, Vector.getElem_ofFn, ← BitVec.testBit_toNat,
    UInt64.toNat_toBitVec, testBit_wordOfBits _ (Nat.mod_lt _ (by decide))]
  congr 1
  simp only
  omega

/-- A state's buffer holds the 512 states `unslice` reads from its bytes. -/
theorem sliced_bufOf {d : DataMem} {st : BitVec 64} (hm : Mapped d st 102400) :
    Sliced (bufOf d st) (unslice (bytesOf d st 102400)) := by
  intro j hj w hw b hb
  rw [bitOf_unslice _ hj, slicedBit, ← littleEndianLane_bytesOf hm (by omega),
    show (64 * w + b) / 64 = w by omega, show (64 * w + b) % 64 = b by omega,
    ← BitVec.testBit_toNat, UInt64.toNat_toBitVec]

/-- **What `positions::linear` writes**: the bytes of `linearSliced` of a state's bytes are, word
`k` by word, those of `linearB` of the state's words (any buffer `B` that has them), whatever `u`
held. -/
theorem linear_wordBytes {d d' : DataMem} {st u : BitVec 64} (hm : Mapped d st 102400)
    (h : BytesAt d' u (linearSliced (bytesOf d st 102400))) {B : Model.KeccakGkr.Witness.Buf}
    (hB : ∀ k < 12800, B k = bufOf d st k) (v : Model.KeccakGkr.Witness.Buf) {k : Nat}
    (hk : k < 12800) :
    WordBytes d' (u + BitVec.ofNat 64 (8 * k)) (linearB B v k).toBitVec := by
  intro t ht
  let bytes := NativeRustcX64.bytesOf d st 102400
  -- The word `slice` writes at position `k / 8`, word `k % 8`.
  let W : UInt64 := wordOfBits fun b ↦ bitOf (Keccak.linear (unslice bytes (64 * (k % 8) + b))) (k / 8)
  have hS : Sliced B (unslice bytes) := fun j hj w hw b hb ↦ by
    rw [hB _ (by omega)]
    exact sliced_bufOf hm j hj w hw b hb
  have hw : W = linearB B v k := eq_of_testBit fun b hb ↦ by
    have hs := linearB_sliced hS v (k / 8) (by omega) (k % 8) (by omega) b hb
    rw [show 8 * (k / 8) + k % 8 = k by omega] at hs
    rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec] at hs
    rw [show W.toNat.testBit b = _ from testBit_wordOfBits _ hb, hs]
  have hl8 : ∀ j, ((List.range 8).flatMap fun w ↦ wordBytes (wordOfBits fun t ↦
      bitOf (Keccak.linear (unslice bytes (64 * w + t))) j)).length = 64 := fun j ↦ by
    simp [List.length_flatMap, wordBytes]
    rfl
  have e : (linearSliced bytes)[8 * k + t]? = some (Sym.byteOf W.toBitVec t) := by
    rw [linearSliced, slice, show 8 * k + t = 64 * (k / 8) + (8 * (k % 8) + t) by omega,
      getElem_flatMap_range hl8 1600 _ _ (by omega) (by omega),
      getElem_flatMap_range (fun _ ↦ by simp [wordBytes]) 8 _ _ (by omega) ht,
      wordBytes_getElem? _ ht]
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp e
  rw [addr_add, h _ hlt, heq, hw]

end

end ProverAsm.Witness.X64.Tramp.Round
