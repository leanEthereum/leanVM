module

public import ProverAsm.Statement.Transcript.Arm
public import NativeRustcArm.Hasher.Bytes

/-!
# Bytes and words in memory, for every entry point of the transcript on AArch64

What two or more of `transcript_new`, `transcript_observe`, `transcript_sample` and
`transcript_absorb_nonce` use of memory, beyond `NativeRustcArm.Hasher`'s lemmas on `bytesOf`:
- bytes: a digest's length (`length_digestBytes`), the bytes from an address as a prefix and the
  rest (`bytesOf_append`), the concatenation of bytes in memory (`bytesAt_append`), and that they
  are data memory (`mapped_of_bytesAt`);
- words: a byte of a word's bytes (`getD_wordBytes`), the value of a word's bytes
  (`ofBytes_wordBytes`) and the word a load reads (`load_word`);
- the frame of 32 bytes above `keccak_f`'s stack, which `transcript_sample` and
  `transcript_absorb_nonce` both have (`stack_frame`).
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm NativeRustcArm.Sym NativeRustcArm.Hasher
open ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

public section

/-! ## Bytes -/

/-- A digest is 32 bytes. -/
theorem length_digestBytes (d : Digest256) : (digestBytes d).length = digestSize := by
  simp [digestBytes, List.length_flatMap, length_wordBytes]

/-- The bytes from `a` are those of a prefix, then the rest. -/
theorem bytesOf_append (d : DataMem) (a : BitVec 64) (n k : Nat) :
    bytesOf d a (n + k) = bytesOf d a n ++ bytesOf d (a + BitVec.ofNat 64 n) k := by
  unfold NativeRustcArm.bytesOf
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [add_ofNat_add]

/-- The concatenation of bytes in memory. `lean_sig_asm` proves it in
`NativeRustcArm.SphincsVerify.Digest.Copy`, whose imports are the proof of the leanSPHINCS
verifier's digest, which no entry point of the transcript calls. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h₁ : BytesAt d a xs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases hx : i < xs.length
  · rw [List.getElem_append_left hx]
    exact h₁ i hx
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - xs.length) (by omega)
    rwa [add_ofNat_add, show xs.length + (i - xs.length) = i by omega] at this

/-- A buffer that holds bytes is data memory. `lean_sig_asm` proves it next to `bytesAt_append`,
in `NativeRustcArm.SphincsVerify.Digest.Copy`. -/
theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : BytesAt d a bs) : Mapped d a bs.length := fun i hi => by
  rw [h i hi]
  rfl

/-! ## Words -/

/-- A byte of a word's bytes. -/
theorem getD_wordBytes (w : UInt64) {t : Nat} (ht : t < 8) :
    (wordBytes w).getD t 0 = byteOf w.toBitVec t := by
  rw [show wordBytes w = (List.range 8).map (byteOf w.toBitVec) from wordBytes_ofBitVec w.toBitVec]
  simp [List.getD_eq_getElem?_getD, ht]

/-- The value Kraken loads from a word's bytes is the word. -/
theorem ofBytes_wordBytes (w : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes w)) = w.toBitVec := by
  rw [← ofInt_ofBytes_byteOf w.toBitVec, ← wordBytes_ofBitVec]

/-- The word a load reads where memory holds a word's bytes. -/
theorem load_word {env : Env} {r off N : Nat} {a : BitVec 64} (hb : env.base r = a)
    (hN : off + 8 ≤ N) (hmap : Mapped env.mem0 a N) {w : UInt64}
    (hw : bytesOf env.mem0 (a + BitVec.ofNat 64 off) 8 = wordBytes w) :
    env.load r off 8 = w.toBitVec := by
  rw [load_eq_bytesOf env hb hN hmap, ← bytesOf_add _ _ hN, hw, ofBytes_wordBytes]

/-! ## Addresses -/

/-- A byte of the 32-byte frame is one of the 224 bytes of stack below the entry SP. -/
theorem stack_frame {s : BitVec 64} {i : Nat} :
    s - BitVec.ofNat 64 224 + BitVec.ofNat 64 (192 + i) = s - 32#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

end

end NativeRustcProverArm.Transcript
