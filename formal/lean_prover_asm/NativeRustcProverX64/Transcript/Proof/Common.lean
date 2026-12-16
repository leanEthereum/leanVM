module

public import NativeProver.Transcript.Bytes
public import NativeRustcX64.KeccakF.Bytes
public import NativeRustcX64.TreeFold.Bytes

/-!
# Bytes and loads the transcript's entry points share on x86-64

What two or more of `transcript_new`, `transcript_observe`, `transcript_sample` and
`transcript_absorb_nonce` read of a memory, beside `NativeRustcX64.Hasher`'s and
`NativeRustcX64.TreeFold`'s lemmas (`bytesOf_of_bytesAt`, `TreeFold.bytesOf_append`,
`TreeFold.bytesAt_append`), which they import:

- `length_digestBytes`: a digest is 32 bytes.
- `wordBytes_toBitVec`: a word's bytes are its bit vector's `byteOf`s, for a word that is no
  `UInt64.ofBitVec` (`NativeRustcX64.Hasher.wordBytes_ofBitVec`).
- `bytesOf_zero`: bytes that are all zero. `bytesOf_state`: the state's 240 bytes by field.
- `load_word`: the environment's load of a word's bytes.
-/

public section

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
open ProverAsm.Statement.Transcript
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- A digest is 32 bytes. -/
theorem length_digestBytes (d : Digest256) : (digestBytes d).length = 32 := by
  rw [show digestBytes d = Native.Keccak.wordsBytes d.toList from rfl,
    Native.Keccak.Proof.length_wordsBytes, Vector.length_toList]

/-- A word's bytes are its bit vector's `byteOf`s. -/
theorem wordBytes_toBitVec (w : UInt64) : wordBytes w = (List.range 8).map (byteOf w.toBitVec) :=
  wordBytes_ofBitVec w.toBitVec

/-- The `n` bytes from `a` that are all zero. -/
theorem bytesOf_zero {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).getD 0 = 0) :
    bytesOf d a n = List.replicate n 0 :=
  List.eq_replicate_iff.mpr ⟨length_bytesOf .., fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h i (List.mem_range.mp hi)⟩

/-- The state's bytes by field: the tag, the challenge, the rate, the capacity, the count. -/
theorem bytesOf_state (d : DataMem) (a : BitVec 64) :
    bytesOf d a 240 = bytesOf d a 8 ++ bytesOf d (a + BitVec.ofNat 64 8) 24 ++
      (bytesOf d (a + BitVec.ofNat 64 32) 128 ++ bytesOf d (a + BitVec.ofNat 64 160) 72) ++
      bytesOf d (a + BitVec.ofNat 64 232) 8 := by
  show bytesOf d a (8 + 24 + (128 + 72) + 8) = _
  rw [TreeFold.bytesOf_append, TreeFold.bytesOf_append, TreeFold.bytesOf_append,
    TreeFold.bytesOf_append, add_ofNat_add]

/-- **A word in memory**: the environment's load of a word's bytes is the word. -/
theorem load_word {env : Env} {r off : Nat} {w : UInt64}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) (wordBytes w)) :
    env.load r off 8 = w.toBitVec := by
  refine load_of_wordAt ?_
  rw [WordAt, ← wordBytes_toBitVec]
  exact h

end NativeRustcProverX64.Transcript

end
