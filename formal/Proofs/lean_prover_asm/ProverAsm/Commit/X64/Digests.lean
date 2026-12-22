module

public import Bridge.Elf.X64.Spec.Mem
public import Bridge.ProverAsm.Statement.Keccak.Spec
public import Elf.X64.Sym.Mem
public import ProverAsm.Model.Merkle.Builder
public import ProverAsm.Model.Keccak.Sponge.Leaves
public import NativeProver.Transcript.Bytes

/-!
# Digests in memory, and a parent from its children's bytes

The facts about bytes the machine proofs of the Merkle builder's `absorb` and `complete` share: a window of
the bytes from an address (`chunk_bytesOf`, `bytesOf_split`), the digest at `i` of digests in memory
(`bytesAt_digest_get`), and a parent's hash from its children's bytes, the sponge from the zero state
(`spongeFrom_pair`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle

@[expose] public section

theorem length_bytesOf' (d : DataMem) (a : BitVec 64) (n : Nat) :
    (NativeRustcX64.bytesOf d a n).length = n := by
  simp [NativeRustcX64.bytesOf]

/-- Bytes in memory read back. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

/-- A window of the bytes from `a`. -/
theorem chunk_bytesOf (d : DataMem) (a : BitVec 64) {n len i : Nat} (h : (i + 1) * len ≤ n) :
    chunk (NativeRustcX64.bytesOf d a n) len i =
      NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 (i * len)) len := by
  rw [Nat.succ_mul] at h
  apply List.ext_getElem
  · simp only [chunk, List.length_take, List.length_drop, length_bytesOf']; omega
  · intro t h1 h2
    simp only [chunk, List.getElem_take, List.getElem_drop]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, NativeRustcX64.Sym.addr_add]

/-- The bytes from `a`, in two. -/
theorem bytesOf_split (d : DataMem) (a : BitVec 64) (k l : Nat) :
    NativeRustcX64.bytesOf d a (k + l) =
      NativeRustcX64.bytesOf d a k ++ NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 k) l := by
  apply List.ext_getElem (by simp only [List.length_append, length_bytesOf'])
  intro t h1 h2
  rw [length_bytesOf'] at h1
  by_cases ht : t < k
  · rw [List.getElem_append_left (by rw [length_bytesOf']; exact ht)]
    simp [NativeRustcX64.bytesOf]
  · rw [List.getElem_append_right (by rw [length_bytesOf']; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range, NativeRustcX64.Sym.addr_add]
    rw [show k + (t - k) = t by omega]

/-- The digest at `i` of digests in memory. -/
theorem bytesAt_digest_get {d : DataMem} {a : BitVec 64} (g : Nat → Digest256) {n i : Nat} (hi : i < n)
    (h : BytesAt d a ((List.range n).flatMap fun t ↦ digestBytes (g t))) :
    BytesAt d (a + BitVec.ofNat 64 (32 * i)) (digestBytes (g i)) := by
  have hd : ∀ v : Digest256, (digestBytes v).length = 32 := NativeProver.Transcript.length_digestBytes
  intro s hs
  rw [hd] at hs
  rw [NativeRustcX64.Sym.addr_add]
  have hsplit : (List.range n).flatMap (fun t ↦ digestBytes (g t)) =
      ((List.range i).flatMap fun t ↦ digestBytes (g t)) ++ digestBytes (g i) ++
        ((List.range (n - i - 1)).flatMap fun t ↦ digestBytes (g (i + 1 + t))) := by
    rw [show n = i + 1 + (n - i - 1) by omega, List.range_add, List.flatMap_append, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    simp only [show i + 1 + (n - i - 1) - i - 1 = n - i - 1 by omega]
  have hl : ((List.range i).flatMap fun t ↦ digestBytes (g t)).length = 32 * i := by
    rw [ProverAsm.Model.Keccak.Sponge.length_flatMap_range _ 32 i fun t _ => hd _, Nat.mul_comm]
  have := h (32 * i + s) (by rw [hsplit]; simp [hl, hd]; omega)
  rw [this]
  simp only [hsplit, List.append_assoc]
  rw [List.getElem_append_right (by rw [hl]; omega),
    List.getElem_append_left (by rw [hd]; simp [hl]; omega)]
  simp [hl]

/-- The zero state's lanes. -/
theorem lanesOf_zero : lanesOf (List.replicate 200 0) = Vector.replicate 25 0 := by decide

/-- **`spongeFrom` from the zero state of two digests' bytes is their `hashPair`.** -/
theorem spongeFrom_pair (l r : Digest256) :
    spongeFrom (Vector.replicate 25 0) (digestBytes l ++ digestBytes r) = hashPair keccakF1600 l r := rfl

end

end ProverAsm.Commit.X64
