module

public import ProverAsm.Commit.X64.Finish.FinExit
public import ProverAsm.Commit.X64.Absorb.Leaves

/-!
# `MerkleBuilder::absorb`: the builder in a new memory

`BuilderAt` of a model state `st'` that differs from `st` only in its nodes, in a memory that agrees with
`st`'s on the builder's bytes outside its `OnceLock` (bytes `288` to `312`) and on the counters, its
`OnceLock` holding flags, given the nodes of `st'` in the new memory (`builderAt_transport`). A node's slot
from the cut up lies in the nodes' buffer (`slot_lt`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open LeanVM.Protocol.KeccakHash (digestBytes)

@[expose] public section

/-- **A node's slot is in the nodes' buffer**: node `i` of level `j`, from the cut `c` up to the root of
`2^k` leaves, is below the buffer's `2^(k+1) >> c - 1` nodes. -/
theorem slot_lt {k c j i : Nat} (hc : c ≤ j) (hj : j ≤ k) (hi : i < 2 ^ k >>> j) :
    flatStart (2 ^ k) j - flatStart (2 ^ k) c + i < (2 * 2 ^ k) >>> c - 1 := by
  rw [flatStart_sub hc (by omega), shift_pow hj, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega,
    shift_pow (by omega)] at *
  have h1 : 2 ^ (k + 1 - j) = 2 * 2 ^ (k - j) := by
    rw [show k + 1 - j = (k - j) + 1 by omega, Nat.pow_succ]; omega
  have h2 : 2 ^ (k + 1 - j) ≤ 2 ^ (k + 1 - c) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Bytes inside a range apart from another are apart from it. -/
theorem apart_sub {a a' b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b m := by
  unfold Apart at h ⊢; omega

/-- A byte `x` past `a`, below `n`, is in the `n` bytes from `a`. -/
theorem inRange_add {a : BitVec 64} {n x : Nat} (h : x < n) (h64 : x < 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 x) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  exact h

/-- A Keccak state's bytes: 200. -/
theorem length_stateBytes (s : LeanVM.Semantics.KeccakState) : (stateBytes s).length = 200 := by
  simp [stateBytes, List.length_flatMap, LeanVM.Protocol.KeccakHash.wordBytes]

section
variable {d d' : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat} {st st' : Builder}
  {fp : Option (BitVec 64 × Nat)}

/-- A `usize` of the builder outside its `OnceLock`, in memory that agrees there. -/
theorem usize_tr (hb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    {o v : Nat} (ho : o + 8 ≤ 288 ∨ (312 ≤ o ∧ o + 8 ≤ 328)) (h : UsizeAt d (off p o) v) : UsizeAt d' (off p o) v :=
  ProverAsm.Bus.X64.Coarsen.UsizeAt.of_eq h fun i hi => by
    simp only [off]; rw [addr_add]; exact hb _ (by omega) (by omega)

/-- Bytes of the builder below its `OnceLock`, in memory that agrees there. -/
theorem bytes_tr (hb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    {o : Nat} {l : List UInt8} (ho : o + l.length ≤ 288) (h : BytesAt d (off p o) l) : BytesAt d' (off p o) l :=
  fun i hi => by
    have := h i hi
    simp only [off] at this ⊢; rw [addr_add] at this ⊢; rw [hb _ (by omega) (by omega)]; exact this

/-- The leaf hasher, below byte `224`, in memory that agrees there. -/
theorem leafHasherAt_tr (hb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    {h : LeafHasher} (hl : LeafHasherAt d p h) : LeafHasherAt d' p h := by
  obtain ⟨h8, hrest⟩ := hl
  have u0' : ∀ {v}, UsizeAt d p v → UsizeAt d' p v := fun h =>
    ProverAsm.Bus.X64.Coarsen.UsizeAt.of_eq h fun i hi => hb i (by omega) (by omega)
  refine ⟨usize_tr hb (by omega) h8, ?_⟩
  split
  · rename_i hs
    rw [ite_eq_left hs] at hrest
    exact ⟨u0' hrest.1, bytes_tr hb (by rw [length_stateBytes]; omega) hrest.2⟩
  · rename_i hs
    rw [ite_eq_right hs] at hrest
    exact ⟨u0' hrest.1, usize_tr hb (by omega) hrest.2.1,
      bytes_tr hb (by rw [length_stateBytes]; omega) hrest.2.2⟩

/-- A `usize` below `256^n` is the word of its low `n` bytes. -/
theorem wordAt_of_usizeAt {v n : Nat} {a : BitVec 64} (h : UsizeAt d a v) (hn : n ≤ 8) (hv : v < 256 ^ n) :
    WordAt d a n v :=
  wordAt_of_digits hv fun i hi => by
    rw [ProverAsm.Bus.X64.Coarsen.bytes_of_usizeAt h i (by omega)]
    simp only [byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

/-- **The builder's hasher, as `LeafHasher::hash`'s contract reads it**: `Staged` when the image is not the
row, and its state's bytes the zero prefix's. -/
theorem leafHasherAt_stmt {h : LeafHasher} (hl : LeafHasherAt d p h) :
    ProverAsm.Statement.Keccak.LeafHasherAt d p (decide (h.image ≠ h.rowBytes)) h.rowBytes h.image ∧
      NativeRustcX64.bytesOf d (ProverAsm.Statement.Keccak.leafStateAddr p (decide (h.image ≠ h.rowBytes))) 200 =
        stateBytes (zeroPrefix LeanVM.Semantics.keccakF1600 h.zeroBlocks) := by
  obtain ⟨h8, hrest⟩ := hl
  have w8 : WordAt d (off p 8) 8 h.rowBytes := wordAt_of_usizeAt h8 le_rfl (h8.1.trans_eq (by decide))
  by_cases hs : h.image = h.rowBytes
  · rw [ite_eq_left hs] at hrest
    rw [decide_eq_false (fun h' => h' hs)]
    have hb := bytesOf_of_bytesAt hrest.2
    rw [length_stateBytes] at hb
    exact ⟨⟨wordAt_of_usizeAt hrest.1 (by omega) (by decide), w8, fun h' => by cases h'⟩, hb⟩
  · rw [ite_eq_right hs] at hrest
    rw [decide_eq_true hs]
    have hb := bytesOf_of_bytesAt hrest.2.2
    rw [length_stateBytes] at hb
    exact ⟨⟨wordAt_of_usizeAt hrest.1 (by omega) (by decide), w8,
      fun _ => wordAt_of_usizeAt hrest.2.1 le_rfl (hrest.2.1.1.trans_eq (by decide))⟩, hb⟩

/-- **The builder of `st'` in `d'`**: `st` in `d`, `st'` differing only in its nodes, `d'` agreeing on the
builder outside its `OnceLock` and on the counters, keeping `d`'s data memory, holding the nodes of `st'` and
the flags `fp'` in the `OnceLock`. -/
theorem builderAt_transport (hB : BuilderAt d p lanes st np up ups fp) (hN : st'.numLeaves = st.numLeaves)
    (hc : st'.cut = st.cut) (hl : st'.leaves = st.leaves) (hla : st'.lanes = st.lanes) (hu : st'.units = st.units)
    (hb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hcnt : ∀ a, InRegions (builderRegions p np up ups none st).tail.tail a → (d.get? a).isSome →
      d'.get? a = d.get? a)
    (hk : Kept d d')
    (hn : ∀ j i v, st'.cut ≤ j → j ≤ Nat.log2 st'.numLeaves → i < st'.width j → st'.nodes j i = some v →
      BytesAt d' (off np (32 * (flatStart st'.numLeaves j - flatStart st'.numLeaves st'.cut + i))) (digestBytes v))
    {fp' : BitVec 64 × Nat} (hol : OnceLockAt d' (off p 288) (some fp')) :
    BuilderAt d' p lanes st' np up ups (some fp') := by
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, hcut, hleaf, ⟨cap, v0, v8, v16, hcap⟩, u248, u256, u264, u312, u320, hnw, hmap, -,
    u272, u280, hlen, hcs, -⟩ := hB
  have hw : ∀ j, st'.width j = st.width j := fun j => by simp only [Builder.width, hN]
  have huc : ∀ j, unitCount st' j = unitCount st j := fun j => by simp only [unitCount, hw]
  obtain ⟨f, n⟩ := fp'
  obtain ⟨w16, u0, u8, hmf⟩ := hol
  refine ⟨hla ▸ hlanes, ⟨K, hN ▸ hK, hK62⟩, hN ▸ hc ▸ hcut, ?_, ?_, usize_tr hb (by omega) u248,
    hN ▸ usize_tr hb (by omega) u256, hc ▸ usize_tr hb (by omega) u264, hN ▸ usize_tr hb (by omega) u312,
    hc ▸ usize_tr hb (by omega) u320, hN ▸ hc ▸ hnw, hN ▸ hc ▸ fun i hi => hk _ (hmap i hi), hn,
    usize_tr hb (by omega) u272, usize_tr hb (by omega) u280, hN ▸ hlen, fun j hj => ?_, ?_⟩
  · -- the leaf hasher, below byte 224
    rw [hl]; exact leafHasherAt_tr hb hleaf
  · -- the nodes' `Vec`, bytes `224` to `248`
    refine ⟨cap, usize_tr hb (by omega) v0, ?_, ?_, by rw [hN, hc]; exact hcap.1, hcap.2⟩
    · rw [off_off] at v8 ⊢; exact usize_tr hb (by omega) v8
    · rw [off_off] at v16 ⊢; rw [hN, hc]; exact usize_tr hb (by omega) v16
  · -- the counters
    have hL : ups.length ≤ 63 := by
      have := Nat.log2_le_self st.numLeaves
      rw [hK, Nat.log2_two_pow] at hlen; omega
    obtain ⟨c0, c8, cu⟩ := hcs j hj
    have hR : ∀ {b : BitVec 64} {o w : Nat} {v : Nat}, (b, w) ∈ (builderRegions p np up ups none st).tail.tail →
        o + 8 ≤ w → w < 2 ^ 64 → UsizeAt d (off b o) v → UsizeAt d' (off b o) v := by
      intro b o w v hr hle h64 h
      exact ProverAsm.Bus.X64.Coarsen.UsizeAt.of_eq h fun i hi => by
        have hs := ProverAsm.Bus.X64.Coarsen.bytes_of_usizeAt h i hi
        simp only [off] at hs ⊢; rw [addr_add] at hs ⊢
        exact hcnt _ ⟨(b, w), hr, inRange_add (by omega) (by omega)⟩ (by rw [hs]; rfl)
    have hup : (up, 16 * ups.length) ∈ (builderRegions p np up ups none st).tail.tail := by
      simp [builderRegions]
    refine ⟨hR hup (by omega) (by omega) c0, huc j ▸ hR hup (by omega) (by omega) c8, fun u hu' => ?_⟩
    rw [huc j] at hu'
    rw [hu]
    have hupj : (ups[j], 8 * unitCount st j) ∈ (builderRegions p np up ups none st).tail.tail := by
      simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]⟩)
    have hucb : unitCount st j ≤ st.numLeaves / 1024 + 1 := by
      unfold unitCount Builder.width
      rw [show unitNodes = 1024 from rfl]
      have := Nat.shiftRight_le st.numLeaves j
      omega
    have : st.numLeaves ≤ 2 ^ 62 := hK ▸ Nat.pow_le_pow_right (by decide) hK62
    exact hR hupj (by omega) (by omega) (cu u hu')
  · -- the flags
    exact ⟨by rw [off_off] at w16; exact w16, u0, by rw [off_off] at u8; exact u8, hmf⟩

end

end

end ProverAsm.Commit.X64.Absorb
