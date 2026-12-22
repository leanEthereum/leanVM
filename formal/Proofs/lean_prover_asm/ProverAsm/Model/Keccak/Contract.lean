module

public import Bridge.ProverAsm.Statement.Keccak.Spec
public import ProverAsm.Model.Keccak.Sponge.Leaves
public import ProverAsm.Model.Keccak.Sponge.Nonce
public import ProverAsm.Model.Keccak.Sponge.Linear

/-!
# The Keccak contracts' values are the Rust-shaped models'

The contracts of `ProverAsm.Statement.Keccak` (`Bridge/ProverAsm/Statement/Keccak/`) state each
entry point's result on the specification's Keccak (`Keccak/Spec.lean`). The machine proofs reach
the Rust-shaped models (`ProverAsm.Model.Keccak.Sponge`). These lemmas join the two:

- `spongeFrom_zero`: from the zero state `spongeFrom` is `keccak256`;
- `hashMany_eq`: `hash_many_from_state_uninit`'s model is `hashMany`, for `n` inputs of `len` bytes;
- `firstNonce_eq_firstPassing`: `first_nonce`'s model at `out = 3` is `firstPassing`, for `at < 25`;
- `linearSliced_eq`: `positions::linear`'s model on `[u64; 8]` with the lane-wise XOR, read from and
  written to bytes (`positionsOf`, `positionsBytes'`), is `linearSliced`, whatever `out` held;
- `hashLeaves_eq_leafDigests`: `LeafHasher::hash`'s model is `leafDigests` on the hasher's shape and
  its zero prefix's state.
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Contract

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge ProverAsm.Statement.Keccak

/-! ## The sponge -/

theorem spongeFrom_eq : spongeFrom = Merkle.hashFromState keccakF1600 := rfl

/-- **From the zero state `spongeFrom` is the specification's `keccak256`**: the bridge for the
statement's redefinition of the sponge. -/
theorem spongeFrom_zero (data : List UInt8) : spongeFrom (Vector.replicate 25 0) data = keccak256 data :=
  rfl

/-- **`hash_many_from_state_uninit`'s model is `hashMany`.** -/
theorem hashMany_eq (data : List UInt8) (len : Nat) (state : KeccakState) (n : Nat)
    (hd : data.length = n * len) :
    hashManyFromStateUninit data len state n = hashMany data len state n := by
  rw [hashManyFromStateUninit_eq _ _ _ _ hd]
  rfl

/-- **`LeafHasher::hash`'s model is `leafDigests`**, the hasher `Staged` when its image is not
its row. -/
theorem hashLeaves_eq_leafDigests (h : Merkle.LeafHasher) (hr : 0 < h.rowBytes) (hi : 0 < h.image)
    (ht : h.image ≤ Sponge.stageTileBytes) (rows : List UInt8) (n : Nat)
    (hlen : rows.length = n * h.rowBytes) :
    hashLeaves h rows n = leafDigests (decide (h.image ≠ h.rowBytes)) h.rowBytes h.image
      (zeroPrefixState h.zeroBlocks) rows n := by
  rw [hashLeaves_eq h hr hi ht rows n hlen, zeroPrefixState_eq]
  refine congrArg List.flatten (List.map_congr_left fun i _ ↦
    congrArg digestBytes (congrArg (Merkle.hashFromState keccakF1600 _) ?_))
  unfold Merkle.LeafHasher.imageOf leafImage
  by_cases hs : h.image = h.rowBytes
  · rw [ite_eq_left hs, decide_eq_false (fun h ↦ h hs)]
    rfl
  · rw [ite_eq_right hs, decide_eq_true hs]
    rfl

/-! ## The proof-of-work search -/

theorem toUInt64_toNat (s : UInt64) : s.toNat.toUInt64 = s := by
  rw [Nat.toUInt64_eq, UInt64.ofNat_toNat]

theorem noncePasses_eq (template : KeccakState) {pos : Nat} (hpos : pos < 25) (mask s : UInt64) :
    noncePasses template pos mask s = Transcript.passes keccakF1600 template pos 3 mask s.toNat := by
  have e : xorLane template pos s = template.setIfInBounds pos (Keccak.lane template pos ^^^ s) := by
    apply Vector.ext
    intro j hj
    rw [Vector.getElem_setIfInBounds, xorLane, Vector.getElem_ofFn, lane_eq _ _ hpos]
    by_cases h : j = pos
    · subst h; simp
    · simp [h, Ne.symm h]
  unfold noncePasses Transcript.passes grindLane
  rw [toUInt64_toNat, e]

theorem range_succ_map (s : UInt64) (c : Nat) :
    (List.range (c + 1)).map (fun i ↦ s + i.toUInt64) =
      s :: (List.range c).map fun i ↦ s + 1 + i.toUInt64 := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congr (congrArg _ (by apply UInt64.toNat_inj.mp; simp)) (List.map_congr_left fun i _ ↦ ?_)
  apply UInt64.toNat_inj.mp
  simp only [Function.comp_apply, Nat.toUInt64_eq, UInt64.toNat_add, UInt64.toNat_ofNat',
    UInt64.toNat_one]
  omega

theorem find?_eq_firstWith (template : KeccakState) {pos : Nat} (hpos : pos < 25) (mask : UInt64) :
    ∀ (c : Nat) (s : UInt64), s.toNat + c ≤ 2 ^ 64 →
      (((List.range c).map fun i ↦ s + i.toUInt64).find? (noncePasses template pos mask)).map
          UInt64.toNat =
        Transcript.firstWith (Transcript.passes keccakF1600 template pos 3 mask) s.toNat c
  | 0, _, _ => rfl
  | c + 1, s, hs => by
    rw [range_succ_map, Transcript.firstWith]
    by_cases hp : noncePasses template pos mask s
    · rw [List.find?_cons_of_pos hp, ite_eq_left (by rw [← noncePasses_eq template hpos]; exact hp)]
      rfl
    · rw [List.find?_cons_of_neg hp, ite_eq_right (by rw [← noncePasses_eq template hpos]; exact hp)]
      cases c with
      | zero => rfl
      | succ c =>
        have hs1 : (s + 1).toNat = s.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one]; omega
        rw [← hs1]
        exact find?_eq_firstWith template hpos mask (c + 1) (s + 1) (by omega)

/-- **`first_nonce`'s model at `out = 3` is `firstPassing`**, for `at < 25`. -/
theorem firstNonce_eq_firstPassing (template : KeccakState) {pos : Nat} (hpos : pos < 25)
    (start stop mask : UInt64) :
    firstNonce template pos start stop 3 mask = firstPassing template pos start stop mask := by
  apply Option.map_injective (f := UInt64.toNat) fun a b h ↦ UInt64.toNat_inj.mp h
  rw [firstNonce, firstNonceWith_eq _ (by decide) template hpos, firstPassing,
    find?_eq_firstWith template hpos mask _ _
      (by have := stop.toNat_lt; have := start.toNat_lt; omega)]
  rfl

/-! ## The round's linear part on bit-sliced states -/

/-- The lane-wise XOR of `[u64; 8]`, `keccak_gkr::witness::xor`. -/
def xor8 (a b : Vector UInt64 8) : Vector UInt64 8 := Vector.ofFn fun w ↦ a[w] ^^^ b[w]

/-- 1600 positions of `[u64; 8]` read from bytes: position `j` the 8 words from byte `64 j`. -/
def positionsOf (bytes : List UInt8) : Vector (Vector UInt64 8) 1600 :=
  Vector.ofFn fun j ↦ Vector.ofFn fun w ↦ littleEndianLane bytes (8 * j.val + w.val)

/-- Word `w` of position `j` of 1600 positions of `[u64; 8]`, `0` out of range. -/
def wordAt (v : Vector (Vector UInt64 8) 1600) (j w : Nat) : UInt64 :=
  if h : j < 1600 ∧ w < 8 then (v[j]'h.1)[w]'h.2 else 0

theorem wordAt_eq (v : Vector (Vector UInt64 8) 1600) {j w : Nat} (hj : j < 1600) (hw : w < 8) :
    wordAt v j w = v[j][w] := by
  unfold wordAt
  split
  · rfl
  · rename_i h; exact absurd ⟨hj, hw⟩ h

/-- The bytes of 1600 positions of `[u64; 8]`. -/
def positionsBytes' (v : Vector (Vector UInt64 8) 1600) : List UInt8 :=
  (List.range 1600).flatMap fun j ↦ (List.range 8).flatMap fun w ↦ wordBytes (wordAt v j w)

/-- The sum of `2 ^ t` over the `t < m` with `f t`. -/
def bitSum (f : Nat → Bool) (m : Nat) : Nat := ((List.range m).map fun t ↦ if f t then 2 ^ t else 0).sum

theorem bitSum_succ (f : Nat → Bool) (m : Nat) :
    bitSum f (m + 1) = bitSum f m + if f m then 2 ^ m else 0 := by
  rw [bitSum, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, ← bitSum]

theorem bitSum_lt (f : Nat → Bool) : ∀ m, bitSum f m < 2 ^ m
  | 0 => by simp [bitSum]
  | m + 1 => by
    have := bitSum_lt f m
    rw [bitSum_succ, Nat.pow_succ]
    split <;> omega

theorem testBit_bitSum (f : Nat → Bool) : ∀ m t, (bitSum f m).testBit t = (decide (t < m) && f t)
  | 0, t => by simp [bitSum]
  | m + 1, t => by
    have hlt := bitSum_lt f m
    rw [bitSum_succ]
    by_cases hf : f m
    · rw [ite_eq_left hf, Nat.add_comm]
      rcases Nat.lt_trichotomy t m with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, testBit_bitSum f m t]
        simp [h, show t < m + 1 by omega]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hf]
      · have h1 : 2 ^ m + bitSum f m < 2 ^ t :=
          Nat.lt_of_lt_of_le (by rw [Nat.pow_succ]; omega) (Nat.pow_le_pow_right (by omega) h)
        rw [Nat.testBit_lt_two_pow h1]
        simp [show ¬ t < m + 1 by omega]
    · rw [ite_eq_right hf, Nat.add_zero, testBit_bitSum f m t]
      by_cases htm : t = m
      · subst htm; simp [hf]
      · by_cases h : t < m
        · simp [h, show t < m + 1 by omega]
        · simp [h, show ¬ t < m + 1 by omega]

/-- **Bit `t < 64` of `wordOfBits f` is `f t`.** -/
theorem testBit_wordOfBits (f : Nat → Bool) {t : Nat} (ht : t < 64) :
    (wordOfBits f).toNat.testBit t = f t := by
  have hlt := bitSum_lt f 64
  have e : (wordOfBits f).toNat = bitSum f 64 := by
    rw [wordOfBits, ← bitSum, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
  rw [e, testBit_bitSum]
  simp [ht]

open LeanVM.Prover.KeccakGkr in
/-- Bit `j` of state `b < 512` of the positions in `bytes` is bit `b` of position `j`. -/
theorem bitsOf_unslice (bytes : List UInt8) {b : Nat} (hb : b < 512) :
    bitsOf (unslice bytes b) =
      (positionsOf bytes).map fun v ↦ v[b / 64].toNat.testBit (b % 64) := by
  apply Vector.ext
  intro j hj
  rw [bitsOf, Vector.getElem_ofFn, Vector.getElem_map, positionsOf, Vector.getElem_ofFn,
    Vector.getElem_ofFn, bitOf, lane_eq_getElem _ (by omega), unslice, Vector.getElem_ofFn,
    ← BitVec.testBit_toNat, UInt64.toNat_toBitVec, testBit_wordOfBits _ (Nat.mod_lt _ (by decide)),
    slicedBit, show 64 * (j / 64) + j % 64 = j by omega]

/-- Bit `t` of word `w` of position `j` of `linear` on the positions in `bytes`. -/
theorem linear_testBit (bytes : List UInt8) (out : Vector (Vector UInt64 8) 1600) {j w t : Nat}
    (hj : j < 1600) (hw : w < 8) (ht : t < 64) :
    (linear xor8 (positionsOf bytes) out)[j][w].toNat.testBit t =
      LeanVM.Prover.KeccakGkr.bitOf (Keccak.linear (unslice bytes (64 * w + t))) j := by
  have hb : 64 * w + t < 512 := by omega
  have hmap := congrArg (fun v : Vector Bool 1600 ↦ v[j]) (linear_map xor8 (· ^^ ·)
    (fun v : Vector UInt64 8 ↦ v[w].toNat.testBit t)
    (fun x y ↦ by simp [xor8, UInt64.toNat_xor, Nat.testBit_xor]) (positionsOf bytes) out)
  simp only [Vector.getElem_map] at hmap
  have hbits : bitsOf (unslice bytes (64 * w + t)) =
      (positionsOf bytes).map fun v ↦ v[w].toNat.testBit t := by
    rw [bitsOf_unslice bytes hb]
    have hq : (64 * w + t) / 64 = w := by omega
    have hr : (64 * w + t) % 64 = t := by omega
    simp only [hq, hr]
  rw [hmap, ← hbits, linear_bits, bitsOf, Vector.getElem_ofFn]

/-- Word `w` of position `j` of `linear`, as `positionsBytes'` reads it. -/
theorem linear_word (bytes : List UInt8) (out : Vector (Vector UInt64 8) 1600) {j w : Nat}
    (hj : j < 1600) (hw : w < 8) :
    wordAt (linear xor8 (positionsOf bytes) out) j w =
      wordOfBits fun t ↦ LeanVM.Prover.KeccakGkr.bitOf (Keccak.linear (unslice bytes (64 * w + t))) j := by
  rw [wordAt_eq _ hj hw]
  exact eq_of_testBit fun t ht ↦ by rw [testBit_wordOfBits _ ht, linear_testBit bytes out hj hw ht]

/-- **`positions::linear`'s model on `[u64; 8]` is `linearSliced`**, whatever `out` held. -/
theorem linearSliced_eq (bytes : List UInt8) (out : Vector (Vector UInt64 8) 1600) :
    positionsBytes' (linear xor8 (positionsOf bytes) out) = linearSliced bytes := by
  rw [positionsBytes', linearSliced, slice, List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun j hj ↦ ?_)
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun w hw ↦ ?_)
  rw [linear_word bytes out (List.mem_range.mp hj) (List.mem_range.mp hw)]

end ProverAsm.Model.Keccak.Contract

end
