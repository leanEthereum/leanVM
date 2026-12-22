module

public import ProverAsm.Model.Keccak.Lanes
public import ProverAsm.Model.Keccak.Sponge.Bytes
public import ProverAsm.Model.Merkle.Builder

/-!
# Keccak-256 on one input, as the Rust hashes

`keccak256` (`crates/keccak256/src/lib.rs`) on the `x86v3clmul` tier, which has no AVX-512:
`keccak_f` is `lanes::permute::<u64>` (`keccakF`, the Keccak lanes model's `permute` on scalars).
The sponge holds the state as 25 words. `hash_from_state(data, state)` cuts `data` into its whole
blocks of `RATE` bytes and a tail (`as_chunks`), absorbs each block read as 17 little-endian words
(`block_of`, `blockOf`) by XORing it into the rate and permuting (`absorb`), then the tail padded
(`final_block`, `finalBlock`: the tail, `PAD_FIRST` after it, `PAD_LAST` in the rate's last byte),
and writes the first four lanes' bytes (`digest_of`, `digestOf`). `hash` starts from the zero
state, `hash_pair` hashes two digests' bytes, and `zero_prefix_state` is the Merkle leaf model's
`zeroPrefix` over `keccak_f`.

The model is over any permutation `π` where that costs nothing. The proofs:

- `keccakF_eq`: `keccak_f` is `keccakF1600`;
- `hashFromState_eq`: `hash_from_state` writes the bytes of the Merkle leaf model's
  `hashFromState`, the specification's sponge (`absorbWith`) from `state`;
- `hash_eq`: `hash` writes the bytes of the specification's `keccak256`, and `hashPair_eq`
  `hash_pair` of two digests' bytes those of the Merkle model's `hashPair`.

`Hasher` (`update`, `finalize`), `shake256` and the signature schemes' functions are not modeled:
the prover does not call them.
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Sponge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- `keccak_f`: without AVX-512, `lanes::permute::<u64>`. -/
def keccakF (a : KeccakState) : KeccakState := permute u64Ops a

/-- **`keccak_f` is `keccakF1600`.** -/
theorem keccakF_eq : keccakF = keccakF1600 := funext permute_u64

/-- `u64::from_le_bytes` of the eight bytes of `bytes` from `off`. -/
def fromLeBytes (bytes : List UInt8) (off : Nat) : UInt64 := laneOf fun k ↦ bytes.getD (off + k) 0

/-- `block_of`: the block of `bytes` at `off` as its 17 little-endian words. -/
def blockOf (bytes : List UInt8) (off : Nat) : Vector UInt64 17 :=
  Vector.ofFn fun i ↦ fromLeBytes bytes (off + 8 * i.val)

/-- `final_block(tail, first)`'s bytes: `RATE` zeros, the tail copied over them, `first` XORed
right after it and `PAD_LAST` into the last byte. -/
def finalBytes (tail : List UInt8) (first : UInt8) : List UInt8 :=
  ((tail ++ List.replicate (rate - tail.length) 0).modify tail.length (· ^^^ first)).modify (rate - 1)
    (· ^^^ padLast)

/-- `final_block(tail, first)`: the padded last block as words. -/
def finalBlock (tail : List UInt8) (first : UInt8) : Vector UInt64 17 :=
  blockOf (finalBytes tail first) 0

/-- The block XORed into the rate, the first 17 lanes. -/
def xorRate (state : KeccakState) (block : Vector UInt64 17) : KeccakState :=
  Vector.ofFn fun i ↦ if h : i.val < 17 then state[i] ^^^ block[i.val] else state[i]

/-- `digest_of`: the bytes of the first four lanes. -/
def digestOf (state : KeccakState) : List UInt8 :=
  [state[0], state[1], state[2], state[3]].flatMap wordBytes

section Perm

variable (π : KeccakState → KeccakState)

/-- `absorb`: the block XORed into the rate, then the permutation. -/
def absorb (state : KeccakState) (block : Vector UInt64 17) : KeccakState := π (xorRate state block)

/-- `for block in blocks { absorb(&mut state, &block_of(block)) }` over the first `n` whole blocks of
`data`. -/
def absorbBlocks (data : List UInt8) (n : Nat) (state : KeccakState) : KeccakState :=
  (List.range n).foldl (fun s b ↦ absorb π s (blockOf data (b * rate))) state

/-- `hash_from_state(data, state)`: the whole blocks, the padded tail, the digest's bytes. -/
def hashFromState (data : List UInt8) (state : KeccakState) : List UInt8 :=
  let blocks := data.length / rate
  digestOf (absorb π (absorbBlocks π data blocks state)
    (finalBlock (data.drop (blocks * rate)) padFirst))

end Perm

/-- `hash(data)`: from the zero state. -/
def hash (data : List UInt8) : List UInt8 := hashFromState keccakF data (Vector.replicate 25 0)

/-- `hash_pair(left, right)`: the hash of the two digests' bytes. -/
def hashPair (left right : List UInt8) : List UInt8 := hash (left ++ right)

/-- `zero_prefix_state(n)`: the Merkle leaf model's `zeroPrefix` over `keccak_f`. -/
def zeroPrefixState (n : Nat) : KeccakState := Merkle.zeroPrefix keccakF n

/-! ## The sponge is the specification's -/

theorem fromLeBytes_eq (bytes : List UInt8) (off i : Nat) :
    fromLeBytes bytes (off + 8 * i) = littleEndianLane (bytes.drop off) i := by
  rw [fromLeBytes, littleEndianLane_eq]
  exact laneOf_congr fun k _ ↦ by rw [getD_drop, Nat.add_assoc]

/-- Lane `j` of `final_block(tail, PAD_FIRST)` is the specification's padded block's. -/
theorem finalBlock_getElem (tail : List UInt8) {j : Nat} (hj : j < 17) :
    (finalBlock tail padFirst)[j] = littleEndianLane (padBlock tail) j := by
  rw [finalBlock, blockOf, Vector.getElem_ofFn, fromLeBytes_eq, List.drop_zero]
  rfl

theorem xorRate_blockOf (s : KeccakState) (block : List UInt8) :
    xorRate s (blockOf block 0) = Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i := by
  apply Vector.ext
  intro i hi
  simp only [xorRate, blockOf, Vector.getElem_ofFn, lane_eq _ _ hi]
  split
  · rw [← List.drop_zero (l := block), ← fromLeBytes_eq, List.drop_zero]
    rfl
  · rfl

variable (π : KeccakState → KeccakState)

/-- `absorb` of a block read from offset `0` is the specification's `absorbBlockWith`. -/
theorem absorb_blockOf (s : KeccakState) (block : List UInt8) :
    absorb π s (blockOf block 0) = Id.run (absorbBlockWith (m := Id) π s block) := by
  rw [absorb, xorRate_blockOf]
  rfl

/-- A whole block's words read only its `RATE` bytes. -/
theorem blockOf_take (data : List UInt8) : blockOf data 0 = blockOf (data.take rate) 0 := by
  apply Vector.ext
  intro i hi
  simp only [blockOf, Vector.getElem_ofFn, fromLeBytes]
  exact laneOf_congr fun k hk ↦ by
    rw [getD_take, ite_eq_left (by simp only [rate]; omega)]

theorem blockOf_drop (data : List UInt8) (n off : Nat) :
    blockOf data (off + n) = blockOf (data.drop n) off := by
  apply Vector.ext
  intro i hi
  simp only [blockOf, Vector.getElem_ofFn, fromLeBytes]
  exact laneOf_congr fun k _ ↦ by rw [getD_drop]; congr 1; omega

theorem absorbBlocks_succ (data : List UInt8) (n : Nat) (s : KeccakState) :
    absorbBlocks π data (n + 1) s = absorbBlocks π (data.drop rate) n (absorb π s (blockOf data 0)) := by
  rw [absorbBlocks, absorbBlocks, List.range_succ_eq_map, List.foldl_cons, List.foldl_map,
    Nat.zero_mul]
  simp only [Nat.succ_mul, blockOf_drop]

/-- **The blocks and the padded tail absorbed are the specification's `absorbWith`.** -/
theorem absorb_final_eq (n : Nat) :
    ∀ (s : KeccakState) (data : List UInt8),
      absorb π (absorbBlocks π data n s) (finalBlock (data.drop (n * rate)) padFirst) =
        Id.run (absorbWith (m := Id) π n s data) := by
  induction n with
  | zero =>
    intro s data
    rw [absorbBlocks, List.range_zero, List.foldl_nil, Nat.zero_mul, List.drop_zero, finalBlock]
    exact absorb_blockOf π s (padBlock data)
  | succ n ih =>
    intro s data
    rw [absorbBlocks_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ih, blockOf_take,
      absorb_blockOf]
    rfl

theorem digestOf_eq (s : KeccakState) :
    digestOf s = digestBytes #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3] := by
  simp only [digestOf, digestBytes, lane_eq _ _ (by decide : 0 < 25), lane_eq _ _ (by decide : 1 < 25),
    lane_eq _ _ (by decide : 2 < 25), lane_eq _ _ (by decide : 3 < 25)]
  rfl

/-- **`hash_from_state` writes the bytes of the Merkle leaf model's `hashFromState`**, the
specification's sponge from `state`. -/
theorem hashFromState_eq (data : List UInt8) (state : KeccakState) :
    hashFromState π data state = digestBytes (Merkle.hashFromState π state data) := by
  rw [hashFromState, absorb_final_eq, digestOf_eq]
  rfl

/-- **`hash` writes the bytes of the specification's `keccak256`.** -/
theorem hash_eq (data : List UInt8) : hash data = digestBytes (keccak256 data) := by
  rw [hash, hashFromState_eq, keccakF_eq]
  rfl

/-- **`hash_pair` of two digests' bytes writes the bytes of the Merkle model's `hashPair`.** -/
theorem hashPair_eq (l r : Digest256) :
    hashPair (digestBytes l) (digestBytes r) = digestBytes (Merkle.hashPair keccakF1600 l r) := by
  rw [hashPair, hash_eq]
  rfl

/-- `zero_prefix_state` is `zeroPrefix` over `keccakF1600`. -/
theorem zeroPrefixState_eq (n : Nat) : zeroPrefixState n = Merkle.zeroPrefix keccakF1600 n := by
  rw [zeroPrefixState, keccakF_eq]

end ProverAsm.Model.Keccak.Sponge

end
