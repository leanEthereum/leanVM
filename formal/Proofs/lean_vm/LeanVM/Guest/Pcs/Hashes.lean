/-
  LeanVM.Guest.Pcs.Hashes

  leanPCS's hashes beside its tree's, over Keccak-f[1600]: the 40-byte tagged hash, whose two
  Keccak-256 hashes share every block but the last, the out-of-domain point and the seed.
-/

module

public import LeanVM.Guest.Pcs.ShakeChain
public import LeanVM.Protocol.Pcs.Claim
import LeanVM.Protocol.KeccakHash

/-!
# The tagged hash of a claim and of a statement

`h40With` hashes the tag padded to `32` bytes, the data and a counter byte `0`, then the same with
the counter `1`, and keeps `40` bytes. Over Keccak-f[1600] (`h40`), where the counter byte is not
the last of a block, the two hashes absorb the same whole blocks (`h40Shared`) and differ in the
last block alone, which holds what is left of the data (`h40Rest`), the counter and the padding.

* **`keccak256_counter`**, `h40_eq_shared`: each hash is one block absorbed into the shared state;
* `h40_words`: the `40` bytes are five words, four lanes of the first state and one of the second;
* `counter_ne_claimBytes`, `counter_ne_hashes`: the counter byte is not the last of a block, for a
  claim's bytes and for any number of `40`-byte hashes;
* `keccak256_tag_words`, **`keccak256_tag_words_shared`**: for data of whole words, as a
  statement's hashes are, each hash by lanes, its last block apart (`counterPadLanes`);
  `tag32_statement`, `tag32_claim`: the two padded tags as four words;
* `statementWith_keccakF1600`: the statement of a list of claims is `h40` of their `h40`s;
* `oodPointWith_keccakF1600`, `claimSeedWith_keccakF1600`: an opening's out-of-domain point, one
  Keccak-256 hash a coordinate, and its seed, Keccak-f[1600] of the stock seed input from the
  SHAKE256-320 hash of the claim's bytes.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Guest.Value.Keccak

/-- A tag then zeros to `32` bytes. -/
def tag32 (tag : Bytes) : Bytes := tag ++ List.replicate (32 - tag.length) 0

theorem length_tag32 {tag : Bytes} (h : tag.length ≤ 32) : (tag32 tag).length = 32 := by
  simp only [tag32, List.length_append, List.length_replicate]
  omega

/-- **The `40`-byte hash with a tag** over Keccak-f[1600]. -/
def h40 (tag x : Bytes) : Bytes := h40With (M := Id) keccakF1600 tag x

theorem h40_eq (tag x : Bytes) :
    h40 tag x = KeccakHash.digestBytes (keccak256 (tag32 tag ++ x ++ [0])) ++
      (KeccakHash.digestBytes (keccak256 (tag32 tag ++ x ++ [1]))).take 8 := rfl

/-! ## The two hashes share every block but the last -/

/-- The whole blocks of the tag and the data. -/
def h40Blocks (x : Bytes) : ℕ := (32 + x.length) / rate

/-- The state both hashes reach: the whole blocks of the tag and the data, absorbed. -/
def h40Shared (tag x : Bytes) : KeccakState :=
  absorbChunks (h40Blocks x) zeroState (tag32 tag ++ x)

/-- What is left of the tag and the data past their whole blocks: the start of the last block. -/
def h40Rest (tag x : Bytes) : Bytes := (tag32 tag ++ x).drop (rate * h40Blocks x)

/-- One block absorbed. -/
theorem absorbChunks_one (state : KeccakState) (bytes : Bytes) :
    absorbChunks 1 state bytes = absorbBlock state bytes :=
  absorbBlock_take state bytes

/-- **Keccak-256 of the tag, the data and a counter byte is one block absorbed into the shared
state**, where the counter byte is not the last of a block: the block is what is left of the data,
the counter and the padding. -/
theorem keccak256_counter (tag x : Bytes) (c : UInt8) (htag : tag.length ≤ 32)
    (hx : (33 + x.length) % rate ≠ 0) :
    keccak256 (tag32 tag ++ x ++ [c]) =
      digestOf (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [c]))) := by
  have hlen : (tag32 tag ++ x).length = 32 + x.length := by
    rw [List.length_append, length_tag32 htag]
  have hq : rate * h40Blocks x ≤ (tag32 tag ++ x).length := by
    rw [hlen]
    exact Nat.mul_div_le _ _
  have hrest : (h40Rest tag x ++ [c]).length < rate := by
    rw [List.length_append, h40Rest, List.length_drop, hlen, h40Blocks, List.length_singleton]
    simp only [rate] at hx ⊢
    omega
  have hpre : ((tag32 tag ++ x).take (rate * h40Blocks x)).length = rate * h40Blocks x := by
    rw [List.length_take, min_eq_left hq]
  have hsplit : tag32 tag ++ x ++ [c] =
      (tag32 tag ++ x).take (rate * h40Blocks x) ++ (h40Rest tag x ++ [c]) := by
    rw [h40Rest, ← List.append_assoc, List.take_append_drop]
  rw [hsplit, keccak256_append _ _ _ hpre, Nat.div_eq_of_lt hrest, absorbChunks_take, padBytes,
    Nat.div_eq_of_lt hrest]
  simp only [Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append, Nat.zero_add]
  rw [absorbChunks_one]
  rfl

/-- **The tagged hash, its two last blocks apart.** -/
theorem h40_eq_shared (tag x : Bytes) (htag : tag.length ≤ 32) (hx : (33 + x.length) % rate ≠ 0) :
    h40 tag x =
      KeccakHash.digestBytes
          (digestOf (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [0])))) ++
        (KeccakHash.digestBytes
          (digestOf (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [1]))))).take 8 := by
  rw [h40_eq, keccak256_counter tag x 0 htag hx, keccak256_counter tag x 1 htag hx]

/-- A Keccak-256 digest's bytes are its state's first four lanes'. -/
theorem digestBytes_digestOf (state : KeccakState) :
    KeccakHash.digestBytes (digestOf state) =
      [Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2,
        Keccak.lane state 3].flatMap wordBytes := rfl

/-- The first eight bytes of words' bytes are the first word's. -/
theorem take_flatMap_wordBytes (w : UInt64) (ws : List UInt64) :
    ((w :: ws).flatMap wordBytes).take 8 = wordBytes w := by
  rw [List.flatMap_cons, List.take_left' (wordBytes_length w)]

/-- The five words of a tagged hash: lanes `0` to `3` of the state after the last block with the
counter `0`, and lane `0` of the state after the last block with the counter `1`. -/
def h40Words (tag x : Bytes) : List UInt64 :=
  [Keccak.lane (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [0]))) 0,
    Keccak.lane (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [0]))) 1,
    Keccak.lane (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [0]))) 2,
    Keccak.lane (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [0]))) 3,
    Keccak.lane (absorbBlock (h40Shared tag x) (padBlock (h40Rest tag x ++ [1]))) 0]

/-- **A tagged hash is the bytes of its five words.** -/
theorem h40_words (tag x : Bytes) (htag : tag.length ≤ 32) (hx : (33 + x.length) % rate ≠ 0) :
    h40 tag x = (h40Words tag x).flatMap wordBytes := by
  rw [h40_eq_shared tag x htag hx, digestBytes_digestOf, digestBytes_digestOf,
      take_flatMap_wordBytes,
    h40Words]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The counter byte after a claim's bytes is not the last of a block. -/
theorem counter_ne_claimBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    (33 + (claimBytes shape commitment claim).length) % rate ≠ 0 := by
  rw [claimBytes_length]
  simp only [rate]
  omega

/-- The counter byte after any number of `40`-byte hashes is not the last of a block. -/
theorem counter_ne_hashes (hashes : List Bytes) (h : ∀ x ∈ hashes, x.length = 40) :
    (33 + hashes.flatten.length) % rate ≠ 0 := by
  have hl : hashes.flatten.length = 40 * hashes.length := by
    induction hashes with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatten_cons, List.length_append, h x List.mem_cons_self,
        ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy), List.length_cons]
      omega
  rw [hl]
  simp only [rate]
  omega

/-! ## A tag and data of whole words, by lanes -/

/-- Keccak-256 over Keccak-f[1600] in `Id` is the deployed Keccak-256. -/
theorem keccak256With_keccakF1600 : keccak256With (m := Id) keccakF1600 = keccak256 := rfl

/-- **Keccak-256 of a tag, whole words and a counter `0` or `1`, by lanes**, the padded tag the
bytes of the words `tagWords`: those words, the data's, then `counterPadLanes`, absorbed seventeen
at a time from the zero state. -/
theorem keccak256_tag_words (tag : Bytes) (tagWords words : List UInt64)
    (ht : tag32 tag = tagWords.flatMap wordBytes) (c : UInt8) (hc : c = 0 ∨ c = 1) :
    keccak256 (tag32 tag ++ words.flatMap wordBytes ++ [c]) =
      digestOf (absorbLanesWith (m := Id) keccakF1600 ((tagWords ++ words).length / 17 + 1)
        zeroState
        (tagWords ++ words ++ counterPadLanes ((tagWords ++ words).length % 17) c.toUInt64)) := by
  rw [ht, ← List.flatMap_append, ← keccak256With_keccakF1600,
    keccak256With_words_counter (m := Id) keccakF1600 _ c hc]
  rfl

/-- **The two hashes of whole words share every block but the last, by lanes**: each is one block,
what is left of the words then `counterPadLanes`, absorbed into the state after the whole blocks
of the tag's and the data's words. -/
theorem keccak256_tag_words_shared (tag : Bytes) (tagWords words : List UInt64)
    (ht : tag32 tag = tagWords.flatMap wordBytes) (c : UInt8) (hc : c = 0 ∨ c = 1) :
    keccak256 (tag32 tag ++ words.flatMap wordBytes ++ [c]) =
      digestOf (absorbLanesBlockWith (m := Id) keccakF1600
        (absorbLanesWith (m := Id) keccakF1600 ((tagWords ++ words).length / 17) zeroState
          (tagWords ++ words))
        ((tagWords ++ words).drop (17 * ((tagWords ++ words).length / 17)) ++
          counterPadLanes ((tagWords ++ words).length % 17) c.toUInt64)) := by
  have hq : 17 * ((tagWords ++ words).length / 17) ≤ (tagWords ++ words).length :=
    Nat.mul_div_le _ _
  rw [keccak256_tag_words tag tagWords words ht c hc, absorbLanesWith_succ_last,
    absorbLanesWith_append_of_le _ _ _ _ _ hq, List.drop_append_of_le_length hq]
  rfl

/-- The padded tag of a statement, as four words. -/
theorem tag32_statement :
    tag32 "leanPCS-statement".toUTF8.toList =
      [0x2d5343506e61656c, 0x6e656d6574617473, 0x74, 0].flatMap wordBytes := by decide +kernel

/-- The padded tag of a claim, as four words. -/
theorem tag32_claim :
    tag32 "leanPCS-claim".toUTF8.toList =
      [0x2d5343506e61656c, 0x6d69616c63, 0, 0].flatMap wordBytes := by decide +kernel

/-! ## The statement of a list of claims -/

private theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id f l]; rfl

/-- **The statement of a list of claims over Keccak-f[1600]** is the tagged hash of the claims'
tagged hashes. -/
theorem statementWith_keccakF1600 (claims : List Bytes) (h1 : 1 ≤ claims.length)
    (h16 : claims.length ≤ maxClaimsPerStatement) :
    statementWith (M := Id) keccakF1600 claims =
      some (h40 "leanPCS-statement".toUTF8.toList
        (claims.map (h40 "leanPCS-claim".toUTF8.toList)).flatten) := by
  rw [statementWith, ite_eq_left ⟨h1, h16⟩, mapM_id]
  rfl

/-! ## The out-of-domain point and the seed of an opening -/

/-- The out-of-domain point of a root over a permutation in `Id`: a coordinate the element of the
last `24` bytes of one Keccak-256 hash. -/
theorem oodPointWith_id (F : KeccakState → Id KeccakState) (shape : Shape) (root : Digest320) :
    oodPointWith (M := Id) F shape root =
      (List.range shape.n).map fun b ↦
        elementOfBytes ((KeccakHash.digestBytes (keccak256With (m := Id) F
          ("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++
            [b.toUInt8]))).drop (32 - 24)) := by
  rw [oodPointWith, mapM_id]
  rfl

/-- **The out-of-domain point of a root over Keccak-f[1600]**: coordinate `b` the element of the
last `24` bytes of one Keccak-256 hash. -/
theorem oodPointWith_keccakF1600 (shape : Shape) (root : Digest320) :
    oodPointWith (M := Id) keccakF1600 shape root =
      (List.range shape.n).map fun b ↦
        elementOfBytes ((KeccakHash.digestBytes (keccak256 ("leanPCS-ood".toUTF8.toList ++
          [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++ [b.toUInt8]))).drop
            (32 - 24)) := by
  rw [oodPointWith_id, keccak256With_keccakF1600]

/-- The seed of an opening over a permutation in `Id`: the permutation of the stock seed input from
the five words of the SHAKE256-320 hash of the claim's bytes. -/
theorem claimSeedWith_id (F : KeccakState → Id KeccakState) (shape : Shape)
    (commitment : Commitment) (claim : PcsClaim shape.n) :
    claimSeedWith (M := Id) F shape commitment claim =
      F (Compile.seedInput
        #v[(Id.run (shake256_320With (M := Id) F (claimBytes shape commitment claim)))[0],
          (Id.run (shake256_320With (M := Id) F (claimBytes shape commitment claim)))[1],
          (Id.run (shake256_320With (M := Id) F (claimBytes shape commitment claim)))[2],
          (Id.run (shake256_320With (M := Id) F (claimBytes shape commitment claim)))[3]]
        #v[(Id.run (shake256_320With (M := Id) F (claimBytes shape commitment claim)))[4],
            0, 0, 0]) := rfl

/-- **The seed of an opening over Keccak-f[1600]**: the permutation of the stock seed input from
the five words of the SHAKE256-320 hash of the claim's bytes. -/
theorem claimSeedWith_keccakF1600 (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    claimSeedWith (M := Id) keccakF1600 shape commitment claim =
      keccakF1600 (Compile.seedInput
        #v[(shake256_320 (claimBytes shape commitment claim))[0],
          (shake256_320 (claimBytes shape commitment claim))[1],
          (shake256_320 (claimBytes shape commitment claim))[2],
          (shake256_320 (claimBytes shape commitment claim))[3]]
        #v[(shake256_320 (claimBytes shape commitment claim))[4], 0, 0, 0]) :=
  claimSeedWith_id keccakF1600 shape commitment claim

end LeanPcs

end
