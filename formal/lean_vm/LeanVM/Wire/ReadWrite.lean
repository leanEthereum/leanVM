/-
  LeanVM.Wire.ReadWrite

  The wire encoding's readers and writers are inverse: each reader (`readU32`, `readWords`, …,
  `LeanVM.Wire.Encoding`) reads back what its writer (`Prover.u32Bytes`, `K.toBytes`, …)
  wrote, and reads nothing else.
-/

module

public import LeanVM.Wire.Encoding
import LeanVM.Protocol.KeccakHash
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open EthLib.Cryptography.Hash.Keccak (Lanes4 toLEBytes)
open LeanVM.Protocol.KeccakHash (kBytes_length)

/-!
# Readers and writers of the wire encoding

Each reader of `Proof.fromBytes` reads back its writer's bytes and the rest untouched
(`readU32_u32Bytes`, `readWords_toBytes`, `readRows_toBytes`, …), and,
conversely, what a reader accepts is its writer's bytes of what it returns
(`readU32_eq_some_iff`, `readWords_eq_some_iff`, …: the one encoding of each field). The stream
travels as its elements' limbs, regrouped in twos as `readProof` does (`streamOfWords`).

The base facts are about one word, `Verifier.kOfBytes` of a word's bytes is the word
(`Verifier.kOfBytes_kBytes_append`), and the bytes of the word of eight bytes are those bytes
(`Verifier.kBytes_kOfBytes`); here they are lifted to runs of words (`words_flatMap_kBytes`,
`flatMap_kBytes_words`).

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

public section

/-! ## Runs of words -/

/-- The words of words' bytes are the words, whatever follows. -/
theorem words_flatMap_kBytes (rest : List UInt8) :
    ∀ ws : List K, (List.range ws.length).map
      (fun i ↦ Verifier.kOfBytes ((ws.flatMap K.toBytes ++ rest).drop (8 * i))) = ws
  | [] => rfl
  | w :: ws => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.flatMap_cons, List.append_assoc, Nat.mul_zero, List.drop_zero,
      Verifier.kOfBytes_kBytes_append]
    congr 1
    conv_rhs => rw [← words_flatMap_kBytes rest ws]
    refine List.map_congr_left fun i _ ↦ ?_
    rw [Function.comp_apply, show 8 * i.succ = 8 + 8 * i by rw [Nat.succ_eq_add_one]; ring,
      ← List.drop_drop, List.drop_left' (kBytes_length w)]

/-- Bytes of length `8 c` are the bytes of their `c` words. -/
theorem flatMap_kBytes_words :
    ∀ (c : ℕ) {bs : List UInt8}, bs.length = 8 * c →
      ((List.range c).map fun i ↦ Verifier.kOfBytes (bs.drop (8 * i))).flatMap K.toBytes = bs
  | 0, bs, h => by simp_all
  | c + 1, bs, h => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons, Nat.mul_zero,
      List.drop_zero, Verifier.kBytes_kOfBytes (by omega)]
    have hmap : (List.range c).map ((fun i ↦ Verifier.kOfBytes (bs.drop (8 * i))) ∘ Nat.succ) =
        (List.range c).map (fun i ↦ Verifier.kOfBytes ((bs.drop 8).drop (8 * i))) := by
      refine List.map_congr_left fun i _ ↦ ?_
      rw [Function.comp_apply, List.drop_drop,
        show 8 * i.succ = 8 + 8 * i by rw [Nat.succ_eq_add_one]; ring]
    rw [hmap, flatMap_kBytes_words c (by simp; omega), List.take_append_drop]

/-! ## `readBytes` -/

/-- **What `readBytes` accepts:** its length's bytes, then the rest. -/
theorem readBytes_eq_some_iff {length : ℕ} {input head rest : List UInt8} :
    readBytes length input = some (head, rest) ↔ head.length = length ∧ input = head ++ rest := by
  unfold readBytes
  split
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by simp; omega, (List.take_append_drop _ _).symm⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · simp only [reduceCtorEq, false_iff, not_and]
    rintro rfl rfl
    simp_all

/-- `readBytes` reads back the bytes in front. -/
theorem readBytes_append (l rest : List UInt8) : readBytes l.length (l ++ rest) = some (l, rest) :=
  readBytes_eq_some_iff.mpr ⟨rfl, rfl⟩

/-! ## `readU32` -/

@[simp] theorem length_u32Bytes (n : ℕ) : (Prover.u32Bytes n).length = 4 := by
  simp [Prover.u32Bytes]

private theorem toNat_laneOfBytes_four (b0 b1 b2 b3 : UInt8) :
    (Verifier.laneOfBytes [b0, b1, b2, b3]).toNat =
      b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  simp only [Verifier.laneOfBytes, List.range_succ, List.range_zero, List.nil_append,
    List.foldr_append, List.foldr_cons, List.foldr_nil, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some,
    Option.getD_none]
  norm_num
  omega

/-- **What `readU32` accepts:** the four bytes of a number below `2 ^ 32`, then the rest. -/
theorem readU32_eq_some_iff {input rest : List UInt8} {n : ℕ} :
    readU32 input = some (n, rest) ↔ n < 2 ^ 32 ∧ input = Prover.u32Bytes n ++ rest := by
  unfold readU32
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨head, rest'⟩, hread, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hlen, rfl⟩ := readBytes_eq_some_iff.mp hread
    match head, hlen with
    | [b0, b1, b2, b3], _ =>
      rw [toNat_laneOfBytes_four]
      have h0 := b0.toNat_lt
      have h1 := b1.toNat_lt
      have h2 := b2.toNat_lt
      have h3 := b3.toNat_lt
      refine ⟨by omega, ?_⟩
      simp only [Prover.u32Bytes, List.range_succ, List.range_zero, List.nil_append,
        List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
        and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
        simp only [UInt8.toNat_ofNat'] <;> norm_num <;> omega
  · rintro ⟨hn, rfl⟩
    refine ⟨(Prover.u32Bytes n, rest), by rw [← length_u32Bytes n, readBytes_append], ?_⟩
    simp only [Prod.mk.injEq, and_true]
    simp only [Prover.u32Bytes, List.range_succ, List.range_zero, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append, toNat_laneOfBytes_four,
      UInt8.toNat_ofNat']
    norm_num
    omega

/-- `readU32` reads back a number below `2 ^ 32`. -/
theorem readU32_u32Bytes {n : ℕ} (hn : n < 2 ^ 32) (rest : List UInt8) :
    readU32 (Prover.u32Bytes n ++ rest) = some (n, rest) :=
  readU32_eq_some_iff.mpr ⟨hn, rfl⟩

/-! ## Lists of fields -/

/-- `count` fields in order, each read by `read`: the shape of `readU32s`, `readDigests` and
`readRows`. -/
def readList {α : Type} (read : List UInt8 → Option (α × List UInt8)) :
    ℕ → List UInt8 → Option (List α × List UInt8)
  | 0, input => some ([], input)
  | count + 1, input => do
    let (value, input) ← read input
    let (values, input) ← readList read count input
    some (value :: values, input)

/-- **What `readList` accepts**, from what its reader accepts: `count` fields' encodings in order,
then the rest. -/
theorem readList_eq_some_iff {α : Type} {read : List UInt8 → Option (α × List UInt8)}
    (encode : α → List UInt8) (valid : α → Prop)
    (hread : ∀ {input value rest}, read input = some (value, rest) ↔
      valid value ∧ input = encode value ++ rest) :
    ∀ {count : ℕ} {input : List UInt8} {values : List α} {rest : List UInt8},
      readList read count input = some (values, rest) ↔
        values.length = count ∧ (∀ v ∈ values, valid v) ∧ input = values.flatMap encode ++ rest
  | 0, input, values, rest => by
    simp only [readList, Option.some.injEq, Prod.mk.injEq, List.length_eq_zero_iff]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨rfl, -, rfl⟩
      simp
  | count + 1, input, values, rest => by
    simp only [readList, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists]
    constructor
    · rintro ⟨value, input', hv, values', rest', hvs, heq⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨hvalid, rfl⟩ := hread.mp hv
      obtain ⟨hlen, hall, rfl⟩ := (readList_eq_some_iff encode valid hread).mp hvs
      refine ⟨by simp [hlen], ?_, by simp⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hvalid
      · exact hall v hv
    · rintro ⟨hlen, hall, rfl⟩
      match values, hlen with
      | value :: values', hlen =>
        refine ⟨value, values'.flatMap encode ++ rest,
          hread.mpr ⟨hall value List.mem_cons_self, by simp⟩, values', rest,
          (readList_eq_some_iff encode valid hread).mpr
            ⟨by simpa using hlen, fun v hv ↦ hall v (List.mem_cons_of_mem _ hv), rfl⟩, rfl⟩

theorem readU32s_eq_readList : readU32s = readList readU32 := by
  funext count input
  induction count generalizing input with
  | zero => rfl
  | succ count ih => simp only [readU32s, readList, ih]

/-- **What `readU32s` accepts:** `count` numbers below `2 ^ 32`, then the rest. -/
theorem readU32s_eq_some_iff {count : ℕ} {input rest : List UInt8} {values : List ℕ} :
    readU32s count input = some (values, rest) ↔ values.length = count ∧
      (∀ n ∈ values, n < 2 ^ 32) ∧ input = values.flatMap Prover.u32Bytes ++ rest := by
  rw [readU32s_eq_readList]
  exact readList_eq_some_iff Prover.u32Bytes (· < 2 ^ 32) readU32_eq_some_iff

/-- `readU32s` reads back numbers below `2 ^ 32`. -/
theorem readU32s_u32Bytes {ns : List ℕ} (hns : ∀ n ∈ ns, n < 2 ^ 32) (rest : List UInt8) :
    readU32s ns.length (ns.flatMap Prover.u32Bytes ++ rest) = some (ns, rest) :=
  readU32s_eq_some_iff.mpr ⟨rfl, hns, rfl⟩

/-! ## `readWords` -/

@[simp] theorem length_flatMap_kBytes (ws : List K) :
    (ws.flatMap K.toBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
      kBytes_length]; ring

/-- **What `readWords` accepts:** `count` words' bytes, then the rest. -/
theorem readWords_eq_some_iff {count : ℕ} {input rest : List UInt8} {ws : List K} :
    readWords count input = some (ws, rest) ↔
      ws.length = count ∧ input = ws.flatMap K.toBytes ++ rest := by
  unfold readWords
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨head, rest'⟩, hread, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hlen, rfl⟩ := readBytes_eq_some_iff.mp hread
    refine ⟨by simp, ?_⟩
    congr 1
    exact (flatMap_kBytes_words count hlen).symm
  · rintro ⟨rfl, rfl⟩
    refine ⟨(ws.flatMap K.toBytes, rest), ?_, ?_⟩
    · rw [show 8 * ws.length = (ws.flatMap K.toBytes).length by
        rw [length_flatMap_kBytes], readBytes_append]
    · simp only [Prod.mk.injEq, and_true]
      simpa using words_flatMap_kBytes [] ws

/-- `readWords` reads back words. -/
theorem readWords_toBytes (ws : List K) (rest : List UInt8) :
    readWords ws.length (ws.flatMap K.toBytes ++ rest) = some (ws, rest) :=
  readWords_eq_some_iff.mpr ⟨rfl, rfl⟩

/-! ## Digests -/

/-- A digest's 32 bytes are its four lanes' bytes, as `K` words. -/
theorem digestBytes_eq (d : Lanes4) :
    d.bytes.toList =
      [K.ofLane d.w0, K.ofLane d.w1, K.ofLane d.w2, K.ofLane d.w3].flatMap K.toBytes := by
  rw [Lanes4.bytes_eq_toLEBytes, Vector.toList_append, Vector.toList_append, Vector.toList_append]
  simp [K.toBytes]

/-- **What `readDigest` accepts:** a digest's 32 bytes, then the rest. -/
theorem readDigest_eq_some_iff {input rest : List UInt8} {d : Lanes4} :
    readDigest input = some (d, rest) ↔ input = d.bytes.toList ++ rest := by
  unfold readDigest
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨head, rest'⟩, hread, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    obtain ⟨hlen, rfl⟩ := readBytes_eq_some_iff.mp hread
    congr 1
    rw [digestBytes_eq]
    exact (flatMap_kBytes_words 4 hlen).symm
  · rintro rfl
    refine ⟨(d.bytes.toList, rest), ?_, ?_⟩
    · simpa using readBytes_append d.bytes.toList rest
    · simp only [Prod.mk.injEq, and_true]
      have hb : d.bytes.toList = (toLEBytes d.w0).toList ++ ((toLEBytes d.w1).toList ++
          ((toLEBytes d.w2).toList ++ ((toLEBytes d.w3).toList ++ []))) := by
        rw [Lanes4.bytes_eq_toLEBytes, Vector.toList_append, Vector.toList_append,
          Vector.toList_append]
        simp
      have e8 : ∀ (w : UInt64) (r : List UInt8), ((toLEBytes w).toList ++ r).drop 8 = r :=
        fun w r ↦ List.drop_left' (by simp)
      have d16 : ∀ l : List UInt8, l.drop 16 = (l.drop 8).drop 8 := fun l ↦ by simp [List.drop_drop]
      have d24 : ∀ l : List UInt8, l.drop 24 = ((l.drop 8).drop 8).drop 8 := fun l ↦ by
        simp [List.drop_drop]
      rw [hb, Verifier.digestOfBytes, d16, d24, e8, e8, e8]
      ext <;> exact Verifier.laneOfBytes_wordBytes_append _ _

theorem readDigests_eq_readList : readDigests = readList readDigest := by
  funext count input
  induction count generalizing input with
  | zero => rfl
  | succ count ih => simp only [readDigests, readList, ih]

/-- **What `readDigests` accepts:** `count` digests' bytes, then the rest. -/
theorem readDigests_eq_some_iff {count : ℕ} {input rest : List UInt8} {ds : List Lanes4} :
    readDigests count input = some (ds, rest) ↔
      ds.length = count ∧ input = ds.flatMap (fun d ↦ d.bytes.toList) ++ rest := by
  rw [readDigests_eq_readList,
    readList_eq_some_iff (fun d : Lanes4 ↦ d.bytes.toList) (fun _ ↦ True)
      (by simp [readDigest_eq_some_iff])]
  simp

/-- `readDigests` reads back digests. -/
theorem readDigests_digestBytes (ds : List Lanes4) (rest : List UInt8) :
    readDigests ds.length (ds.flatMap (fun d ↦ d.bytes.toList) ++ rest) = some (ds, rest) :=
  readDigests_eq_some_iff.mpr ⟨rfl, rfl⟩

/-! ## Rows -/

theorem readRows_eq_readList (rowWords : ℕ) :
    readRows rowWords = readList (readWords rowWords) := by
  funext count input
  induction count generalizing input with
  | zero => rfl
  | succ count ih => simp only [readRows, readList, ih]

/-- **What `readRows` accepts:** `count` rows of `rowWords` words, then the rest. -/
theorem readRows_eq_some_iff {rowWords count : ℕ} {input rest : List UInt8}
    {rows : List (List K)} :
    readRows rowWords count input = some (rows, rest) ↔ rows.length = count ∧
      (∀ row ∈ rows, row.length = rowWords) ∧
        input = rows.flatMap (·.flatMap K.toBytes) ++ rest := by
  rw [readRows_eq_readList]
  exact readList_eq_some_iff (fun row : List K ↦ row.flatMap K.toBytes)
    (fun row : List K ↦ row.length = rowWords) readWords_eq_some_iff

/-- `readRows` reads back rows of one width. -/
theorem readRows_toBytes {w : ℕ} {rows : List (List K)} (hrows : ∀ r ∈ rows, r.length = w)
    (rest : List UInt8) :
    readRows w rows.length (rows.flatMap (·.flatMap K.toBytes) ++ rest) = some (rows, rest) :=
  readRows_eq_some_iff.mpr ⟨rfl, hrows, rfl⟩

/-! ## The stream -/

/-- The stream `readProof` regroups from its words: element `i` is the words `2 i, 2 i + 1` as
its limbs (`F128::new`). -/
def streamOfWords (length : ℕ) (words : List K) : List E :=
  (List.range length).map fun i ↦ E.ofLimbs (words.getD (2 * i) 0) (words.getD (2 * i + 1) 0)

/-- The words a stream travels as: each element's two limbs. -/
def streamWords (stream : List E) : List K :=
  stream.flatMap fun x ↦ [x.limb 0, x.limb 1]

@[simp] theorem length_streamWords (stream : List E) :
    (streamWords stream).length = 2 * stream.length := by
  induction stream with
  | nil => rfl
  | cons x stream ih =>
    simp only [streamWords, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp; ring

private theorem ofLimbs_limbs (x : E) : E.ofLimbs (x.limb 0) (x.limb 1) = x :=
  CompPoly.Extension.Ext.ext fun i ↦ by fin_cases i <;> rfl

/-- The first element of a regrouped stream is its first two words. -/
theorem streamOfWords_succ (length : ℕ) (a b : K) (words : List K) :
    streamOfWords (length + 1) (a :: b :: words) =
      E.ofLimbs a b :: streamOfWords length words := by
  simp only [streamOfWords, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ rfl (List.map_congr_left fun i _ ↦ ?_)
  simp only [Function.comp_apply, List.getD_eq_getElem?_getD,
    show 2 * (i + 1) = 2 * i + 2 by ring, List.getElem?_cons_succ]

/-- Regrouping a stream's words gives the stream. -/
theorem streamOfWords_streamWords :
    ∀ stream : List E, streamOfWords stream.length (streamWords stream) = stream
  | [] => rfl
  | x :: stream => by
    rw [streamWords, List.flatMap_cons, ← streamWords, List.length_cons, List.cons_append,
      List.cons_append, List.nil_append, streamOfWords_succ,
      streamOfWords_streamWords stream, ofLimbs_limbs]

/-- The words of a stream regrouped from `2 * length` words are those words. -/
theorem streamWords_streamOfWords :
    ∀ (length : ℕ) {words : List K}, words.length = 2 * length →
      streamWords (streamOfWords length words) = words
  | 0, words, h => by simp_all [streamOfWords, streamWords]
  | length + 1, a :: b :: words, h => by
    rw [streamOfWords_succ, streamWords, List.flatMap_cons, ← streamWords,
      streamWords_streamOfWords length (by simp at h; omega)]
    rfl
  | length + 1, [], h => by simp at h
  | length + 1, [_], h => by simp at h; omega

@[simp] theorem length_streamOfWords (length : ℕ) (words : List K) :
    (streamOfWords length words).length = length := by
  simp [streamOfWords]

end

end LeanVM.Wire
