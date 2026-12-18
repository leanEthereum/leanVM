module

public import Common.Keccak
public import Common.Lemmas

/-!
# SHAKE256 and Keccak-256 as one sponge, read to 320 bits

leanPCS hashes with SHAKE256-320 and with Keccak-256, two sponges over one permutation that differ
by the suffix byte of their paddings (`0x1F`, `0x01`). The proofs of the random-oracle model answer
both by one function on byte strings, the suffix byte kept as the last byte of the input, with
answers of 320 bits, of which Keccak-256 is the first 256. Here is that function's sponge:

* `tagPadBytes`: the padding of an input. An input `x ++ [0x1F]` pads as SHAKE256 pads `x`, an
  input `x ++ [0x01]` as Keccak-256 pads `x`, and any other input `m` as `m` with the suffix byte
  `0x06`; the three families are disjoint, and `tagStrip` inverts the padding.
* `KState320`: the Keccak state split into a digest part of 40 bytes, 96 more bytes of the rate and
  the capacity, the regrouping `regroup` of the bytes of `KState`'s rate.
* `padding320`: the lawful padding into blocks of `KState320`, whose last blocks are final
  (`not_keccakNF320_of_pad`).
* `transfer2_320`: the two-oracle transfer for this sponge, at the cost `q² / 2^508`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

/-! ## An input: a message and its suffix byte -/

/-- The suffix byte of the inputs that end with neither `0x1F` nor `0x01`. -/
def otherSuffix : UInt8 := 0x06

/-- A suffix byte of a hash: SHAKE's `0x1F` or Keccak-256's `0x01`. -/
def isHashSuffix (t : UInt8) : Bool := t == 0x1F || t == 0x01

/-- **The message and the suffix byte of an input**: an input that ends with a hash's suffix byte
is the message before it with that byte; any other input is a message with the suffix byte
`otherSuffix`. -/
def tagSplit (m : List UInt8) : List UInt8 × UInt8 :=
  match m.getLast? with
  | some t => if isHashSuffix t then (m.dropLast, t) else (m, otherSuffix)
  | none => (m, otherSuffix)

/-- The input of a message and a suffix byte, the inverse of `tagSplit`. -/
def tagJoin (p : List UInt8 × UInt8) : List UInt8 :=
  if isHashSuffix p.2 then p.1 ++ [p.2] else p.1

theorem tagJoin_tagSplit (m : List UInt8) : tagJoin (tagSplit m) = m := by
  unfold tagSplit
  rcases h : m.getLast? with _ | t
  · simp [tagJoin, isHashSuffix, otherSuffix]
  · by_cases ht : isHashSuffix t = true
    · simp only [ht, ↓reduceIte, tagJoin]
      exact List.dropLast_append_getLast? t (by simp [h])
    · have h6 : isHashSuffix otherSuffix = false := by decide
      simp only [ht, ↓reduceIte, tagJoin, h6, Bool.false_eq_true]

/-- An input that ends with a hash's suffix byte is the message before it. -/
theorem tagSplit_concat {t : UInt8} (ht : isHashSuffix t = true) (x : List UInt8) :
    tagSplit (x ++ [t]) = (x, t) := by
  simp [tagSplit, ht]

/-- The suffix byte of an input is one of three. -/
theorem tagSplit_suffix (m : List UInt8) :
    (tagSplit m).2 = 0x1F ∨ (tagSplit m).2 = 0x01 ∨ (tagSplit m).2 = 0x06 := by
  unfold tagSplit
  rcases m.getLast? with _ | t
  · exact Or.inr (Or.inr rfl)
  · by_cases ht : isHashSuffix t = true
    · simp only [ht, ↓reduceIte]
      rcases (by simpa [isHashSuffix] using ht : t = 0x1F ∨ t = 0x01) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · simp only [ht]
      exact Or.inr (Or.inr rfl)

/-- The message of an input is no longer than the input. -/
theorem length_tagSplit_le (m : List UInt8) : (tagSplit m).1.length ≤ m.length := by
  unfold tagSplit
  rcases m.getLast? with _ | t
  · exact le_rfl
  · dsimp only
    split_ifs
    · simp
    · exact le_rfl

/-- **The padded bytes of an input**: its message padded with its suffix byte. -/
def tagPadBytes (m : List UInt8) : List UInt8 := padBytesWith (tagSplit m).2 (tagSplit m).1

/-- The input whose padded bytes are given (arbitrary on other byte strings). -/
def tagStrip (bs : List UInt8) : List UInt8 := tagJoin (stripPadWith bs)

theorem tagStrip_tagPadBytes (m : List UInt8) : tagStrip (tagPadBytes m) = m := by
  have hs : (tagSplit m).2 ≠ 0 := by
    rcases tagSplit_suffix m with h | h | h <;> rw [h] <;> decide
  rw [tagStrip, tagPadBytes, stripPadWith_padBytesWith hs]
  exact tagJoin_tagSplit m

/-- An input `x ++ [0x1F]` pads as SHAKE256 pads `x`. -/
theorem tagPadBytes_shake (x : List UInt8) : tagPadBytes (x ++ [0x1F]) = padBytesWith 0x1F x := by
  rw [tagPadBytes, tagSplit_concat (by decide)]

/-- An input `x ++ [0x01]` pads as Keccak-256 pads `x`. -/
theorem tagPadBytes_keccak (x : List UInt8) : tagPadBytes (x ++ [0x01]) = keccakPadBytes x := by
  rw [tagPadBytes, tagSplit_concat (by decide)]
  exact (keccakPadBytes_eq x).symm

theorem tagPadBytes_length (m : List UInt8) :
    (tagPadBytes m).length = 136 * ((tagSplit m).1.length / 136 + 1) :=
  padBytesWith_length _ _

/-- The padding of the inputs into blocks of Keccak-256's state. -/
instance : (bytesPadding tagPadBytes tagStrip).Lawful :=
  bytesPadding_lawful tagPadBytes tagStrip
    (fun m ↦ ⟨by rw [tagPadBytes_length]; omega, fun h ↦ by
      have := tagPadBytes_length m
      rw [h] at this
      simp at this⟩) tagStrip_tagPadBytes

/-! ## The state with a digest part of 40 bytes -/

/-- A digest of 320 bits as 40 bytes. -/
abbrev DigestBytes320 := Vector UInt8 40

/-- The rate bytes after a digest of 40 bytes: bytes 40 to 135. -/
abbrev KRest320 := Vector UInt8 96

/-- A block read as a digest part of 40 bytes and 96 more bytes. -/
abbrev KBlock320 := DigestBytes320 × KRest320

/-- The Keccak-f[1600] state split into a digest part of 40 bytes, the rest of the rate and the
capacity. -/
abbrev KState320 := SpState DigestBytes320 KRest320 KCap

/-- XOR of byte vectors is bytewise. -/
theorem getElem_xor_vector {n : ℕ} (a b : Vector UInt8 n) (i : ℕ) (hi : i < n) :
    (a ^^^ b)[i] = a[i] ^^^ b[i] :=
  Vector.getElem_zipWith ..

/-- **The 136 bytes of a block, regrouped** from `32 + 104` to `40 + 96`. -/
def regroup : KBlock ≃ KBlock320 where
  toFun B :=
    (Vector.ofFn fun i : Fin 40 ↦ if h : i.val < 32 then B.1[i.val] else B.2[i.val - 32],
      Vector.ofFn fun i : Fin 96 ↦ B.2[i.val + 8])
  invFun B :=
    (Vector.ofFn fun i : Fin 32 ↦ B.1[i.val],
      Vector.ofFn fun i : Fin 104 ↦ if h : i.val < 8 then B.1[i.val + 32] else B.2[i.val - 8])
  left_inv B := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [Vector.getElem_ofFn, hi, ↓reduceDIte]
    · simp only [Vector.getElem_ofFn]
      split_ifs with h1 h2
      · omega
      · exact getElem_congr_idx (by omega)
      · exact getElem_congr_idx (by omega)
  right_inv B := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [Vector.getElem_ofFn]
      split_ifs with h1 h2
      · rfl
      · exact getElem_congr_idx (by omega)
      · omega
    · simp only [Vector.getElem_ofFn]
      split_ifs with h1
      · omega
      · exact getElem_congr_idx (by omega)

/-- Regrouping commutes with XOR. -/
theorem regroup_rxor (a b : KBlock) : regroup (rxor a b) = rxor (regroup a) (regroup b) := by
  refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
  · simp only [regroup, rxor, Equiv.coe_fn_mk, Vector.getElem_ofFn, getElem_xor_vector]
    split_ifs <;> rfl
  · simp only [regroup, rxor, Equiv.coe_fn_mk, Vector.getElem_ofFn, getElem_xor_vector]

/-- A Keccak state with its rate regrouped. -/
abbrev stateRegroup : KState ≃ KState320 := SpState.mapRate regroup

/-- The all-zero initial state. -/
def KState320.zero : KState320 :=
  ((Vector.replicate 40 0, Vector.replicate 96 0), Vector.replicate 64 0)

theorem stateRegroup_zero : stateRegroup KState.zero = KState320.zero := by
  refine Prod.ext (Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)) rfl
  · simp [SpState.mapRate, regroup, KState.zero, KState320.zero]
  · simp [SpState.mapRate, regroup, KState.zero, KState320.zero]

/-- The state has `2^1600` values. -/
theorem card_kState320 : Fintype.card KState320 = 2 ^ 1600 := by
  rw [← card_kState]
  exact Fintype.card_congr stateRegroup.symm

/-! ## The padding and the non-final blocks -/

/-- **The padding of the inputs** of SHAKE256 and Keccak-256 read as one hash of 320 bits: the
padded bytes of the input (`tagPadBytes`) in blocks of 136 bytes, each a digest part of 40 bytes
and 96 more. -/
def padding320 : Padding (List UInt8) KBlock320 :=
  (bytesPadding tagPadBytes tagStrip).mapEquiv regroup

instance : padding320.Lawful :=
  inferInstanceAs ((bytesPadding tagPadBytes tagStrip).mapEquiv regroup).Lawful

theorem padding320_pad (m : List UInt8) :
    padding320.pad m = (toBlocks (tagPadBytes m)).map regroup := rfl

/-- **An input costs the blocks of its padding**: one more than the whole blocks of its
message. -/
theorem padding320_pad_length (m : List UInt8) :
    (padding320.pad m).length = (tagSplit m).1.length / 136 + 1 := by
  rw [padding320_pad, List.length_map, toBlocks_length _ (by rw [tagPadBytes_length]; omega),
    tagPadBytes_length]
  omega

/-- A **non-final** block: its last byte (byte 135 of the state) has its top bit clear. -/
def keccakNF320 (B : KBlock320) : Prop := B.2[95] < 0x80

instance : DecidablePred keccakNF320 := fun B ↦ by unfold keccakNF320; infer_instance

theorem keccakNF320_regroup (B : KBlock) : keccakNF320 (regroup B) ↔ keccakNF B := by
  simp only [keccakNF320, keccakNF, regroup, Equiv.coe_fn_mk, Vector.getElem_ofFn]

/-- The last block of a padded input is final. -/
theorem not_keccakNF320_of_pad (m : List UInt8) (β : List KBlock320) (B : KBlock320)
    (h : padding320.pad m = β ++ [B]) : ¬ keccakNF320 B := by
  have h' : toBlocks (tagPadBytes m) = β.map regroup.symm ++ [regroup.symm B] := by
    have := congrArg (List.map regroup.symm) h
    simpa [padding320_pad, List.map_map] using this
  have hs : ¬ ((tagSplit m).2 ^^^ 0x80 < 0x80) := by
    rcases tagSplit_suffix m with e | e | e <;> rw [e] <;> decide
  have := not_keccakNF_of_padBytesWith hs _ _ _ h'
  rwa [← keccakNF320_regroup, Equiv.apply_symm_apply] at this

/-- A duplexing that keeps byte 135 and the capacity absorbs a non-final block. -/
theorem keccakNF320_blockTo (y x : KState320) (h : x.1.2[95] = y.1.2[95]) :
    keccakNF320 (blockTo y x) := by
  simp only [keccakNF320, blockTo, rxor]
  rw [getElem_xor_vector, h, UInt8.xor_self]
  decide

/-! ## The transfer -/

/-- **The two-oracle ROM-to-RPM transfer for SHAKE256 and Keccak-256 read as one hash of 320
bits**: for a game with an honest part hashing through `H`, an adversary with `H`, `π` and `π⁻¹`,
and an honest part hashing through `H` and calling `F = π` in a duplex (`Duplex keccakNF320`), of
cost `q` in all, every event has probabilities in the RPM and in the two-oracle ROM against
`advS2 padding320 KState320.zero A` within `q² / 2^508`. -/
theorem transfer2_320 {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec (List UInt8) DigestBytes320) β)
    (A : β → OracleComp (dSpec (List UInt8) DigestBytes320 KState320) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec (List UInt8) DigestBytes320 KState320) δ)
    (hpost : ∀ x a, Duplex KState320.zero keccakNF320 (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post)
      (queryCost2 (Dg := DigestBytes320) padding320) q) (p : δ → Prop) :
    Pr{let a ← realGame2 padding320 KState320.zero (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 padding320 KState320.zero (A x) >>= fun a ↦ post x a)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 padding320 KState320.zero (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 padding320 KState320.zero (rpmGame2 pre A post)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 :=
  transfer2_pow508 padding320 KState320.zero keccakNF320 not_keccakNF320_of_pad card_kState320
    card_kCap pre A post hpost q hq p

end Common

end
