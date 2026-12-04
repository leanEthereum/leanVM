/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Node

  **The nodes `merkle` hashes, one permutation each.** `keccak_hash` of fewer than `136` bytes is the first four
  lanes of `keccak_f` of one padded block (`keccakHash_short`); for no byte that block is `st0` (the empty leaf, labels
  279 to 303), for the `64` bytes of two digests it is `pst` of their words (`hash_pair` inlined, labels 150 to 173).
  In memory: a digest's doublewords (`digest_words`), the code's assembly of eight loaded bytes (`asm_word`), and the
  state's 25 lanes after the code's stores over zeroed words (`state_words`).

  ## Main definitions

  * `st1`, `st0`, `pst`

  ## Main results

  * `keccakHash_short`, `digestWords_flat`, `st0_eq`, `st1_pair`, `leaf_nil_words`, `pair_words`
  * `digest_words`, `asm_word`, `zero_words`, `state_words`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared

/-! ## The Model -/

/-- One padded block of `d` XORed into the zero state. -/
def st1 (d : List (BitVec 8)) : List Word := Model.xorBlockRust (List.replicate 25 0) (Model.padBlockRust d)

/-- **`keccak_hash` of a short input**: the first four lanes of one permutation of its padded block. -/
theorem keccakHash_short {d : List (BitVec 8)} (h : d.length < 136) :
    Model.keccakHashRust d =
      (List.range 4).flatMap fun i => Model.toLeBytes ((Model.keccakFRust (st1 d)).getD i 0) := by
  simp only [Model.keccakHashRust, Nat.div_eq_of_lt h, List.range_zero, List.foldl_nil, Nat.mul_zero, List.drop_zero,
    st1]

/-- `Digest::words` of four lanes' bytes: the lanes. -/
theorem digestWords_flat (s : List Word) {j : Nat} (hj : j < 4) :
    (Model.digestWordsRust ((List.range 4).flatMap fun i => Model.toLeBytes (s.getD i 0))).getD j 0 = s.getD j 0 := by
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Model.digestWordsRust, List.map_cons, List.map_nil]
  interval_cases j <;>
    simp [List.drop_append, Model.length_toLeBytes, List.take_of_length_le, List.drop_of_length_le,
      Model.fromLeBytes_toLeBytes]

/-- The empty input's padded block: `1` in lane `0`, the pad bit in lane `16`. -/
def st0 : List Word :=
  [1#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64,
    0x8000000000000000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

theorem st0_eq : st1 [] = st0 := by decide

/-- **Two digests' padded block**: their words in lanes `0` to `7`, `1` in lane `8`, the pad bit in lane `16`. -/
def pst (a b : List Word) : List Word :=
  [a.getD 0 0, a.getD 1 0, a.getD 2 0, a.getD 3 0, b.getD 0 0, b.getD 1 0, b.getD 2 0, b.getD 3 0, 1#64,
    0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0x8000000000000000#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

theorem length_padBlockRust {d : List (BitVec 8)} (h : d.length = 64) : (Model.padBlockRust d).length = 136 := by
  simp [Model.padBlockRust, h]

/-- Byte `j` of a 64-byte input's padded block. -/
theorem padBlock_get {d : List (BitVec 8)} (h : d.length = 64) {j : Nat} (hj : j < 136) :
    (Model.padBlockRust d)[j]'(by rw [length_padBlockRust h]; exact hj) =
      if hj' : j < 64 then d[j] else if j = 64 then 1#8 else if j = 135 then 0x80#8 else 0#8 := by
  by_cases h135 : j = 135
  · subst h135; simp [Model.padBlockRust, List.getD_eq_getElem?_getD, h]
  by_cases h64 : j = 64
  · subst h64; simp [Model.padBlockRust, List.getD_eq_getElem?_getD, h]
  simp only [Model.padBlockRust, List.getElem_set, h, Ne.symm h135, Ne.symm h64, h135, h64, ↓reduceIte]
  by_cases hl : j < 64
  · simp only [hl, ↓reduceDIte]; rw [List.getElem_append_left (by omega)]
  · simp only [hl, ↓reduceDIte]; rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_drop, List.getElem_replicate]
    rfl

theorem fromLe_take {d : List (BitVec 8)} (h : d.length = 64) {i : Nat} (hi : i < 8) :
    Model.fromLeBytes (((Model.padBlockRust d).drop (8 * i)).take 8) = Model.fromLeBytes ((d.drop (8 * i)).take 8) := by
  congr 1
  apply List.ext_getElem (by simp [length_padBlockRust h, h]; omega)
  intro t h1 h2
  simp only [List.getElem_take, List.getElem_drop]
  rw [padBlock_get h (by simp [length_padBlockRust h] at h1; omega)]
  simp only [List.length_take, List.length_drop, h] at h2
  simp only [show 8 * i + t < 64 from by omega, ↓reduceDIte]

/-- The words of a digest of `32` bytes at `8 i` and `32 + 8 i` of `l ++ r`. -/
theorem fromLe_append {l r : List (BitVec 8)} (hl : l.length = 32) {i : Nat} :
    (i < 4 → Model.fromLeBytes (((l ++ r).drop (8 * i)).take 8) = (Model.digestWordsRust l).getD i 0) ∧
      (i < 4 → Model.fromLeBytes (((l ++ r).drop (8 * (i + 4))).take 8) = (Model.digestWordsRust r).getD i 0) := by
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · simp only [Model.digestWordsRust, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · simp only [Model.digestWordsRust, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega : l.length ≤ 8 * (i + 4)), List.nil_append, hl]
    congr 3

/-- **The padded block of two digests' bytes** is `pst` of their words. -/
theorem st1_pair {l r : List (BitVec 8)} (hl : l.length = 32) (hr : r.length = 32) :
    st1 (l ++ r) = pst (Model.digestWordsRust l) (Model.digestWordsRust r) := by
  have h : (l ++ r).length = 64 := by simp [hl, hr]
  apply List.ext_getElem (by simp [st1, Proof.Hash.XorBlockLanes.length_xorBlockRust, pst])
  intro k h1 h2
  simp only [st1, Proof.Hash.XorBlockLanes.length_xorBlockRust, List.length_replicate] at h1
  simp only [st1]
  rw [Proof.Hash.XorBlockLanes.getElem_xorBlockRust _ _ (by simpa using h1)]
  have e0 : ∀ x : Word, (0 : Word) ^^^ x = x := fun x => by simp
  simp only [List.getElem_replicate, e0]
  have hlane : ∀ i (hi : i < 17), Model.fromLeBytes (((Model.padBlockRust (l ++ r)).drop (8 * i)).take 8) =
      Model.fromLeBytes [(Model.padBlockRust (l ++ r))[8 * i]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 1]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 2]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 3]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 4]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 5]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 6]'(by rw [length_padBlockRust h]; omega),
        (Model.padBlockRust (l ++ r))[8 * i + 7]'(by rw [length_padBlockRust h]; omega)] := fun i hi => by
    rw [Proof.Hash.XorBlockLanes.take_drop_eight _ _ (by rw [length_padBlockRust h]; omega)]
  have hz : ∀ i, 9 ≤ i → i < 16 →
      Model.fromLeBytes (((Model.padBlockRust (l ++ r)).drop (8 * i)).take 8) = 0#64 := fun i hi1 hi2 => by
    interval_cases i <;>
    · rw [hlane _ (by omega), padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega),
        padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega),
        padBlock_get h (by omega)]
      simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte]
      decide
  have h8 : Model.fromLeBytes (((Model.padBlockRust (l ++ r)).drop (8 * 8)).take 8) = 1#64 := by
    rw [hlane 8 (by decide), padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega),
      padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega),
      padBlock_get h (by omega)]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte]
    decide
  have h16 : Model.fromLeBytes (((Model.padBlockRust (l ++ r)).drop (8 * 16)).take 8) = 0x8000000000000000#64 := by
    rw [hlane 16 (by decide), padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega),
      padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega), padBlock_get h (by omega),
      padBlock_get h (by omega)]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, ↓reduceDIte, ↓reduceIte]
    decide
  have hL : ∀ i, i < 4 → Model.fromLeBytes (((Model.padBlockRust (l ++ r)).drop (8 * i)).take 8) =
      (Model.digestWordsRust l).getD i 0 := fun i hi => by
    rw [fromLe_take h (by omega)]; exact (fromLe_append (r := r) hl).1 hi
  have hR : ∀ i, i < 4 → Model.fromLeBytes (((Model.padBlockRust (l ++ r)).drop (8 * (i + 4))).take 8) =
      (Model.digestWordsRust r).getD i 0 := fun i hi => by
    rw [fromLe_take h (by omega)]; exact (fromLe_append (r := r) hl).2 hi
  interval_cases k
  · exact hL 0 (by decide)
  · exact hL 1 (by decide)
  · exact hL 2 (by decide)
  · exact hL 3 (by decide)
  · exact hR 0 (by decide)
  · exact hR 1 (by decide)
  · exact hR 2 (by decide)
  · exact hR 3 (by decide)
  · exact h8
  all_goals first
    | exact h16
    | exact hz _ (by decide) (by decide)
    | rfl

/-- **The empty leaf's node words**: lanes `0` to `3` of one permutation of `st0`. -/
theorem leaf_nil_words {i : Nat} (hi : i < 4) :
    (Model.digestWordsRust (Model.hashLeafRust [])).getD i 0 = (Model.keccakFRust st0).getD i 0 := by
  rw [show Model.hashLeafRust [] = Model.keccakHashRust [] from rfl, keccakHash_short (by decide), st0_eq,
    digestWords_flat _ hi]

theorem leaf_nil_eq : Model.hashLeafRust [] =
    (List.range 4).flatMap fun i => Model.toLeBytes ((Model.keccakFRust st0).getD i 0) := by
  rw [show Model.hashLeafRust [] = Model.keccakHashRust [] from rfl, keccakHash_short (by decide), st0_eq]

/-- **A pair's node words**: lanes `0` to `3` of one permutation of `pst`. -/
theorem pair_words {l r : List (BitVec 8)} (hl : l.length = 32) (hr : r.length = 32) {i : Nat} (hi : i < 4) :
    (Model.digestWordsRust (Model.hashPairRust l r)).getD i 0 =
      (Model.keccakFRust (pst (Model.digestWordsRust l) (Model.digestWordsRust r))).getD i 0 := by
  rw [Model.hashPairRust, keccakHash_short (by simp [hl, hr]), st1_pair hl hr, digestWords_flat _ hi]

/-! ## In memory -/

/-- **A digest's doublewords** at an 8-aligned address: its words. -/
theorem digest_words {M : MachineState} {a : Word} {d : List (BitVec 8)} (hd : DigestAtH M a d)
    (ha : a.toNat % 8 = 0) {i : Nat} (hi : i < 4) :
    M.getMem (a + BitVec.ofNat 64 (8 * i)) = (Model.digestWordsRust d).getD i 0 := by
  obtain ⟨hl, hw, hb⟩ := hd
  simp only [Layouts.Digest.byteSize] at hl hw
  have hai : (a + BitVec.ofNat 64 (8 * i)).toNat = a.toNat + 8 * i := toNat_add_ofNat (by omega)
  apply eq_of_forall_extractByte
  intro t ht
  rw [← getByte_aligned (by rw [hai]; omega) ht]
  have e : a + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 t = a + BitVec.ofNat 64 (8 * i + t) := addK_addK _ _ _
  have hdl : ((d.drop (8 * i)).take 8).length = 8 := by simp [hl]; omega
  rw [e, hb (8 * i + t) (by rw [hl]; omega)]
  simp only [Model.digestWordsRust, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [Proof.Hash.DigestWords.fromLeBytes_eq_packBytes hdl, extractByte_packBytes _ _ ht (by rw [hdl]; exact ht)]
  simp only [List.getElem_take, List.getElem_drop]

/-- **Eight loaded bytes assembled by the code** (`HashPairP.pk`'s order) from a digest at `s`: its word `i`. -/
theorem asm_word {M : MachineState} {s : Word} {d : List (BitVec 8)} (hd : DigestAtH M s d) {i : Nat} (hi : i < 4) :
    Proof.Merkle.HashPairP.pk (M.getByte (s + BitVec.ofNat 64 (8 * i))) (M.getByte (s + BitVec.ofNat 64 (8 * i + 1)))
      (M.getByte (s + BitVec.ofNat 64 (8 * i + 2))) (M.getByte (s + BitVec.ofNat 64 (8 * i + 3)))
      (M.getByte (s + BitVec.ofNat 64 (8 * i + 4))) (M.getByte (s + BitVec.ofNat 64 (8 * i + 5)))
      (M.getByte (s + BitVec.ofNat 64 (8 * i + 6))) (M.getByte (s + BitVec.ofNat 64 (8 * i + 7))) =
      (Model.digestWordsRust d).getD i 0 := by
  obtain ⟨hl, -, hb⟩ := hd
  simp only [Layouts.Digest.byteSize] at hl
  rw [hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega), hb _ (by omega),
    hb _ (by omega), hb _ (by omega), Proof.Merkle.HashPairP.pk_eq,
    ← Proof.Hash.DigestWords.fromLeBytes_eq_packBytes (by rfl), ← Proof.Hash.XorBlockLanes.take_drop_eight _ _
      (by omega)]
  simp only [Model.digestWordsRust, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- **Doublewords inside a zeroed range** are zero. -/
theorem zero_words {M : MachineState} {d : Word} {n : Nat} (hd : d.toNat % 8 = 0) (hn : d.toNat + n < 2 ^ 64)
    (h : ∀ k, k < n → M.getByte (d + BitVec.ofNat 64 k) = 0#8) {o : Nat} (ho : o % 8 = 0) (hon : o + 8 ≤ n) :
    M.getMem (d + BitVec.ofNat 64 o) = 0#64 :=
  have hdo : (d + BitVec.ofNat 64 o).toNat = d.toNat + o := toNat_add_ofNat (by omega)
  eq_of_forall_extractByte fun t ht => by
    rw [← getByte_aligned (by rw [hdo]; omega) ht, addK_addK, h _ (by omega)]
    simp [extractByte]

/-- **The 25 lanes from `b`**: the code's stores of lanes `0` to `8` and `16` over a memory whose lanes `9` to `24`
are zero. -/
theorem state_words {M : MachineState} {b : Word} (hw : b.toNat + 200 < 2 ^ 64)
    (hz : ∀ o, 72 ≤ o → o < 200 → o % 8 = 0 → M.getMem (b + BitVec.ofNat 64 o) = 0#64)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v16 : Word} {a1 a2 a3 a4 a5 a6 a7 a8 a16 : Word} (h1 : a1 = b + 8#64)
    (h2 : a2 = b + 16#64) (h3 : a3 = b + 24#64) (h4 : a4 = b + 32#64) (h5 : a5 = b + 40#64) (h6 : a6 = b + 48#64)
    (h7 : a7 = b + 56#64) (h8 : a8 = b + 64#64) (h16 : a16 = b + 128#64) :
    WordsAt (((((((((((M.setMem b v0).setMem a1 v1).setMem a2 v2).setMem a3 v3).setMem a4 v4).setMem a5 v5).setMem
      a6 v6).setMem a7 v7).setMem a8 v8).setMem a16 v16)) b
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, v16, 0#64, 0#64, 0#64, 0#64,
        0#64, 0#64, 0#64, 0#64] := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h16
  refine ⟨by simp; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  interval_cases k <;>
  · simp only [Nat.reduceMul, BitVec.add_zero]
    repeat (first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])
    first | rfl | exact hz _ (by decide) (by decide) (by decide)

/-- **The pair's lanes but `8` and `16`**: the code's eight stores of the two digests' words over a memory whose
lanes `9` to `24` are zero. -/
theorem pst_lanes {M : MachineState} {b : Word}
    (hz : ∀ o, 72 ≤ o → o < 200 → o % 8 = 0 → M.getMem (b + BitVec.ofNat 64 o) = 0#64) {a c : List Word}
    {a1 a2 a3 a4 a5 a6 a7 : Word} (h1 : a1 = b + 8#64) (h2 : a2 = b + 16#64) (h3 : a3 = b + 24#64)
    (h4 : a4 = b + 32#64) (h5 : a5 = b + 40#64) (h6 : a6 = b + 48#64) (h7 : a7 = b + 56#64) :
    ∀ i < 25, i ≠ 8 → i ≠ 16 → (((((((((M.setMem b (a.getD 0 0)).setMem a1 (a.getD 1 0)).setMem a2 (a.getD 2 0)).setMem
      a3 (a.getD 3 0)).setMem a4 (c.getD 0 0)).setMem a5 (c.getD 1 0)).setMem a6 (c.getD 2 0)).setMem a7
      (c.getD 3 0))).getMem (b + BitVec.ofNat 64 (8 * i)) = (pst a c).getD i 0 := by
  subst h1 h2 h3 h4 h5 h6 h7
  intro i hi h8 h16
  interval_cases i <;> (try contradiction) <;>
  · simp only [Nat.reduceMul, BitVec.add_zero]
    repeat (first
      | rw [MachineState.getMem_setMem_eq]
      | rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))])
    first | rfl | exact hz _ (by decide) (by decide) (by decide)

/-- **The state from its lanes but `8` and `16`**, and the code's two stores of them. -/
theorem lanes_at {M : MachineState} {b : Word} {ws : List Word} (hw : b.toNat + 200 < 2 ^ 64) (hl : ws.length = 25)
    (h : ∀ i < 25, i ≠ 8 → i ≠ 16 → M.getMem (b + BitVec.ofNat 64 (8 * i)) = ws.getD i 0) {a8 a16 v8 v16 : Word}
    (e8 : a8 = b + 64#64) (e16 : a16 = b + 128#64) (hv8 : ws.getD 8 0 = v8) (hv16 : ws.getD 16 0 = v16) :
    WordsAt ((M.setMem a8 v8).setMem a16 v16) b ws := by
  subst e8 e16 hv8 hv16
  refine ⟨by omega, fun k hk => ?_⟩
  rw [← List.getD_eq_getElem _ 0 hk]
  rw [hl] at hk
  have e : ∀ c : Nat, c < 200 → (b + BitVec.ofNat 64 c).toNat = b.toNat + c := fun c hc =>
    toNat_add_ofNat (by omega)
  by_cases k16 : k = 16
  · subst k16; exact MachineState.getMem_setMem_eq
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e 128 (by omega)]; omega))]
  by_cases k8 : k = 8
  · subst k8; exact MachineState.getMem_setMem_eq
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e _ (by omega), e 64 (by omega)]; omega))]
  exact h k hk k8 k16

end Rv64mc.ProofF.Transcript.Merkle
