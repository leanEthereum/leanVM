module

public import NativeProver.Transcript.Layout
public import NativeRustc.Keccak.Hasher

/-!
# The bytes of the prover's transcript state

The lanes' 200 bytes are `keccak_f`'s state (`lanesBytes_eq_stateBytes`, `keccakF_lanesBytes`),
and each step of `NativeProver/Transcript/Model.lean` on lanes is a write on those bytes: the
zeroed rate (`lanesBytes_zeroRate`), a scalar and its tag (`lanesBytes_writeScalar`), the two
digests of the seed (`lanesBytes_seedInput`). The challenge a permutation gives is three words of
its lanes (`toBytes_challengeOf`), a nonce one word (`toBytes_nonce`), and `ground` a tag word and
24 bytes (`groundBytes_some`, `groundBytes_none`). The lengths: `length_lanesBytes`,
`length_digestBytes`, `length_groundBytes`, `length_stateBytes`.

What the entry points' proofs read of those bytes on either architecture: a word of the lanes
(`slice_lanesBytes`) and a byte of a zeroed rate (`getD_zeroRate`); writes on a state split into
`ground`, the lanes and the count (`writeAt_mid`, `writeAt_all`, `writeAt_last`); a word from its
bytes (`wordBytes_injective`, `count_unique`); and of a state of a sponge, its tag (`take_tag`),
its count (`drop_count`), that its lanes and its count are the sponge's (`stateBytes_inj`), and
`sample` on it (`stateBytes_ground`, `stateBytes_fresh`).
-/

public section

namespace NativeProver.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open Native.Keccak NativeRustc
open ProverAsm.Statement.Transcript

/-! ## The lanes are `keccak_f`'s state -/

/-- The lanes' bytes are the state `keccak_f` works on. -/
theorem lanesBytes_eq_stateBytes (a : KeccakState) : lanesBytes a = Keccak.stateBytes a := (rfl)

theorem length_lanesBytes (a : KeccakState) : (lanesBytes a).length = lanesSize := by
  rw [lanesBytes_eq_stateBytes, Keccak.length_stateBytes]

/-- **`keccak_f` on the lanes' bytes** is Keccak-f[1600] of the lanes. -/
theorem keccakF_lanesBytes (a : KeccakState) :
    Keccak.keccakF (lanesBytes a) = lanesBytes (keccakF1600 a) := by
  rw [lanesBytes_eq_stateBytes, Keccak.keccakF_stateBytes, lanesBytes_eq_stateBytes]

/-- Word `i` of the lanes' bytes. -/
theorem slice_lanesBytes (a : KeccakState) {i : Nat} (hi : i < 25) :
    ((lanesBytes a).drop (8 * i)).take 8 = wordBytes (Keccak.lane a i) := by
  rw [lanesBytes_eq_stateBytes, Keccak.stateBytes, show 8 = 8 * 1 from rfl, slice_wordsBytes,
    List.take_one_drop_eq_of_lt_length (by simpa using hi)]
  simp [Native.Keccak.wordsBytes, Keccak.lane, hi]

/-- A digest is 32 bytes. -/
theorem length_digestBytes (d : Digest256) : (digestBytes d).length = digestSize := by
  rw [show digestBytes d = wordsBytes d.toList from rfl, Native.Keccak.Proof.length_wordsBytes,
    Vector.length_toList]

/-! ## Words from their bytes -/

theorem wordBytes_injective {v w : UInt64} (h : wordBytes v = wordBytes w) : v = w := by
  rw [← littleEndianLane_wordBytes v, h, littleEndianLane_wordBytes]

/-- Two counts of at most four with the same bytes are the same. -/
theorem count_unique {c c' : Nat} (hc : c ≤ 4) (hc' : c' ≤ 4)
    (h : wordBytes c.toUInt64 = wordBytes c'.toUInt64) : c = c' := by
  have h' := congrArg UInt64.toNat (wordBytes_injective h)
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat'] at h'
  omega

/-! ## Writes on a state's fields -/

/-- Writing inside the middle of three lists. -/
theorem writeAt_mid (p q r src : List UInt8) {off o : Nat} (hoff : off = p.length + o)
    (ho : o + src.length ≤ q.length) :
    writeAt (p ++ q ++ r) off src = p ++ writeAt q o src ++ r := by
  subst hoff
  have h1 : p.length + o + src.length - p.length = o + src.length := by omega
  have h2 : p.length ≤ p.length + o + src.length := by omega
  simp [writeAt, List.take_append, List.drop_append, h1, h2,
    show o + src.length - q.length = 0 by omega, show o - q.length = 0 by omega,
    List.take_of_length_le (Nat.le_add_right p.length o)]

/-- Writing over a whole list gives what is written. -/
theorem writeAt_all (q src : List UInt8) (h : src.length = q.length) : writeAt q 0 src = src := by
  simp [writeAt, h]

/-- Writing over the last of two lists replaces it. -/
theorem writeAt_last (p q src : List UInt8) {off : Nat} (hoff : off = p.length)
    (h : src.length = q.length) : writeAt (p ++ q) off src = p ++ src := by
  rw [writeAt_append p q src hoff, List.drop_eq_nil_of_le h.ge, List.append_nil]

/-! ## Lanes as lists -/

private theorem lane_eq_getElem (a : KeccakState) {i : Nat} (hi : i < 25) :
    Keccak.lane a i = a[i] := by
  simp [Keccak.lane, hi]

private theorem lanesBytes_eq_wordsBytes (a : KeccakState) : lanesBytes a = wordsBytes a.toList :=
  (rfl)

/-- The lanes of a zeroed rate: 16 zeros, then the capacity. -/
private theorem toList_zeroRate (a : KeccakState) :
    (zeroRate a).toList = List.replicate 16 0 ++ a.toList.drop 16 := by
  rw [zeroRate, Vector.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro i h1 _
  have hi : i < 25 := by simpa using h1
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases h : i < 16
  · simp [h, -List.reduceReplicate]
  · simp [h, lane_eq_getElem a hi, show 16 + (i - 16) = i by omega]

/-- The lanes with scalar `n` written: four lanes replaced. -/
private theorem toList_writeScalar (a : KeccakState) {n : Nat} (hn : n < 4) (x : E) (tag : UInt64) :
    (writeScalar a n x tag).toList =
      a.toList.take (4 * n) ++ ([(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane, tag] ++
        a.toList.drop (4 * n + 4)) := by
  rw [writeScalar, Vector.toList_ofFn]
  apply List.ext_getElem (by simp; omega)
  intro i h1 _
  have hi : i < 25 := by simpa using h1
  have hlen : (a.toList.take (4 * n)).length = 4 * n := by simp; omega
  rw [List.getElem_ofFn, List.getElem_append]
  simp only [hlen]
  by_cases h0 : i < 4 * n
  · simp [h0, show i ≠ 4 * n by omega, show i ≠ 4 * n + 1 by omega,
      show i ≠ 4 * n + 2 by omega, show i ≠ 4 * n + 3 by omega, lane_eq_getElem a hi]
  · obtain ⟨k, rfl⟩ : ∃ k, i = 4 * n + k := ⟨i - 4 * n, by omega⟩
    simp only [h0, ↓reduceDIte, Nat.add_sub_cancel_left]
    match k with
    | 0 | 1 | 2 | 3 => simp
    | k + 4 => simp [lane_eq_getElem a hi, show 4 * n + 4 + k = 4 * n + (k + 4) by omega]

/-- The seed's lanes: the two digests, then zeros. -/
private theorem toList_seedInput (iv publicInput : Digest256) :
    (seedInput iv publicInput).toList =
      iv.toList ++ (publicInput.toList ++ List.replicate 17 0) := by
  rw [seedInput, Vector.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro i h1 _
  have hi : i < 25 := by simpa using h1
  rw [List.getElem_ofFn, List.getElem_append]
  by_cases h4 : i < 4
  · simp [h4]
  · by_cases h8 : i < 8
    · simp [h4, h8, show i - 4 < 4 by omega]
    · simp [h4, h8, List.getElem_append, show ¬ i - 4 < 4 by omega, -List.reduceReplicate]

/-! ## The steps on the lanes' bytes -/

/-- **`duplex` zeroes the rate**: 128 zero bytes, then the capacity's 72. -/
theorem lanesBytes_zeroRate (a : KeccakState) :
    lanesBytes (zeroRate a) = List.replicate 128 0 ++ (lanesBytes a).drop 128 := by
  rw [lanesBytes_eq_wordsBytes, toList_zeroRate, lanesBytes_eq_wordsBytes, wordsBytes,
    List.flatMap_append, ← wordsBytes, ← wordsBytes, Keccak.wordsBytes_replicate_zero,
    show (128 : Nat) = 8 * 16 from rfl, drop_wordsBytes]

/-- **`absorb` writes a scalar**: its three limbs, then its tag, at byte `32 n` of the lanes. -/
theorem lanesBytes_writeScalar (a : KeccakState) {n : Nat} (hn : n < 4) (x : E) (tag : UInt64) :
    lanesBytes (writeScalar a n x tag) =
      writeAt (lanesBytes a) (32 * n) (x.toBytes ++ wordBytes tag) := by
  have hlen : (x.toBytes ++ wordBytes tag).length = 32 := by
    simp [E.toBytes, K.toBytes, length_wordBytes]
  have hsrc : wordsBytes [(x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane, tag] =
      x.toBytes ++ wordBytes tag := by
    simp [wordsBytes, E.toBytes, K.toBytes]
  rw [lanesBytes_eq_wordsBytes, toList_writeScalar a hn, lanesBytes_eq_wordsBytes, writeAt, hlen,
    show 32 * n = 8 * (4 * n) by omega, show 8 * (4 * n) + 32 = 8 * (4 * n + 4) by omega,
    take_wordsBytes, drop_wordsBytes, ← hsrc]
  simp only [wordsBytes, List.flatMap_append, List.append_assoc]

/-- **The seed's bytes**: the 64 bytes of the IV and the public input, then zeros. -/
theorem lanesBytes_seedInput (iv publicInput : Digest256) :
    lanesBytes (seedInput iv publicInput) =
      digestBytes iv ++ digestBytes publicInput ++ List.replicate 136 0 := by
  have hzero : wordsBytes (List.replicate 17 0) = List.replicate 136 0 :=
    Keccak.wordsBytes_replicate_zero 17
  rw [lanesBytes_eq_wordsBytes, toList_seedInput, wordsBytes, List.flatMap_append,
    List.flatMap_append, ← List.append_assoc]
  exact congrArg (digestBytes iv ++ digestBytes publicInput ++ ·) hzero

/-- **A byte of lanes whose rate is zeroed.** -/
theorem getD_zeroRate (a : KeccakState) {j : Nat} (hj : j < 200) :
    (lanesBytes (zeroRate a)).getD j 0 = if j < 128 then 0 else (lanesBytes a).getD j 0 := by
  rw [lanesBytes_zeroRate]
  by_cases h : j < 128
  · rw [ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
      List.getElem?_replicate]
    simp [h]
  · rw [ite_eq_right h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.length_replicate, ← List.getD_eq_getElem?_getD, Native.Keccak.Proof.getD_drop,
      show 128 + (j - 128) = j by omega]

/-! ## Challenges and nonces -/

/-- **A challenge's bytes** are three words of the permutation's output: lanes 0 and 1, each
XORed with lane 3, and lane 2. -/
theorem toBytes_challengeOf (a : KeccakState) :
    (challengeOf a).toBytes =
      wordBytes (Keccak.lane a 0 ^^^ Keccak.lane a 3) ++
        wordBytes (Keccak.lane a 1 ^^^ Keccak.lane a 3) ++ wordBytes (Keccak.lane a 2) := (rfl)

/-- **A nonce's bytes** as a scalar: its word, then two zero limbs. -/
theorem toBytes_nonce (nonce : UInt64) :
    (ofK (K.ofLane nonce)).toBytes = wordBytes nonce ++ List.replicate 16 0 := by
  change wordBytes nonce ++ wordBytes 0 ++ wordBytes 0 = _
  rw [show wordBytes 0 = List.replicate 8 0 from rfl, List.append_assoc,
    List.replicate_append_replicate]

/-! ## `ground` and the whole state -/

theorem groundBytes_some (c : E) (spare : List UInt8) :
    groundBytes (some c) spare = wordBytes 1 ++ c.toBytes := (rfl)

theorem groundBytes_none (spare : List UInt8) :
    groundBytes none spare = wordBytes 0 ++ spare := (rfl)

theorem length_toBytes (x : E) : x.toBytes.length = scalarSize := by
  simp [E.toBytes, K.toBytes, length_wordBytes]

theorem length_groundBytes (ground : Option E) {spare : List UInt8}
    (hspare : spare.length = scalarSize) : (groundBytes ground spare).length = lanesOffset := by
  cases ground with
  | some c => rw [groundBytes_some, List.length_append, length_wordBytes, length_toBytes]; rfl
  | none => rw [groundBytes_none, List.length_append, length_wordBytes, hspare]; rfl

/-- A state of a sponge is 240 bytes. -/
theorem length_stateBytes {bytes : List UInt8} {sponge : Sponge} (h : StateBytes bytes sponge) :
    bytes.length = stateSize := by
  obtain ⟨_, spare, hspare, rfl⟩ := h
  rw [List.length_append, List.length_append, length_groundBytes _ hspare, length_lanesBytes,
    length_wordBytes]
  rfl

/-! ## A state of a sponge -/

section

variable {bytes : List UInt8} {sponge : Sponge}

/-- The tag of a state with no challenge waiting is zero. -/
theorem take_tag (h : StateBytes bytes sponge) (hg : sponge.ground = none) :
    bytes.take 8 = wordBytes 0 := by
  obtain ⟨_, spare, _, rfl⟩ := h
  rw [hg, groundBytes_none, List.append_assoc, List.append_assoc,
    List.take_left' (length_wordBytes 0)]

/-- The count of a state is the number of waiting scalars. -/
theorem drop_count (h : StateBytes bytes sponge) :
    bytes.drop 232 = wordBytes sponge.pending.length.toUInt64 := by
  obtain ⟨_, spare, hspare, rfl⟩ := h
  exact List.drop_left' (by
    rw [List.length_append, length_groundBytes _ hspare, length_lanesBytes]; rfl)

/-- The lanes and the count of a state's bytes are those of every sponge they are a state of. -/
theorem stateBytes_inj {s s' : Sponge} (h : StateBytes bytes s) (h' : StateBytes bytes s') :
    duplexInput s = duplexInput s' ∧
      s.pending.length.toUInt64 = s'.pending.length.toUInt64 := by
  obtain ⟨-, spare, hspare, rfl⟩ := h
  obtain ⟨-, spare', hspare', heq⟩ := h'
  have hG := length_groundBytes s.ground hspare
  have hG' := length_groundBytes s'.ground hspare'
  obtain ⟨h1, hC⟩ := List.append_inj heq (by
    rw [List.length_append, List.length_append, hG, hG', length_lanesBytes, length_lanesBytes])
  obtain ⟨-, hL⟩ := List.append_inj h1 (hG.trans hG'.symm)
  rw [lanesBytes_eq_stateBytes, lanesBytes_eq_stateBytes] at hL
  have hL' := congrArg Keccak.stateOf hL
  rw [Keccak.stateOf_stateBytes, Keccak.stateOf_stateBytes] at hL'
  exact ⟨hL', wordBytes_injective hC⟩

/-- **A waiting challenge**: the tag is 1, the challenge is the 24 bytes after it, and the bytes
with the tag zeroed are a state of the sponge `sample` leaves. -/
theorem stateBytes_ground {c : E} (h : StateBytes bytes sponge) (hg : sponge.ground = some c) :
    bytes.take 8 = wordBytes 1 ∧ (bytes.drop 8).take 24 = (sampled sponge).1.toBytes ∧
      StateBytes (wordBytes 0 ++ bytes.drop 8) (sampled sponge).2 := by
  obtain ⟨spare, hspare, hh, rfl⟩ := holds_of_stateBytes h
  rw [hg] at hh ⊢
  have hs := holds_sampled hh
  rw [groundBytes_some, List.append_assoc, List.append_assoc,
    List.take_left' (length_wordBytes 1), List.drop_left' (length_wordBytes 1),
    List.take_left' (length_toBytes c)]
  refine ⟨rfl, congrArg E.toBytes hs.1, ?_⟩
  have := stateBytes_of_holds hs.2 (length_toBytes c)
  rwa [groundBytes_none, List.append_assoc, List.append_assoc] at this

/-- **No challenge waiting**: the tag is 0, `keccak_f` of the lanes gives the lanes `a` whose
first words are the challenge, and the bytes with the rate and the count zeroed are a state of
the sponge `sample` leaves, whatever the 24 bytes after the tag. -/
theorem stateBytes_fresh (h : StateBytes bytes sponge) (hg : sponge.ground = none) :
    bytes.take 8 = wordBytes 0 ∧ ∃ a : KeccakState,
      Keccak.keccakF ((bytes.drop 32).take 200) = lanesBytes a ∧
      (sampled sponge).1.toBytes = wordBytes (Keccak.lane a 0 ^^^ Keccak.lane a 3) ++
        wordBytes (Keccak.lane a 1 ^^^ Keccak.lane a 3) ++ wordBytes (Keccak.lane a 2) ∧
      ∀ spare : List UInt8, spare.length = 24 →
        StateBytes (wordBytes 0 ++ spare ++ (List.replicate 128 0 ++ (lanesBytes a).drop 128) ++
          wordBytes 0) (sampled sponge).2 := by
  have htag := take_tag h hg
  obtain ⟨spare, hspare, hh, rfl⟩ := holds_of_stateBytes h
  rw [hg] at hh htag ⊢
  have hs := holds_sampled hh
  refine ⟨htag, keccakF1600 (duplexInput sponge), ?_, ?_, fun spare' hspare' => ?_⟩
  · rw [List.append_assoc, List.drop_left' (length_groundBytes none hspare),
      List.take_left' (length_lanesBytes _), keccakF_lanesBytes]
  · rw [← hs.1]
    exact toBytes_challengeOf _
  · have := stateBytes_of_holds hs.2 hspare'
    simp only [sampleLanes, sampleCount, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at this
    rwa [groundBytes_none, duplexLanes, lanesBytes_zeroRate] at this

end

end NativeProver.Transcript

end
