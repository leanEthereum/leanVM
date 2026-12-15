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
`length_groundBytes`, `length_stateBytes`.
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

end NativeProver.Transcript

end
