module

public import Statement.HashSignatures
public import Common.KeccakEncoding

/-!
# A single Keccak-256 block

A payload shorter than the rate has a distinct initial permutation input and its digest is the
first 32 output bytes. These facts apply to every forward function.
-/

public section
namespace HashSig.OverPermutation
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The state a message of fewer than `136` bytes is absorbed into: its padded block XORed into
the zero state, the input of Keccak-256's only permutation call. -/
@[expose] def blockState (data : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (padBlock data) i
    else Keccak.lane (Vector.replicate 25 0) i

/-- `H`'s output read off a final state: its first 32 bytes as a little-endian number. -/
@[expose] def stateOutput (y : KeccakState) : HashOutput :=
  BitVec.ofNat 256 ((digestBytes
    #v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3]).foldr
      (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- **`H` of fewer than `136` bytes is one permutation call**, on the block's state. -/
theorem keccakHash_of_lt {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (data : List UInt8) (h : data.length < 136) :
    keccakHash π data = stateOutput <$> π (blockState data) := by
  have hz : data.length / rate = 0 := Nat.div_eq_of_lt h
  unfold keccakHash keccak256With
  rw [hz]
  simp only [absorbWith, absorbBlockWith, bind_pure_comp, Functor.map_map]
  rfl

private theorem lane_replicate_zero (i : ℕ) :
    Keccak.lane (Vector.replicate 25 (0 : UInt64)) i = 0 := by
  unfold Keccak.lane
  by_cases hi : i < 25
  · simp [hi]
  · simp [hi]

/-- Messages of fewer than `136` bytes with the same block state are equal. -/
theorem blockState_injective {data data' : List UInt8} (h : data.length < 136)
    (h' : data'.length < 136) (e : blockState data = blockState data') : data = data' := by
  have hl : ∀ i : Fin 17,
      littleEndianLane (padBlock data) i = littleEndianLane (padBlock data') i := by
    intro i
    have := congrArg (fun s : KeccakState ↦ s[(i : ℕ)]'(by omega)) e
    simpa [blockState, lane_replicate_zero, i.isLt] using this
  have hb : padBlock data = padBlock data' := by
    rw [← LeanVM.RpmVcv.lanesBytes_ofFn_leLane (padBlock data) 17
        (by rw [LeanVM.RpmVcv.length_padBlock _ h]),
      ← LeanVM.RpmVcv.lanesBytes_ofFn_leLane (padBlock data') 17
        (by rw [LeanVM.RpmVcv.length_padBlock _ h'])]
    exact congrArg _ (congrArg _ (funext hl))
  rw [← Common.stripPad_keccakPadBytes data, ← Common.stripPad_keccakPadBytes data',
    LeanVM.RpmVcv.keccakPadBytes_eq_padBlock _ h, LeanVM.RpmVcv.keccakPadBytes_eq_padBlock _ h', hb]

open LeanVM LeanVM.RpmVcv in
/-- `H`'s output read off a state is the little-endian number of the state's first 32 bytes. -/
theorem stateOutput_eq (y : KeccakState) :
    stateOutput y = Common.SufCma.digestBytesEquivBitVec (LeanVM.KState.toRpm y).1.1 := by
  have e : ∀ i (hi : i < 4), Keccak.lane (KState.ofRpm (KState.toRpm y)) i =
      littleEndianLane (KState.toRpm y).1.1.toList i := by
    intro i hi
    rw [lane_eq_getElem _ _ (by omega), KState.ofRpm, Vector.getElem_ofFn]
    show littleEndianLane ((KState.toRpm y).1.1.toList ++ (KState.toRpm y).1.2.toList ++
      (KState.toRpm y).2.toList) i = _
    rw [List.append_assoc, leLane_append_left _ _ _ (by simp only [Vector.length_toList]; omega)]
  have hv : (#v[Keccak.lane y 0, Keccak.lane y 1, Keccak.lane y 2, Keccak.lane y 3] : Digest256) =
      Digest256.ofRpm (KState.toRpm y).1.1 := by
    conv_lhs => rw [← ofRpm_toRpm y]
    simp only [Digest256.ofRpm, e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
      e 3 (by norm_num)]
  rw [stateOutput, hv]
  conv_rhs => rw [← toBytes_ofRpm (KState.toRpm y).1.1, Common.SufCma.digestBytesEquivBitVec_apply]
  simp only [Digest256.toBytes, Vector.toList]

end HashSig.OverPermutation
