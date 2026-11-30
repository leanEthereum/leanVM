module

public import X86Bridge.HashSponge
public import X86.Pilot.HasherModel
public import X86.Pilot.VecBytes

/-!
# Keccak-256: the x86 model is `formal/`'s

`HasherModel.keccak256L inp` is the permuted state of `keccak256::Hasher::new().update(inp).finalize()`, its digest the
first four lanes; `formal/`'s `keccak256` (`formal/Statement/Keccak.lean`) absorbs `⌊len/136⌋` whole blocks, each by
dropping the bytes it read, then the padded rest. They are the same digest (`keccak256_eq`): a lane read as the
statement reads it (`littleEndianLane`, an OR of shifted bytes) is the model's (`laneL`, a little-endian number,
`littleEndianLane_eq`), a whole block is absorbed alike (`absorbBlock_eq`), the model's blocks indexed in the whole
stream are the statement's dropped ones (`absorbL_shift`), and the padded block is the model's (`padBlock_getD`).
-/

@[expose] public section

namespace X86Bridge.Hash

open LeanVM.Semantics LeanVM.Protocol.KeccakHash
open X86.Pilot.HasherModel
open X86.Pilot.HashFromState (xorBlock)

/-! ## Lanes of bytes -/

/-- The bits of the first `n` bytes ORed in at their places. -/
theorem bit_fold (f : ℕ → UInt8) : ∀ n ≤ 8, ∀ i,
    ((List.range n).foldl (fun acc k => acc ||| (f k).toUInt64 <<< (8 * k).toUInt64) (0 : UInt64)).toBitVec.getLsbD i =
      (decide (i < 8 * n) && (f (i / 8)).toBitVec.getLsbD (i % 8))
  | 0, _, i => by simp
  | n + 1, hn, i => by
    have hs : ((8 * n).toUInt64.toBitVec % 64).toNat = 8 * n := by simp; omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt64.toBitVec_or, BitVec.getLsbD_or,
      bit_fold f n (by omega) i, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', hs, BitVec.getLsbD_shiftLeft,
      UInt8.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
    by_cases h1 : i < 8 * n
    · simp [h1, show i < 8 * (n + 1) by omega]
    · by_cases h2 : i < 8 * (n + 1)
      · have hq : i / 8 = n := by omega
        have hr : i % 8 = i - 8 * n := by omega
        simp [h1, h2, hq, hr, show i < 64 by omega, show i - 8 * n < 64 by omega]
      · have h3 : (f n).toBitVec.getLsbD (i - 8 * n) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [h1, h2, h3]

/-- Eight bytes ORed in at their places are their little-endian number. -/
theorem fold_bytes (f : ℕ → UInt8) :
    (List.range 8).foldl (fun acc k => acc ||| (f k).toUInt64 <<< (8 * k).toUInt64) 0 =
      UInt64.ofBitVec (BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map f))) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bit_fold f 8 le_rfl i, UInt64.toBitVec_ofBitVec, BitVec.getLsbD_ofNat, X86.Pilot.VecBytes.testBit_ofBytes,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i / 8 < 8 by omega)]
  simp [hi, ← BitVec.testBit_toNat]

/-- **A lane as the statement reads it is the little-endian number of its bytes.** -/
theorem littleEndianLane_eq (bytes : List UInt8) (i : ℕ) :
    littleEndianLane bytes i =
      UInt64.ofBitVec (BitVec.ofNat 64 (Nat.ofBytes ((List.range 8).map fun k => bytes.getD (8 * i + k) 0))) :=
  fold_bytes _

/-! ## Blocks -/

/-- A block absorbed with any permutation. -/
theorem absorbBlock_gen (F : KeccakState → KeccakState) (S : KeccakState) (block : List UInt8) :
    Id.run (absorbBlockWith (fun s => (pure (F s) : Id KeccakState)) S block) =
      F (Vector.ofFn fun i => if i.val < 17 then Keccak.lane S i ^^^ littleEndianLane block i else Keccak.lane S i) :=
  rfl

/-- **A whole block is absorbed alike**: the bytes `block` reads are those of block `t` of `T`. -/
theorem absorbBlock_eq (S : KeccakState) (block T : List UInt8) (t : ℕ)
    (h : ∀ p < 136, block.getD p 0 = T.getD (136 * t + p) 0) :
    Id.run (absorbBlockWith kf S block) = X86.Model.Keccak.keccakF1600 (xorBlock S (laneL T t)) := by
  rw [show Id.run (absorbBlockWith kf S block) = _ from absorbBlock_gen keccakF1600 S block, keccakF1600_eq]
  unfold xorBlock
  refine congrArg keccakF1600 (congrArg Vector.ofFn (funext fun j => ?_))
  by_cases hj : j.val < 17
  · simp only [hj, ↓reduceIte, littleEndianLane_eq, laneL]
    rw [List.map_congr_left fun k hk => h (8 * j.val + k) (by have := List.mem_range.mp hk; omega)]
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_xor, Nat.add_assoc]
    rfl
  · simp only [hj, ↓reduceIte, UInt64.ofBitVec_toBitVec]
    rfl

/-- Block `t` of the stream after its first block is block `t + 1` of the stream. -/
theorem laneL_drop (T : List UInt8) (t : ℕ) : laneL (T.drop 136) t = laneL T (t + 1) := by
  funext j
  unfold laneL
  congr 2
  refine List.map_congr_left fun u _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  omega

/-- **The model's blocks, indexed in the whole stream, are the statement's, dropped as read.** -/
theorem absorbL_shift (S : KeccakState) (T : List UInt8) :
    ∀ t, absorbL (X86.Model.Keccak.keccakF1600 (xorBlock S (laneL T 0))) (T.drop 136) t = absorbL S T (t + 1)
  | 0 => by rw [absorbL.eq_2, absorbL.eq_1, absorbL.eq_1]
  | t + 1 => by rw [absorbL.eq_2, absorbL_shift S T t, laneL_drop, ← absorbL.eq_2]

/-- **The padded block is the model's final block.** -/
theorem padBlock_getD (bs : List UInt8) (hb : bs.length < 136) {p : ℕ} (hp : p < 136) :
    (padBlock bs).getD p 0 = padL bs p := by
  have hbase : (bs ++ List.replicate (rate - bs.length) 0)[p]? = some (if p < bs.length then bs.getD p 0 else 0) := by
    by_cases h : p < bs.length
    · rw [List.getElem?_append_left h, ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by omega), ite_eq_right h, List.getElem?_replicate,
        ite_eq_left (show p - bs.length < rate - bs.length by unfold rate; omega)]
  rw [padBlock, List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_modify, hbase]
  simp only [Option.map_eq_map, Option.map_some, Option.getD_some, padL, padFirst, padLast, rate]
  rcases Classical.em (p = bs.length) with h1 | h1 <;> rcases Classical.em (p = 135) with h2 | h2 <;>
    simp_all [eq_comm]

/-! ## The hash -/

/-- **Absorbing is the model's**: `n = ⌊len/136⌋` whole blocks, then the padded rest. -/
theorem absorbWith_eq : ∀ (n : ℕ) (S : KeccakState) (data : List UInt8), data.length / 136 = n →
    Id.run (absorbWith kf n S data) = finM (absorbL S data n) (data.drop (136 * n))
  | 0, S, data, h => by
    have hl : data.length < 136 := by omega
    rw [absorbWith.eq_1, Nat.mul_zero, List.drop_zero, absorbL.eq_1]
    rw [absorbBlock_eq S (padBlock data) (padBlock data) 0 (fun p _ => by rw [Nat.mul_zero, Nat.zero_add]), finM]
    refine congrArg X86.Model.Keccak.keccakF1600 (xorBlock_congr fun j hj => ?_)
    rw [laneL, padLane]
    congr 2
    exact List.map_congr_left fun u hu => by
      rw [Nat.mul_zero, Nat.zero_add]
      exact padBlock_getD data hl (by have := List.mem_range.mp hu; omega)
  | n + 1, S, data, h => by
    rw [absorbWith.eq_2, Id.run_bind]
    rw [absorbBlock_eq S (data.take rate) data 0 (fun p hp => by
        rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt (by unfold rate; omega)]),
      absorbWith_eq n _ (data.drop rate) (by rw [List.length_drop]; unfold rate; omega)]
    rw [show rate = 136 from rfl]
    rw [absorbL_shift, List.drop_drop, show 136 + 136 * n = 136 * (n + 1) by omega]

/-- **Keccak-256 is the model's**: the statement's digest is the first four lanes of `keccak256L`. -/
theorem keccak256_eq (inp : List UInt8) :
    keccak256 inp = #v[X86.Model.Keccak.lane (keccak256L inp) 0, X86.Model.Keccak.lane (keccak256L inp) 1,
      X86.Model.Keccak.lane (keccak256L inp) 2, X86.Model.Keccak.lane (keccak256L inp) 3] := by
  show #v[Keccak.lane (Id.run (absorbWith kf (inp.length / rate) (Vector.replicate 25 0) inp)) 0,
    Keccak.lane (Id.run (absorbWith kf (inp.length / rate) (Vector.replicate 25 0) inp)) 1,
    Keccak.lane (Id.run (absorbWith kf (inp.length / rate) (Vector.replicate 25 0) inp)) 2,
    Keccak.lane (Id.run (absorbWith kf (inp.length / rate) (Vector.replicate 25 0) inp)) 3] = _
  rw [absorbWith_eq (inp.length / rate) _ inp rfl]
  rfl

end X86Bridge.Hash

end
