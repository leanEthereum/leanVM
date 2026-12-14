/-
  LeanVM.Guest.B1.Sig.KDigest

  The schemes' message digests as one fresh `KECCAK` row: the digest input's padded block from the
  claim's cells, the hinted randomizer and, for leanXMSS, the leaf index's bytes.
-/

module

public import LeanVM.Guest.B1.Sig.ThPre
public import Security.LeanVmGuestSoundness
public import Common.LeanSphincs.OverPermutation
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.FieldBits
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import LeanVM.Semantics.KeccakBytes

/-!
# The message digests' rows

A digest row is one fresh `KECCAK` in the even layout, without `val`, its capacity and slots zero
(`freshRow`): its output is one permutation of its nine message cells' first `136` bytes.

Its cells are the claim's block `B0` (the digest input with `R`, and for leanXMSS the leaf index,
zero, padded, `Node.packedClaimCells`) two lanes a cell (`lanePair`), plus the hinted bytes the
claim has as zeros: `R`'s first sixteen bytes in cell `0`, its last two at the low bytes of cell
`1`, leanXMSS's `BE_32(e)` at bytes `6` to `9` of cell `7`. So its bytes are the padded block of the
digest input itself (`block_of_pairs`, `padBlock_xor`): `xmssDigest_block`, `sphincsDigest_block`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak LeanVM.Guest.Core

@[expose] public section

/-! ## A fresh even row -/

/-- **A fresh even row**: without `val`, in the even layout, its capacity cells and slots zero, it
holds when its cells' top limbs and its slots are zero and its output is one permutation of its nine
message cells' bytes. -/
theorem freshRow {f : KeccakFlags} {ws outs : List E} (hv : f.val = false) (hodd : f.odd = false)
    (hz : ∀ c : Fin 13, 9 ≤ c.val → ws.getD c 0 = 0) :
    KeccakHolds f ws outs ↔ TopsZero (cellsOf ws) ∧ (∀ k : Fin 4, ws.getD (13 + k) 0 = 0) ∧
      KeccakWrites f (keccakF1600 (xorRate zeroState (cellsBytes (ws.take 9)))) outs := by
  have hI : ∀ c : Fin 13, cells13 ws c =
      cellsOfState zeroState false c + if c.val < 9 then (ws.take 9).getD c 0 else 0 := by
    intro c
    rw [cellsOfState_zero, zero_add]
    by_cases hc : c.val < 9
    · rw [ite_eq_left hc, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hc,
        ← List.getD_eq_getElem?_getD]
      rfl
    · rw [ite_eq_right hc]; exact hz c (by omega)
  rw [keccakHolds_noVal hv, hodd, stateOfCells_xor hI]
  rfl

/-- **A row's cells have zero top limbs** when every word of its list does. -/
theorem tops_row {cs : List E} (h : ∀ c ∈ cs, c.limb 2 = 0) : TopsZero (cellsOf cs) := fun c => by
  show (cs.getD c.val 0).limb 2 = 0
  rw [List.getD_eq_getElem?_getD]
  cases hx : cs[c.val]? with
  | none => exact limb_zero 2
  | some a => exact h a (List.mem_of_getElem? hx)

/-! ## Cells of a block's lanes, plus bytes -/

/-- Lanes `2 a` and `2 a + 1` of `B` as a cell. -/
def lanePair (B : List UInt8) (a : ℕ) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane B (2 * a))) (K.ofLane (littleEndianLane B (2 * a + 1))) 0

@[simp] theorem lanePair_limb2 (B : List UInt8) (a : ℕ) : (lanePair B a).limb 2 = 0 := rfl

theorem cellByte_lanePair (B : List UInt8) (a : ℕ) {r : ℕ} (hr : r < 16) :
    cellByte (lanePair B a) r = B.getD (16 * a + r) 0 := by
  have hw : ∀ (l i : ℕ), i < 8 → (wordBytes (littleEndianLane B l)).getD i 0 = B.getD (8 * l + i) 0 :=
    fun l i hi ↦ by rw [getD_wordBytes _ hi, ← byteOf_lane B l hi]; rfl
  unfold cellByte lanePair
  by_cases h8 : r < 8
  · rw [show (⟨r / 8 % 2, by omega⟩ : Fin 3) = 0 from Fin.ext (by simp; omega)]
    simp only [LeanVM.Guest.Value.ofLimbs_limb0, K.toBytes, lane_ofLane]
    rw [hw _ _ (by omega)]; congr 1; omega
  · rw [show (⟨r / 8 % 2, by omega⟩ : Fin 3) = 1 from Fin.ext (by simp; omega)]
    simp only [LeanVM.Guest.Value.ofLimbs_limb1, K.toBytes, lane_ofLane]
    rw [hw _ _ (by omega)]; congr 1; omega

/-- **A block from its lanes and bytes added**: nine cells, cell `i` the lanes `2 i`, `2 i + 1` of
`B` plus the cell `deltas[i]`, hold the bytes of `B` XORed with those of `deltas`. -/
theorem block_of_pairs {B B' : List UInt8} {cells deltas : List E} (hlen : cells.length = 9)
    (hc : ∀ i < 9, cells.getD i 0 = lanePair B i + deltas.getD i 0) (hB' : B'.length = 136)
    (hx : ∀ j < 136, B'.getD j 0 = B.getD j 0 ^^^ (cellsBytes deltas).getD j 0) :
    (cellsBytes cells).take 136 = B' := by
  refine ext_getD (by simp [hlen, hB']) fun j hj ↦ ?_
  have hj' : j < 136 := by simpa [hlen] using hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj', ← List.getD_eq_getElem?_getD,
    getD_cellsBytes, hc _ (by omega), cellByte_add, cellByte_lanePair _ _ (by omega), hx j hj',
    getD_cellsBytes, show 16 * (j / 16) + j % 16 = j by omega]

theorem append_rep_rep (X : List UInt8) (a b : ℕ) :
    X ++ List.replicate a 0 ++ List.replicate b 0 = X ++ List.replicate (a + b) 0 := by
  rw [List.append_assoc, List.replicate_append_replicate]

theorem getD_replicate_zero (n i : ℕ) : (List.replicate n (0 : UInt8)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- Byte `j` of three lists' bytes. -/
theorem getD_append3 (X Y W : List UInt8) (j : ℕ) :
    (X ++ Y ++ W).getD j 0 = if j < X.length then X.getD j 0
      else if j < X.length + Y.length then Y.getD (j - X.length) 0
      else W.getD (j - X.length - Y.length) 0 := by
  split_ifs with h1 h2
  · rw [List.append_assoc, getD_append_left' h1]
  · rw [getD_append_left' (by simpa using h2), getD_append_right' (by omega)]
  · rw [getD_append_right' (by simpa using h2), List.length_append, Nat.sub_add_eq]

/-- **A padded block with bytes added**: the padded block of `A ‖ C ‖ Z` is that of
`0 ‖ C ‖ 0` with `A` and `Z` XORed in. -/
theorem padBlock_xor {A C Z : List UInt8} (h : (A ++ C ++ Z).length < 135) {j : ℕ} (hj : j < 136) :
    (padBlock (A ++ C ++ Z)).getD j 0 =
      (padBlock (List.replicate A.length 0 ++ C ++ List.replicate Z.length 0)).getD j 0 ^^^
        (A ++ List.replicate C.length 0 ++ Z).getD j 0 := by
  have hl : (List.replicate A.length 0 ++ C ++ List.replicate Z.length 0).length = (A ++ C ++ Z).length := by
    simp
  rw [padBlock_getD _ h hj, padBlock_getD _ (by rw [hl]; exact h) hj, hl, getD_append3, getD_append3,
    getD_append3]
  simp only [List.length_append, List.length_replicate, getD_replicate_zero] at h ⊢
  by_cases h1 : j < A.length
  · simp [h1, show j < A.length + C.length + Z.length by omega]
  by_cases h2 : j < A.length + C.length
  · simp [h1, h2, show j < A.length + C.length + Z.length by omega]
  by_cases h3 : j < A.length + C.length + Z.length
  · simp [h1, h2, h3]
  · simp [h1, h2, h3, List.getElem?_eq_none (show Z.length ≤ j - A.length - C.length by omega)]

/-! ## Byte facts of the schemes' digest inputs -/

@[simp] theorem length_le18 {n : ℕ} (x : BitVec (8 * n)) : (HashSig.littleEndianBytes n x).length = n := by
  simp [HashSig.littleEndianBytes]

/-- The zero randomizer's bytes. -/
theorem le18_zero : HashSig.littleEndianBytes 18 (0 : HashSig.Randomizer) = List.replicate 18 0 := by
  decide

/-- The zero index's big-endian bytes. -/
theorem be4_zero : HashSig.bigEndian 4 0 = List.replicate 4 0 := by decide

/-- leanXMSS's digest input: `R`, then `P ‖ root ‖ M'`, then `BE_32(e)`. -/
theorem digestInput_split (R : HashSig.Randomizer) (P : HashSig.PublicParameter) (root : HashSig.Digest)
    (M : HashSig.Message) (k : LeanXmss.LeafIndex) :
    LeanXmss.digestInputFields R P root M k = HashSig.littleEndianBytes 18 R ++
      (HashSig.littleEndianBytes 18 P ++ HashSig.littleEndianBytes 18 root ++ LeanXmss.framedMessage M) ++
      HashSig.bigEndian 4 k.val := by
  simp only [LeanXmss.digestInputFields, List.append_assoc]

theorem length_framedMessage (M : HashSig.Message) : (LeanXmss.framedMessage M).length = 64 := by
  simp [LeanXmss.framedMessage, LeanXmss.context]

theorem length_be4 (n : ℕ) : (HashSig.bigEndian 4 n).length = 4 := by
  simp [HashSig.bigEndian]

/-! ## leanXMSS's message digest -/

/-- The leanXMSS claim's block: the digest input with `R` and the index zero, padded. -/
def xBlock (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) : List UInt8 :=
  padBlock (LeanXmss.digestInputFields 0 pk.parameter pk.root M ⟨0, by decide⟩)

/-- **leanXMSS's digest row's block**: cells `0` to `8` the claim's block's lane pairs, cell `0`
plus `R`'s first sixteen bytes `r0`, cell `1` plus its last two `r1`, cell `7` plus the index's four
big-endian bytes at bytes `6` to `9` (`lb`), hold the digest input's padded block. -/
theorem xmssDigest_block (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (R : HashSig.Randomizer)
    (k : LeanXmss.LeafIndex) {cells : List E} {r0 r1 lb : E} (hlen : cells.length = 9)
    (hr0 : cellBytes r0 = (HashSig.littleEndianBytes 18 R).take 16)
    (hr1 : cellBytes r1 = (HashSig.littleEndianBytes 18 R).drop 16 ++ List.replicate 14 0)
    (hlb : cellBytes lb = List.replicate 6 0 ++ HashSig.bigEndian 4 k.val ++
      List.replicate 6 0)
    (hc : ∀ i < 9, cells.getD i 0 =
      lanePair (xBlock pk M) i + [r0, r1, 0, 0, 0, 0, 0, lb, 0].getD i 0) :
    (cellsBytes cells).take 136 = padBlock (LeanXmss.digestInputFields R pk.parameter pk.root M k) := by
  set Cm := HashSig.littleEndianBytes 18 pk.parameter ++ HashSig.littleEndianBytes 18 pk.root ++
    LeanXmss.framedMessage M
  have hCm : Cm.length = 100 := by simp [Cm, length_framedMessage, HashSig.littleEndianBytes]
  have hlenD : (HashSig.littleEndianBytes 18 R ++ Cm ++ HashSig.bigEndian 4 k.val).length = 122 := by
    simp [hCm, length_be4, HashSig.littleEndianBytes]
  have hD : (LeanXmss.digestInputFields R pk.parameter pk.root M k).length = 122 := by
    rw [digestInput_split]; exact hlenD
  have hle18 : (HashSig.littleEndianBytes 18 R).length = 18 := by simp [HashSig.littleEndianBytes]
  refine block_of_pairs hlen hc (by rw [length_padBlock _ (by rw [hD]; decide)]; rfl) fun j hj ↦ ?_
  rw [digestInput_split, padBlock_xor (by rw [hlenD]; omega) hj, xBlock, digestInput_split]
  rw [le18_zero, be4_zero, hle18, length_be4]
  congr 1
  have e : cellsBytes [r0, r1, 0, 0, 0, 0, 0, lb, 0] = HashSig.littleEndianBytes 18 R ++
      List.replicate 100 0 ++ HashSig.bigEndian 4 k.val ++ List.replicate 22 0 := by
    have z : cellBytes (0 : E) = List.replicate 16 0 := rfl
    simp only [cellsBytes_cons, cellsBytes_nil, hr0, hr1, hlb, z, List.append_nil]
    simp only [← List.append_assoc, List.take_append_drop, append_rep_rep]
  rw [e, hCm]
  set X := HashSig.littleEndianBytes 18 R ++ List.replicate 100 0 ++
    HashSig.bigEndian 4 k.val with hX
  have hXl : X.length = 122 := by simp [hX, hle18, length_be4]
  by_cases h122 : j < 122
  · rw [getD_append_left' (l := X) (by omega)]
  · rw [getD_append_right' (l := X) (by omega), getD_of_length_le (l := X) (by omega),
      getD_replicate_zero]

/-! ## The randomizer and the index's bytes -/

/-- Byte `i < 18` of a number's 18 bytes. -/
theorem toNat_byte144 (N : Nat) {i : Nat} (hi : i < 18) :
    (UInt8.ofBitVec (@BitVec.extractLsb' (8 * 18) (8 * i) 8 (BitVec.ofNat (8 * 18) N))).toNat =
      N / 256 ^ i % 256 := by
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  interval_cases i <;> omega

/-- The randomizer 18 bytes spell. -/
def rOf (v : List UInt8) : HashSig.Randomizer := HashSig.ofLittleEndianBytes 18 v

/-- **18 bytes read as a randomizer and written back** are the bytes. -/
theorem le18_rOf (v : List UInt8) (hv : v.length = 18) : HashSig.littleEndianBytes 18 (rOf v) = v := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes, hv])
  intro i h1 h2
  simp only [HashSig.littleEndianBytes, List.length_ofFn] at h1
  simp only [HashSig.littleEndianBytes, rOf, HashSig.ofLittleEndianBytes, List.getElem_ofFn]
  apply UInt8.toNat_inj.mp
  refine (toNat_byte144 _ h1).trans ?_
  rw [foldr_div_mod, List.getD_eq_getElem _ _ (by omega)]

/-- The leaf index four bytes spell, `b0` the least significant. -/
def idxOf (b0 b1 b2 b3 : ℕ) : ℕ := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

theorem idxOf_lt {b0 b1 b2 b3 : ℕ} (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) : idxOf b0 b1 b2 b3 < LeanXmss.lifetime := by
  simp only [idxOf, LeanXmss.lifetime, LeanXmss.logLifetime]; omega

/-- The bytes of a word of two low bytes: `R`'s last two at cell `1`'s bytes `0` and `1`. -/
theorem cellBytes_word2 {b0 b1 : ℕ} (hb0 : b0 < 256) (hb1 : b1 < 256) :
    cellBytes (word (b0 + 256 * b1) 0) = [UInt8.ofNat b0, UInt8.ofNat b1] ++ List.replicate 14 0 := by
  have e := toBytes_byteNum (bs := [b0, b1, 0, 0, 0, 0, 0, 0]) rfl (by simp; omega)
  have e0 := toBytes_byteNum (bs := [0, 0, 0, 0, 0, 0, 0, 0]) rfl (by simp)
  simp only [byteNum] at e e0
  show K.toBytes (K.ofBits (b0 + 256 * b1)) ++ K.toBytes (K.ofBits 0) = _
  rw [show b0 + 256 * b1 = b0 + 256 * (b1 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 *
    (0 + 256 * (0 + 256 * 0))))))) by omega, e, show (0 : ℕ) = 0 + 256 * (0 + 256 * (0 + 256 *
    (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * 0))))))) from rfl, e0]
  rfl

/-- **The leaf index's bytes in cell `7`**: `BE_32(e)` at bytes `6` to `9`, `e`'s bytes `b0` (least
significant) to `b3`. -/
theorem cellBytes_leafBytes {b0 b1 b2 b3 : ℕ} (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) :
    cellBytes (word (2 ^ 56 * b2 + 2 ^ 48 * b3) (2 ^ 8 * b0 + b1)) =
      List.replicate 6 0 ++ HashSig.bigEndian 4 (idxOf b0 b1 b2 b3) ++
        List.replicate 6 0 := by
  have e := toBytes_byteNum (bs := [0, 0, 0, 0, 0, 0, b3, b2]) rfl (by simp; omega)
  have e' := toBytes_byteNum (bs := [b1, b0, 0, 0, 0, 0, 0, 0]) rfl (by simp; omega)
  simp only [byteNum] at e e'
  show K.toBytes (K.ofBits (2 ^ 56 * b2 + 2 ^ 48 * b3)) ++ K.toBytes (K.ofBits (2 ^ 8 * b0 + b1)) = _
  rw [show 2 ^ 56 * b2 + 2 ^ 48 * b3 = 0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 *
    (0 + 256 * (b3 + 256 * (b2 + 256 * 0))))))) by omega, e,
    show 2 ^ 8 * b0 + b1 = b1 + 256 * (b0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 * (0 + 256 *
      (0 + 256 * (0 + 256 * 0))))))) by omega, e', bigEndian_four]
  simp only [List.map_cons, List.map_nil, List.replicate, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    apply UInt8.toNat_inj.mp <;> simp only [Nat.toUInt8, toNat_uint8_ofNat, idxOf] <;> omega

/-- A lane of bytes, from its bytes. -/
theorem leLane_eq_of_bytes (B : List UInt8) (l : ℕ) (w : UInt64)
    (h : ∀ r < 8, B.getD (8 * l + r) 0 = byteOf w r) : littleEndianLane B l = w :=
  eq_of_bytes fun r hr ↦ by rw [byteOf_lane B l hr, h r hr]

/-- **A short message's padded block ends with `CLOSE`**: its lanes `16`, `17` are `(2^63, 0)`. -/
theorem lanePair_padBlock_close {d : List UInt8} (hd : d.length < 128) :
    lanePair (padBlock d) 8 = word (2 ^ 63) 0 := by
  have h16 : littleEndianLane (padBlock d) 16 = 0x8000000000000000 := by
    refine leLane_eq_of_bytes _ _ _ fun r hr ↦ ?_
    rw [padBlock_getD _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    interval_cases r <;> decide
  have h17 : littleEndianLane (padBlock d) 17 = 0 := by
    refine leLane_eq_of_bytes _ _ _ fun r hr ↦ ?_
    rw [getD_of_length_le (by rw [length_padBlock _ (by simp only [rate]; omega)]; simp only [rate]; omega),
      byteOf_zero]
  simp only [lanePair, show 2 * 8 = 16 from rfl, show 2 * 8 + 1 = 17 from rfl, h16, h17]
  rfl

/-- **A padded block whose first sixteen bytes are zero** has a zero first lane pair. -/
theorem lanePair_padBlock_zero {d : List UInt8} (hd : d.length < 135) (hz : ∀ j < 16, d.getD j 0 = 0)
    (h16 : 16 ≤ d.length) : lanePair (padBlock d) 0 = 0 := by
  have hl : ∀ l < 2, littleEndianLane (padBlock d) l = 0 := fun l hl ↦
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [padBlock_getD _ hd (by omega), ite_eq_left (by omega), hz _ (by omega), byteOf_zero]
  simp only [lanePair, show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, hl 0 (by omega),
    hl 1 (by omega)]
  rfl

theorem length_digestInput (R : HashSig.Randomizer) (P : HashSig.PublicParameter)
    (root : HashSig.Digest) (M : HashSig.Message) (k : LeanXmss.LeafIndex) :
    (LeanXmss.digestInputFields R P root M k).length = 122 := by
  simp [LeanXmss.digestInputFields, length_framedMessage, HashSig.littleEndianBytes, HashSig.bigEndian]

theorem xBlock_zero (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) :
    lanePair (xBlock pk M) 0 = 0 := by
  refine lanePair_padBlock_zero (by rw [length_digestInput]; omega) (fun j hj ↦ ?_)
    (by rw [length_digestInput]; omega)
  rw [digestInput_split, le18_zero, List.append_assoc,
    getD_append_left' (by simp; omega)]
  exact getD_replicate_zero _ _

theorem xBlock_close (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) :
    lanePair (xBlock pk M) 8 = word (2 ^ 63) 0 :=
  lanePair_padBlock_close (by rw [length_digestInput]; omega)

/-- Bytes `56` to `81` of the leanXMSS claim's block: the context's, inside `M'`. -/
theorem xBlock_getD_ctx (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) {j : ℕ} (h1 : 56 ≤ j)
    (h2 : j < 82) : (xBlock pk M).getD j 0 = LeanXmss.context.getD (j - 56) 0 := by
  have h0 : (HashSig.littleEndianBytes 18 (0 : HashSig.Randomizer)).length = 18 := by
    simp [HashSig.littleEndianBytes]
  have hP : (HashSig.littleEndianBytes 18 pk.parameter).length = 18 := by simp [HashSig.littleEndianBytes]
  have hr : (HashSig.littleEndianBytes 18 pk.root).length = 18 := by simp [HashSig.littleEndianBytes]
  have hCm : (HashSig.littleEndianBytes 18 pk.parameter ++ HashSig.littleEndianBytes 18 pk.root ++
      LeanXmss.framedMessage M).length = 100 := by simp [hP, hr, length_framedMessage]
  have hc : LeanXmss.context.length = 26 := rfl
  rw [xBlock, padBlock_getD _ (by rw [length_digestInput]; omega) (by omega),
    length_digestInput, ite_eq_left (by omega), digestInput_split,
    getD_append3, ite_eq_right (by rw [h0]; omega), ite_eq_left (by rw [h0, hCm]; omega), h0,
    getD_append3, ite_eq_right (by rw [hP]; omega), ite_eq_right (by rw [hP, hr]; omega), hP, hr,
    LeanXmss.framedMessage, getD_append3]
  simp only [List.length_cons, List.length_nil, hc]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show j - 18 - 18 - 18 - (0 + 1 + 1) = j - 56 by omega]

/-- **leanXMSS's frame cell**: the guest's constant `LX_FRAME` is the claim's block's lanes `8` and
`9`, the context's bytes `8` to `23`, whatever the key and the message. -/
theorem xmss_frame (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) :
    wordN 65569343244189582497821518767385046586 = lanePair (xBlock pk M) 4 := by
  have h8 : littleEndianLane (xBlock pk M) 8 =
      UInt64.ofNat (65569343244189582497821518767385046586 % 2 ^ 64) :=
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [xBlock_getD_ctx pk M (by omega) (by omega)]
      interval_cases r <;> decide
  have h9 : littleEndianLane (xBlock pk M) 9 =
      UInt64.ofNat (65569343244189582497821518767385046586 / 2 ^ 64) :=
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [xBlock_getD_ctx pk M (by omega) (by omega)]
      interval_cases r <;> decide
  simp only [lanePair, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl, h8, h9]
  rfl

/-! ## leanXMSS's digest row -/

/-- **leanXMSS's digest row** (`verify_lean_xmss`): one fresh even row over `rand[0]`, the claim's
cell `2` plus `R`'s last two bytes, the claim's cells `3`, `4`, the frame cell, the claim's cells
`5`, `6`, cell `7` plus the leaf index's bytes, and `CLOSE`, writing its value at byte `0`: the
claim's cells and the frame cell the claim's block's lane pairs, the written value is the message
digest of the randomizer `rand[0] ‖ b0 ‖ b1` at the index the bytes `B0..B3` spell. -/
theorem xmssDigest_row (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message)
    {o0 o1 r0 F c2 c3 c4 c5 c6 c7 : E} {b0 b1 B0 B1 B2 B3 : ℕ} (hb0 : b0 < 256) (hb1 : b1 < 256)
    (hB0 : B0 < 256) (hB1 : B1 < 256) (hB2 : B2 < 256) (hB3 : B3 < 256)
    (hc2 : c2 = lanePair (xBlock pk M) 1) (hc3 : c3 = lanePair (xBlock pk M) 2)
    (hc4 : c4 = lanePair (xBlock pk M) 3) (hF : F = lanePair (xBlock pk M) 4)
    (hc5 : c5 = lanePair (xBlock pk M) 5) (hc6 : c6 = lanePair (xBlock pk M) 6)
    (hc7 : c7 = lanePair (xBlock pk M) 7)
    (h : KeccakHolds (.mk { outTwo := true, place := some 0 })
      ([r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F, c5, c6, c7 + word (2 ^ 56 * B2 + 2 ^ 48 * B3) (2 ^ 8 * B0 + B1),
        word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) [o0, o1]) :
    slotValue o0 o1 = HashSig.littleEndianBytes 18
      (Id.run (LeanXmss.Fields.messageDigest (m := Id) keccakF1600 pk.parameter pk.root
        ⟨idxOf B0 B1 B2 B3, idxOf_lt hB0 hB1 hB2 hB3⟩ M
        (rOf (cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1])))) := by
  have hw := ((freshRow (f := .mk { outTwo := true, place := some 0 }) (by decide) (by decide)
    (by intro c hc; fin_cases c <;> first | rfl | (simp at hc))).mp h).2.2
  have hp := ((keccakWrites_placed (c := 0) (by decide)).mp hw).2.2
  set R := rOf (cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1])
  have hR : HashSig.littleEndianBytes 18 R = cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1] :=
    le18_rOf _ (by simp)
  have hblk := xmssDigest_block pk M R ⟨idxOf B0 B1 B2 B3, idxOf_lt hB0 hB1 hB2 hB3⟩
    (cells := [r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F, c5, c6,
      c7 + word (2 ^ 56 * B2 + 2 ^ 48 * B3) (2 ^ 8 * B0 + B1), word (2 ^ 63) 0])
    (r1 := word (b0 + 256 * b1) 0) (lb := word (2 ^ 56 * B2 + 2 ^ 48 * B3) (2 ^ 8 * B0 + B1)) rfl
    (by rw [hR, List.take_left' (by simp)]) (by rw [hR, List.drop_left' (by simp), cellBytes_word2 hb0 hb1])
    (cellBytes_leafBytes hB0 hB1 hB2 hB3) (by
      intro i hi
      interval_cases i
      · show r0 = _; rw [xBlock_zero, zero_add]; rfl
      · rw [hc2]; rfl
      · rw [hc3]; exact (add_zero _).symm
      · rw [hc4]; exact (add_zero _).symm
      · rw [hF]; exact (add_zero _).symm
      · rw [hc5]; exact (add_zero _).symm
      · rw [hc6]; exact (add_zero _).symm
      · rw [hc7]; rfl
      · show word (2 ^ 63) 0 = _; rw [xBlock_close]; exact (add_zero _).symm)
  show placedBytes 0 o0 o1 = _
  rw [le18_messageDigest, ← hblk, show (136 : ℕ) = rate from rfl, xorRate_take]
  exact hp

/-! ## leanSPHINCS's `H_msg` -/

/-- The leanSPHINCS claim's block: `H_msg`'s input with `R` zero, padded. -/
def spBlock (P root M : List UInt8) : List UInt8 :=
  padBlock (Sphincs.OverPermutation.messageDigestInput (List.replicate 18 0) P root M)

theorem length_messageFrame : (HashSig.frame Sphincs.contextString).length = 42 := rfl

/-- **`H_msg`'s row block**: cells `0` to `8` the claim's block's lane pairs, cell `0` plus `R`'s
first sixteen bytes `r0`, cell `1` plus its last two `r1`, hold `H_msg`'s input's padded block. -/
theorem sphincsDigest_block {P root M R : List UInt8} (hP : P.length = 18) (hroot : root.length = 18)
    (hM : M.length = 36) (hR : R.length = 18) {cells : List E} {r0 r1 : E} (hlen : cells.length = 9)
    (hr0 : cellBytes r0 = R.take 16) (hr1 : cellBytes r1 = R.drop 16 ++ List.replicate 14 0)
    (hc : ∀ i < 9, cells.getD i 0 = lanePair (spBlock P root M) i + [r0, r1, 0, 0, 0, 0, 0, 0, 0].getD i 0) :
    (cellsBytes cells).take 136 = padBlock (Sphincs.OverPermutation.messageDigestInput R P root M) := by
  set Cm := P ++ root ++ HashSig.frame Sphincs.contextString ++ M
  have hCm : Cm.length = 114 := by simp [Cm, hP, hroot, hM, length_messageFrame]
  have e1 : Sphincs.OverPermutation.messageDigestInput R P root M = R ++ Cm ++ [] := by
    simp [Sphincs.OverPermutation.messageDigestInput, Cm, List.append_assoc]
  have e0 : Sphincs.OverPermutation.messageDigestInput (List.replicate 18 0) P root M =
      List.replicate R.length 0 ++ Cm ++ List.replicate ([] : List UInt8).length 0 := by
    simp [Sphincs.OverPermutation.messageDigestInput, Cm, List.append_assoc, hR]
  have hD : (R ++ Cm ++ []).length = 132 := by simp [hR, hCm]
  refine block_of_pairs hlen hc (by rw [e1, length_padBlock _ (by rw [hD]; decide)]; rfl) fun j hj ↦ ?_
  rw [e1, padBlock_xor (by rw [hD]; omega) hj, spBlock, e0]
  congr 1
  have e : cellsBytes [r0, r1, 0, 0, 0, 0, 0, 0, 0] = R ++ List.replicate 126 0 := by
    have z : cellBytes (0 : E) = List.replicate 16 0 := rfl
    simp only [cellsBytes_cons, cellsBytes_nil, hr0, hr1, z, List.append_nil]
    simp only [← List.append_assoc, List.take_append_drop, append_rep_rep]
  rw [e, hCm]
  simp only [List.append_nil]
  by_cases hj18 : j < R.length
  · rw [getD_append_left' hj18, getD_append_left' hj18]
  · rw [getD_append_right' (by omega), getD_append_right' (by omega), getD_replicate_zero,
      getD_replicate_zero]

/-- **leanSPHINCS's `H_msg` row** (`verify_lean_sphincs`): one fresh even row over `rand[0]`, the
claim's cell `2` plus `R`'s last two bytes, the claim's cells `3`, `4`, the frame's two cells, the
claim's cells `5` to `7`, writing its two digest cells: they hold Keccak-256 of `H_msg`'s input for
the randomizer `rand[0] ‖ b0 ‖ b1`. -/
theorem sphincsDigest_row {P root M : List UInt8} (hP : P.length = 18) (hroot : root.length = 18)
    (hM : M.length = 36) {o0 o1 r0 c2 c3 c4 F0 F1 c5 c6 c7 : E} {b0 b1 : ℕ} (hb0 : b0 < 256)
    (hb1 : b1 < 256)
    (hc2 : c2 = lanePair (spBlock P root M) 1) (hc3 : c3 = lanePair (spBlock P root M) 2)
    (hc4 : c4 = lanePair (spBlock P root M) 3) (hF0 : F0 = lanePair (spBlock P root M) 4)
    (hF1 : F1 = lanePair (spBlock P root M) 5) (hc5 : c5 = lanePair (spBlock P root M) 6)
    (hc6 : c6 = lanePair (spBlock P root M) 7) (hc7 : c7 = lanePair (spBlock P root M) 8)
    (h : KeccakHolds (.mk { outTwo := true })
      ([r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F0, F1, c5, c6, c7] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0])
      [o0, o1]) :
    (o0, o1) = digestHalves (keccak256
      (Sphincs.OverPermutation.messageDigestInput (cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1]) P root M)) := by
  have hw := ((freshRow (f := .mk { outTwo := true }) (by decide) (by decide)
    (by intro c hc; fin_cases c <;> first | rfl | (simp at hc))).mp h).2.2
  set R := cellBytes r0 ++ [UInt8.ofNat b0, UInt8.ofNat b1]
  have hRl : R.length = 18 := by simp [R]
  have hz : lanePair (spBlock P root M) 0 = 0 := by
    refine lanePair_padBlock_zero (by simp [Sphincs.OverPermutation.messageDigestInput, hP, hroot, hM, length_messageFrame])
      (fun j hj ↦ ?_) (by simp [Sphincs.OverPermutation.messageDigestInput, hP, hroot, hM, length_messageFrame])
    simp only [Sphincs.OverPermutation.messageDigestInput, List.append_assoc]
    rw [getD_append_left' (by simp; omega)]
    exact getD_replicate_zero _ _
  have hblk := sphincsDigest_block hP hroot hM hRl
    (cells := [r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F0, F1, c5, c6, c7])
    (r1 := word (b0 + 256 * b1) 0) rfl (by rw [List.take_left' (by simp)])
    (by rw [List.drop_left' (by simp), cellBytes_word2 hb0 hb1]) (by
      intro i hi
      interval_cases i
      · show r0 = _; rw [hz, zero_add]; rfl
      · rw [hc2]; rfl
      · rw [hc3]; exact (add_zero _).symm
      · rw [hc4]; exact (add_zero _).symm
      · rw [hF0]; exact (add_zero _).symm
      · rw [hF1]; exact (add_zero _).symm
      · rw [hc5]; exact (add_zero _).symm
      · rw [hc6]; exact (add_zero _).symm
      · rw [hc7]; exact (add_zero _).symm)
  have hlenI : (Sphincs.OverPermutation.messageDigestInput R P root M).length < 136 := by
    simp [Sphincs.OverPermutation.messageDigestInput, hRl, hP, hroot, hM, length_messageFrame]
  have hO : keccakF1600 (xorRate zeroState (cellsBytes ([r0, c2 + word (b0 + 256 * b1) 0, c3, c4, F0, F1,
      c5, c6, c7]))) = keccakF1600 (xorRate zeroState (padBlock (Sphincs.OverPermutation.messageDigestInput R P root M))) := by
    rw [← hblk, show (136 : ℕ) = rate from rfl, xorRate_take]
  rw [keccak256_one _ hlenI, ← hO]
  have h1 := hw.first (by decide) (by decide)
  have h2 := hw.second (by decide) (by decide) (by decide)
  exact Prod.ext h1 h2

/-- Bytes `54` to `95` of the leanSPHINCS claim's block: the message's frame. -/
theorem spBlock_getD_frame {P root M : List UInt8} (hP : P.length = 18) (hroot : root.length = 18)
    (hM : M.length = 36) {j : ℕ} (h1 : 54 ≤ j) (h2 : j < 96) :
    (spBlock P root M).getD j 0 = (HashSig.frame Sphincs.contextString).getD (j - 54) 0 := by
  have hl : (Sphincs.OverPermutation.messageDigestInput (List.replicate 18 0) P root M).length = 132 := by
    simp [Sphincs.OverPermutation.messageDigestInput, hP, hroot, hM, length_messageFrame]
  rw [spBlock, padBlock_getD _ (by rw [hl]; omega) (by omega), hl, ite_eq_left (by omega),
    Sphincs.OverPermutation.messageDigestInput, getD_append3]
  have hX : (List.replicate 18 (0 : UInt8) ++ P ++ root).length = 54 := by simp [hP, hroot]
  rw [hX, ite_eq_right (by omega), ite_eq_left (by rw [length_messageFrame]; omega)]

/-- **leanSPHINCS's first frame cell** `SP_FRAME_0`: the claim's block's lanes `8` and `9`. -/
theorem sphincs_frame0 {P root M : List UInt8} (hP : P.length = 18) (hroot : root.length = 18)
    (hM : M.length = 36) :
    wordN 77386989878627693879942514752860930894 = lanePair (spBlock P root M) 4 := by
  have h8 : littleEndianLane (spBlock P root M) 8 =
      UInt64.ofNat (77386989878627693879942514752860930894 % 2 ^ 64) :=
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [spBlock_getD_frame hP hroot hM (by omega) (by omega)]
      interval_cases r <;> decide
  have h9 : littleEndianLane (spBlock P root M) 9 =
      UInt64.ofNat (77386989878627693879942514752860930894 / 2 ^ 64) :=
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [spBlock_getD_frame hP hroot hM (by omega) (by omega)]
      interval_cases r <;> decide
  simp only [lanePair, show 2 * 4 = 8 from rfl, show 2 * 4 + 1 = 9 from rfl, h8, h9]
  rfl

/-- **leanSPHINCS's second frame cell** `SP_FRAME_1`: the claim's block's lanes `10` and `11`. -/
theorem sphincs_frame1 {P root M : List UInt8} (hP : P.length = 18) (hroot : root.length = 18)
    (hM : M.length = 36) :
    wordN 64073984309149614355548812886312104299 = lanePair (spBlock P root M) 5 := by
  have h10 : littleEndianLane (spBlock P root M) 10 =
      UInt64.ofNat (64073984309149614355548812886312104299 % 2 ^ 64) :=
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [spBlock_getD_frame hP hroot hM (by omega) (by omega)]
      interval_cases r <;> decide
  have h11 : littleEndianLane (spBlock P root M) 11 =
      UInt64.ofNat (64073984309149614355548812886312104299 / 2 ^ 64) :=
    leLane_eq_of_bytes _ _ _ fun r hr ↦ by
      rw [spBlock_getD_frame hP hroot hM (by omega) (by omega)]
      interval_cases r <;> decide
  simp only [lanePair, show 2 * 5 = 10 from rfl, show 2 * 5 + 1 = 11 from rfl, h10, h11]
  rfl

/-- **`R`'s last two bytes as the guest adds them**: `byte_value(b0) + byte_value(b1) · x^8` is the
word of the two bytes. -/
theorem rand_bytes_word {b0 b1 : ℕ} (hb0 : b0 < 256) (hb1 : b1 < 256) (c : E) :
    c + word b0 0 + word b1 0 * word (2 ^ 8) 0 = c + word (b0 + 256 * b1) 0 := by
  have hm : word b1 0 * word (2 ^ 8) 0 = word (2 ^ 8 * b1) 0 := by
    rw [show word b1 0 = ofK (K.ofBits b1) from rfl, show word (2 ^ 8) 0 = ofK (K.ofBits (2 ^ 8)) from rfl,
      ← ofK_mul, mul_comm, LeanVM.Guest.Value.ofBits_two_pow_mul (by omega)]
    rfl
  rw [add_assoc, hm]
  congr 1
  rw [show word b0 0 = ofK (K.ofBits b0) from rfl, show word (2 ^ 8 * b1) 0 = ofK (K.ofBits (2 ^ 8 * b1)) from rfl,
    ← ofK_add, ← K.ofBits_xor, Nat.xor_comm, LeanVM.Guest.Value.two_pow_mul_xor (by omega)]
  show ofK _ = ofK _
  congr 2
  omega

end
end LeanVM.Guest.B1.Sig
