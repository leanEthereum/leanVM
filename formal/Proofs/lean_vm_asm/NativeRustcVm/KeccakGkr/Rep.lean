module

public import NativeRustcVm.Arrays.Read
public import NativeVm.Model.KeccakGkr

/-!
# `keccak_phase`'s working areas in memory

The crate's structs of `keccak_gkr.rs` (`#[repr(C)]`, offsets local to the crate's layout test):

- `KeccakOutW` (`KeccakOutAt`, 2408 bytes): `q_keccak`'s point, a `Buf<EW, 36>` at `0`, and its
  64 slices from byte `872`. Ring switching and the WHIR basis read it.
- `KeccakClaimW` (`ClaimAt`, 1144 bytes): a model `KeccakClaimW` but its bit weights: the value at
  `0`, the instance weights `mu`, a `Buf<EW, 16>` at `24`, the point, a `Buf<EW, 30>` at `416`.
- `KeccakScratch` (`scratchBytes`): the first claim's bit weights at `0`, the running claim's at
  `38400`, a layer's weights before the transpose at `76800`, `linear_transpose`'s `g` at `115200`
  and columns at `153600`, the local equality kernel at `161280`, two opening rows at `rowsOff`,
  and the words' weights at `wordWeightsOff`. A claim's bit weights are 1600 elements end to end
  (`WeightsAt`).
-/

namespace NativeRustcVm.KeccakGkr

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The address `n` bytes past `a`. -/
abbrev off (a : BitVec 64) (n : Nat) : BitVec 64 := a + BitVec.ofNat 64 n

/-! ## `KeccakOutW` -/

/-- `POINT_CAP`: a column claim's point. -/
def outPointCap : Nat := 36

/-- The offset of `KeccakOutW.slices`. -/
def slicesOff : Nat := 872

/-- `KeccakOutW`'s bytes. -/
def outBytes : Nat := 2408

/-- **`KeccakOutW`** at `p` holds `q_keccak`'s point and its 64 slices (`verifyKeccak`'s results). -/
def KeccakOutAt (d : Mem 64) (p : BitVec 64) (point slices : Array EW) : Prop :=
  BufEWAt d p outPointCap point.toList ∧ slices.size = 64 ∧ EWsAt d (off p slicesOff) slices.toList

/-! ## `KeccakClaimW` -/

/-- `MU`: the instance weights' capacity. -/
def muCap : Nat := 16

/-- `CLAIM_POINT_CAP`: a claim's point. -/
def claimPointCap : Nat := 30

/-- The offsets of `KeccakClaimW.mu` and `KeccakClaimW.point`. -/
def muOff : Nat := 24
/-- The offset of `KeccakClaimW.point`. -/
def pointOff : Nat := 416

/-- `KeccakClaimW`'s bytes. -/
def claimBytes : Nat := 1144

/-- **A claim but its bit weights** at `p`: the value, the instance weights, the point. -/
def ClaimAt (d : Mem 64) (p : BitVec 64) (c : KeccakClaimW) : Prop :=
  EWAt d p c.value ∧ BufEWAt d (off p muOff) muCap c.mu.toList ∧
    BufEWAt d (off p pointOff) claimPointCap c.point.toList

/-- A claim's bit weights at `p`: its 1600 elements. -/
def WeightsAt (d : Mem 64) (p : BitVec 64) (c : KeccakClaimW) : Prop :=
  c.weights.size = keccakBits ∧ EWsAt d p c.weights.toList

/-! ## `KeccakScratch` -/

/-- The bytes of 1600 elements. -/
def weightsBytes : Nat := 38400

/-- The offsets of `KeccakScratch`'s fields. -/
def firstWeightsOff : Nat := 0
/-- `KeccakScratch.weights`. -/
def weightsOff : Nat := 38400
/-- `KeccakScratch.layer_weights`. -/
def layerWeightsOff : Nat := 76800
/-- `KeccakScratch.g`. -/
def gOff : Nat := 115200
/-- `KeccakScratch.columns`. -/
def columnsOff : Nat := 153600
/-- `KeccakScratch.eq`. -/
def eqOff : Nat := 161280
/-- `KeccakScratch.rows`. -/
def rowsOff : Nat := 162816

/-- The bytes of the two opening rows. -/
def rowsBytes : Nat := 3072

/-- `KeccakScratch.word_weights`: the output words' weights, then the input words'. -/
def wordWeightsOff : Nat := rowsOff + rowsBytes

/-- `KeccakScratch`'s bytes. -/
def scratchBytes : Nat := 169776

/-- The slot weights' rows end to end. -/
def rowsFlat (rows : Array (Array EW)) : List EW := rows.toList.flatMap (·.toList)

end

end NativeRustcVm.KeccakGkr
