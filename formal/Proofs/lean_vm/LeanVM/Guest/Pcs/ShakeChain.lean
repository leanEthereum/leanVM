/-
  LeanVM.Guest.Pcs.ShakeChain

  SHAKE256-320 over Keccak-f[1600] as `absorbChunks` of its padded message, and a chain of `KECCAK`
  atoms over cells that hold the padded message.
-/

module

public import LeanVM.Protocol.Pcs.Shake
public import LeanVM.Guest.Value.KeccakSponge

/-!
# SHAKE256-320 as a chain of `KECCAK`s

A chain of `KECCAK` atoms over message cells is `absorbChunks` of the cells' bytes, with no padding
(`chain_absorb`, `Value/KeccakSponge.lean`). SHAKE256's padding is not the compiler's: a program
writes it as data, in cells that hold `shakePadBytes` of the message.

* `shake256_320`: SHAKE256-320 over Keccak-f[1600];
* `shake256_320_eq_absorbChunks`, `shake256_320_append`: it is `absorbChunks` of the padded message
  from the zero state, or from the state after a prefix of whole blocks;
* **`shake_chain`**: a chain over cells whose bytes are the padded message computes it;
* `shake256_320_pair`: a node's hash is Keccak-f[1600] of `pairBlock`;
* `digest320Of_cells`: a digest's five words in a state's cells, in the even layout.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Guest.Value.Keccak

/-- **SHAKE256-320** over Keccak-f[1600]. -/
def shake256_320 (data : Bytes) : Digest320 :=
  Id.run (shake256_320With (fun s ↦ pure (keccakF1600 s)) data)

/-- `absorbChunksWith` over Keccak-f[1600] in `Id` is `absorbChunks`. -/
theorem absorbChunksWith_keccakF : ∀ (n : ℕ) (state : KeccakState) (bytes : Bytes),
    absorbChunksWith (m := Id) (fun s ↦ pure (keccakF1600 s)) n state bytes =
      absorbChunks n state bytes
  | 0, _, _ => rfl
  | n + 1, _, _ => absorbChunksWith_keccakF n _ _

/-- **SHAKE256-320 is `absorbChunks` of the padded message from the zero state**, read to its first
five lanes. -/
theorem shake256_320_eq_absorbChunks (data : Bytes) :
    shake256_320 data =
      digest320Of (absorbChunks (data.length / rate + 1) zeroState (shakePadBytes data)) := by
  rw [shake256_320, shake256_320With_eq_absorbChunksWith, absorbChunksWith_keccakF]
  rfl

/-- **SHAKE256-320 after a prefix of whole blocks**: the prefix's blocks, then the padded rest. -/
theorem shake256_320_append (pre data : Bytes) (n : ℕ) (h : pre.length = rate * n) :
    shake256_320 (pre ++ data) =
      digest320Of (absorbChunks (data.length / rate + 1) (absorbChunks n zeroState pre)
        (shakePadBytes data)) := by
  have hl : (pre ++ data).length / rate = n + data.length / rate := by
    rw [List.length_append, h, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by simp [rate]), Nat.add_comm]
  rw [shake256_320_eq_absorbChunks, hl, shakePadBytes, padBytesWith_append _ pre data n h,
    Nat.add_assoc, absorbChunks_append _ _ _ _ _ h]

/-- **A chain of `KECCAK`s over cells that hold the padded message computes SHAKE256-320.** The
message `data` is absorbed after `pre`, whole blocks the chain's first block continues (the zero
state for `pre = []`); the chain is `chain_absorb`'s, `data.length / 136 + 1` blocks over cells whose
bytes are `shakePadBytes data`. The digest of its last output is SHAKE256-320 of `pre ++ data`. -/
theorem shake_chain {cells : List E} {pre data : Bytes} {n : ℕ} {O : ℕ → KeccakState}
    (hpre : pre.length = rate * n)
    (hcells : (cellsBytes cells).take (rate * (data.length / rate + 1)) = shakePadBytes data)
    (hO : ∀ k < data.length / rate + 1,
      O k = absorbBlock (chainPrev (absorbChunks n zeroState pre) O k)
        (blockBytes (inLayout k) (cells.drop (17 * k / 2)))) :
    digest320Of (O (data.length / rate)) = shake256_320 (pre ++ data) := by
  have hlast := chain_last hO (Nat.succ_pos _)
  rw [Nat.add_sub_cancel, ← absorbChunks_take, hcells] at hlast
  rw [hlast, shake256_320_append _ _ _ hpre]

/-- **A node's hash is Keccak-f[1600] of `pairBlock`**, read to its first five lanes. -/
theorem shake256_320_pair (left right : Digest320) :
    shake256_320 (digestBytes left ++ digestBytes right) =
      digest320Of (keccakF1600 (pairBlock left right)) :=
  hashPairWith_eq (M := Id) (fun s ↦ pure (keccakF1600 s)) left right

/-- **A digest's five words in a state's cells**, in the even layout: the two limbs of cells `0`
and `1`, and limb `0` of cell `2`. -/
theorem digest320Of_cells (state : KeccakState) :
    digest320Of state =
      #v[((cellsOfState state false 0).limb 0).lane, ((cellsOfState state false 0).limb 1).lane,
        ((cellsOfState state false 1).limb 0).lane, ((cellsOfState state false 1).limb 1).lane,
        ((cellsOfState state false 2).limb 0).lane] := by
  simp only [digest320Of, cellsOfState, cellLanes]
  rfl

end LeanPcs

end
