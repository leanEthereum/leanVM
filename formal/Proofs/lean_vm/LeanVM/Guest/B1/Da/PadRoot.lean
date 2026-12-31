/-
  LeanVM.Guest.B1.Da.PadRoot

  The levels of the zero codeword's blob tree, by kernel evaluation.
-/

module

public import LeanVM.Guest.LeanPcs.ShakeChain
import LeanVM.Core.Value.KeccakEval
import Mathlib.Data.List.Basic
import Mathlib.Tactic.IntervalCases

/-!
# The padding blob's tree

`daPadLevel k` is level `k` of the tree over `128` copies of the zero cell's digest, the root at
level `7`: the zero cell's `2048` bytes hashed (`daPadLevel_zero`, fifteen zero blocks and one
padded block), and each level the node of two copies of the one below (`daPadLevel_pair`, one
permutation). Both are checked by `decide +kernel` over the sponge on natural numbers
(`Core/Value/KeccakEval.lean`), in this module of its own so that an edit elsewhere does not check
them again (`Nodes.lean` reads them).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Core.Value.KeccakEval
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Core.Value.Keccak
open _root_.LeanPcs (Digest320 shakePadBytes)

@[expose] public section

/-! ## By evaluation -/

/-- A state's digest, by evaluation: its first five lanes as natural numbers. -/
private theorem digest320Of_of_toNats {S : KeccakState} {d : Digest320}
    (h : (toNats S).take 5 = d.toList.map UInt64.toNat) : LeanPcs.digest320Of S = d := by
  have h5 : (toNats S).take 5 = (LeanPcs.digest320Of S).toList.map UInt64.toNat := by
    obtain ⟨⟨l⟩, hl⟩ := S
    rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, l⟩⟩⟩⟩⟩
    all_goals first | rfl | (simp at hl)
  rw [h5] at h
  apply Vector.toList_inj.mp
  exact List.map_injective_iff.mpr (fun _ _ h => UInt64.toNat_inj.mp h) h

private theorem toNats_absorbChunks : ∀ (n : ℕ) (S : KeccakState) (bs : List UInt8),
    toNats (absorbChunks n S bs) = absorbChunksN n (toNats S) (bs.map UInt8.toNat)
  | 0, _, _ => rfl
  | n + 1, S, bs => by
    rw [show absorbChunks (n + 1) S bs = absorbChunks n (absorbBlock S (bs.take rate)) (bs.drop rate) from rfl,
      absorbChunksN, toNats_absorbChunks n, absorbBlock_toNats, List.map_take, List.map_drop]

/-- **A SHAKE256-320 digest, by evaluation**: the equation of the natural numbers, which
`decide +kernel` checks. -/
private theorem shake256_320_of_eval (data : Bytes) (d : Digest320)
    (h : (absorbChunksN (data.length / rate + 1) (List.replicate 25 0)
      ((shakePadBytes data).map UInt8.toNat)).take 5 = d.toList.map UInt64.toNat) :
    LeanPcs.shake256_320 data = d := by
  have hz : List.replicate 25 0 = toNats (Vector.replicate 25 0) := by decide
  rw [hz, ← toNats_absorbChunks] at h
  rw [LeanPcs.shake256_320_eq_absorbChunks]
  exact digest320Of_of_toNats h

/-- **SHAKE256-320 of `rate * k + r` zero bytes, by evaluation**: `k` permutations
(`absorbChunksN_zeros`), then the padded block of `r` zeros. -/
private theorem shake256_320_zeros (k r : ℕ) (hr : r < rate) (d : Digest320)
    (h : (absorbChunksN 1 (zerosN k (List.replicate 25 0))
      ((padBlockWith 0x1F (List.replicate r 0)).map UInt8.toNat)).take 5 = d.toList.map UInt64.toNat) :
    LeanPcs.shake256_320 (List.replicate (rate * k + r) 0) = d := by
  have hq : (rate * k + r) / rate = k := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < rate), Nat.div_eq_of_lt hr,
      Nat.zero_add]
  have hp : shakePadBytes (List.replicate (rate * k + r) (0 : UInt8)) =
      List.replicate (rate * k) 0 ++ padBlockWith 0x1F (List.replicate r 0) := by
    rw [shakePadBytes, padBytesWith, List.length_replicate, hq, List.take_replicate, List.drop_replicate,
      Nat.min_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have h0 : (0 : UInt8).toNat = 0 := rfl
  refine shake256_320_of_eval _ _ ?_
  rw [List.length_replicate, hq, hp, List.map_append, List.map_replicate, h0, absorbChunksN_zeros]
  exact h

/-! ## The tree -/

/-- Level `k` of the zero codeword's blob tree: every node is the digest of two copies of the level
below; level `0` is the zero cell's digest, level `7` the root. -/
def daPadLevel : ℕ → Digest320
  | 0 => #v[12629079354827164654, 5759973919908751369, 5092331078824341827, 291174304288920663,
      12299991035771897268]
  | 1 => #v[8873220490150849778, 5317400751844341314, 1653185335625679212, 3233138125864960945,
      10957458750184001000]
  | 2 => #v[13212084118496942195, 12767573542907084605, 572039581760998844, 10745913054594863835,
      15871699182579944747]
  | 3 => #v[15247397033513267533, 7202976883204482327, 12548595431712595492, 14197601669260988973,
      629151854055681698]
  | 4 => #v[10500038814051728437, 9664451218082754862, 3998478303497699263, 14539243208547185925,
      2904468960494724554]
  | 5 => #v[17338105769902850992, 1328007238762885267, 12998952288823277985, 12822665126691642872,
      12781695743005058529]
  | 6 => #v[14672436242768736873, 10916798331970520696, 12660742354617142535, 15339227379225620452,
      5081303081308227008]
  | _ => #v[17070214105242337181, 1174253004071938839, 10901755528132876145, 692426834302441187,
      17837954794503131618]

/-- The zero codeword's blob root. -/
def daPadRoot : Digest320 := daPadLevel 7

/-- **The zero cell's digest**: its `2048 = rate * 15 + 8` zero bytes. -/
theorem daPadLevel_zero : LeanPcs.shake256_320 (List.replicate 2048 0) = daPadLevel 0 :=
  shake256_320_zeros 15 8 (by decide) _ (by decide +kernel)

/-- **One level up the tree**: the node of two copies of level `k`, one permutation of their
block. -/
theorem daPadLevel_pair : ∀ k < 7,
    LeanPcs.digest320Of (keccakF1600 (LeanPcs.pairBlock (daPadLevel k) (daPadLevel k))) =
      daPadLevel (k + 1) := by
  intro k hk
  interval_cases k <;> (refine digest320Of_of_toNats ?_; rw [← keccakFN_toNats]; decide +kernel)

end
end LeanVM.Guest.B1.Da
