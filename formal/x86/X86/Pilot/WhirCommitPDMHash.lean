module

public import X86.Pilot.WhirCommitModel
public import X86.Pilot.ImageFacts
public import X86.Pilot.HashManyModel

/-!
# `commit_words`: a parent from its two children in memory

`node_fin`: `hash_many`'s state over a child pair's 64 bytes from the zero state, the children's words node `2u` and
`2u + 1` of level `k`, is node `u` of level `k + 1` (`HashBytesModel.finalAt_list`, the bytes of a word by
`byteOf_word`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Model.Keccak
open X86.Pilot.HashBytesModel (digestL finalAt_list)
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

theorem getElem?_flatMap8 (f : Nat → List UInt8) (hf : ∀ j, (f j).length = 8) :
    ∀ k, ((List.range k).flatMap f).length = 8 * k ∧
      ∀ i, i < 8 * k → ((List.range k).flatMap f)[i]? = (f (i / 8))[i % 8]? := by
  intro k
  induction k with
  | zero => exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
  | succ k ih =>
    obtain ⟨hl, hg⟩ := ih
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, hl, hf]
    refine ⟨by omega, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (8 * k) with h | h
    · rw [List.getElem?_append_left (by omega), hg i h]
    · rw [List.getElem?_append_right (by omega), hl, show i / 8 = k by omega, show i - 8 * k = i % 8 by omega]

theorem dig_get (S : KeccakState) {i : Nat} (hi : i < 32) :
    (Args.dig S)[i]? = some (byteOf (lane S (i / 8)).toBitVec (i % 8)) := by
  unfold Args.dig
  rw [(getElem?_flatMap8 _ (fun j => by simp [Args.wBytes]) 4).2 i (by omega)]
  unfold Args.wBytes
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem dig_len (S : KeccakState) : (Args.dig S).length = 32 :=
  (getElem?_flatMap8 _ (fun j => by simp [Args.wBytes]) 4).1

theorem zero_lanes {d : DataMem} {z : BitVec 64} (hz : BytesAt d z (List.replicate 200 0)) :
    lanesAt d z = Args.zeroSt := by
  unfold lanesAt Args.zeroSt
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn, Vector.getElem_replicate]
  have h' : BytesAt d (z + BitVec.ofNat 64 (8 * j)) (List.replicate 8 0) := fun i hi => by
    simp only [List.length_replicate] at hi
    rw [← add_ofNat_add]
    have := hz (8 * j + i) (by simp only [List.length_replicate]; omega)
    simp only [List.getElem_replicate] at this ⊢
    exact this
  rw [ImageFacts.word_of_bytesAt h' (by simp)]
  rfl

/-- **A parent from its children**: `hash_many`'s state over the pair at `c`. -/
theorem node_fin (a : Args) (k u : Nat) {d : DataMem} {z c : BitVec 64}
    (hz : BytesAt d z (List.replicate 200 0)) (hcm : Mapped d c 64)
    (hw : ∀ t < 2, ∀ j < 4, word d (c + BitVec.ofNat 64 (32 * t + 8 * j)) = a.nodeW k (2 * u + t) j) :
    HashMany.finalAt d z c 64 = a.node (k + 1) u := by
  have hT : ∀ i < 64, d.get? (c + BitVec.ofNat 64 i) =
      some ((Args.dig (a.node k (2 * u)) ++ Args.dig (a.node k (2 * u + 1))).getD i 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hcm i hi)
    have hm8 : Mapped d (c + BitVec.ofNat 64 (8 * (i / 8))) 8 := hcm.shift (by omega)
    have hv := hw (i / 32) (by omega) ((i % 32) / 8) (by omega)
    rw [show 32 * (i / 32) + 8 * (i % 32 / 8) = 8 * (i / 8) by omega] at hv
    have hb := byteOf_word hm8 hv (i := i % 8) (by omega)
    rw [← add_ofNat_add, show 8 * (i / 8) + i % 8 = i by omega, hy] at hb
    rw [hy, List.getD_eq_getElem?_getD]
    simp only [Option.getD_some] at hb
    rw [hb]
    rcases Nat.lt_or_ge i 32 with h | h
    · rw [List.getElem?_append_left (by rw [dig_len]; exact h), dig_get _ h]
      simp only [Option.getD_some, show i / 32 = 0 by omega, Nat.add_zero, show i % 32 = i by omega]
      unfold byteOf Args.nodeW
      rw [Nat.pow_mul]
    · rw [List.getElem?_append_right (by rw [dig_len]; exact h), dig_len, dig_get _ (by omega)]
      simp only [Option.getD_some, show i / 32 = 1 by omega, show i % 32 = i - 32 by omega,
        show (i - 32) % 8 = i % 8 by omega]
      unfold byteOf Args.nodeW
      rw [Nat.pow_mul]
  rw [finalAt_list (by rw [List.length_append, dig_len, dig_len]) hT, zero_lanes hz]
  rfl

end

end X86.Pilot.WhirCommit
