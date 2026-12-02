module

public import X86Bridge.PinMerkle
public import X86Bridge.DigestSd
public import X86Bridge.PinLayout
public import X86.Pilot.NewCall0CModel
import all Init.Data.Nat.Power2.Basic

/-!
# C13's hashing: `merkle_hints`' Keccak-256, `hash_to_scalars` and cap depth are `formal/`'s

- `kec_eq`: `NewCall0CModel.kec` (the padded bytes absorbed block by block, `absorbAll`) is `Merkle.hash`'s bytes
  (`absorbAll_pad`: the whole blocks are `absorbL`'s, the last padded block is `finM`'s), so `formal/`'s
  `digestBytes (keccak256 ..)` (`hashBytes_eq`, `hash_ok`);
- `h2s_cells`: `hash_to_scalars` of a digest's bytes is `digestCells`;
- `capDepth_eq`: `merkle_cap_depth` is `capDepthOf` (`log2 (next_power_of_two q)` is `log2Ceil q`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Model.Keccak (KeccakState lane keccakF1600)
open X86.Pilot.HasherModel (absorbL laneL padL padLane finM zeroState)
open X86.Pilot.HashFromState (xorBlock)
open X86.Pilot.HashBytesModel (digestL)
open X86.Pilot.NewCall0CModel (kec absorbB absorbAll leW)
open X86Bridge.BatchAD (vE)

/-! ## Blocks -/

theorem take8_eq (T : List UInt8) {j : Nat} (hj : j < 17) (hT : 136 ≤ T.length) :
    ((T.take 136).drop (8 * j)).take 8 = (List.range 8).map fun u => T.getD (136 * 0 + 8 * j + u) 0 := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_map, List.length_range]
    omega
  · intro u h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1; omega), Option.getD_some]
    congr 1
    omega

/-- **A block** absorbed by `absorbB` is `absorbL`'s first. -/
theorem absorbB_eq (S : KeccakState) (T : List UInt8) (hT : 136 ≤ T.length) :
    absorbB S (T.take 136) = keccakF1600 (xorBlock S (laneL T 0)) := by
  unfold absorbB xorBlock
  refine congrArg keccakF1600 (congrArg Vector.ofFn (funext fun j => ?_))
  by_cases hj : j.val < 17
  · simp only [hj, ↓reduceIte, leW, take8_eq T hj hT, laneL]
    rfl
  · simp only [hj, ↓reduceIte]

/-- **Whole blocks**: `absorbAll` over `k` blocks is `absorbL`. -/
theorem absorbAll_eq : ∀ (k f : Nat) (S : KeccakState) (T : List UInt8), T.length = 136 * k → k ≤ f →
    absorbAll f S T = absorbL S T k
  | 0, f, S, T, hT, _ => by
    have e : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst e
    cases f <;> rfl
  | k + 1, 0, _, _, _, hk => absurd hk (by omega)
  | k + 1, f + 1, S, T, hT, hk => by
    have hne : T.isEmpty = false := by
      cases T with
      | nil => simp at hT
      | cons => rfl
    simp only [absorbAll, hne, Bool.false_eq_true, ↓reduceIte]
    rw [absorbAll_eq k f _ _ (by rw [List.length_drop]; omega) (by omega), absorbB_eq S T (by omega),
      show k + 1 = 1 + k by omega, absorbL_add S T 1 k]
    rfl

/-! ## Padding -/

theorem pad_eq (bs : List UInt8) : X86.Pilot.NewCall0CModel.pad bs =
    bs ++ (List.range (136 - bs.length % 136)).map fun t =>
      (if t = 0 then (1 : UInt8) else 0) ^^^ (if t = 135 - bs.length % 136 then 128 else 0) := by
  unfold X86.Pilot.NewCall0CModel.pad
  have hr := Nat.mod_lt bs.length (show 136 > 0 by omega)
  dsimp only []
  split
  · rename_i h
    rw [h]
    simp only [show 135 - bs.length % 136 = 0 by omega]
    rfl
  · rename_i h
    rw [List.append_assoc, List.append_assoc]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil, List.length_map,
        List.length_range]
      omega
    · intro t h1 h2
      simp only [List.getElem_map, List.getElem_range]
      by_cases t0 : t = 0
      · subst t0
        simp only [List.getElem_append_left (show 0 < [(1 : UInt8)].length by simp)]
        simp only [List.getElem_cons_zero, ↓reduceIte, show ¬(0 = 135 - bs.length % 136) by omega]
        rfl
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil, t0, ↓reduceIte]
        by_cases tl : t = 135 - bs.length % 136
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [tl, ↓reduceIte, List.length_replicate]
          simp only [show 135 - bs.length % 136 - (0 + 1) - (136 - bs.length % 136 - 2) = 0 by omega]
          rfl
        · rw [List.getElem_append_left (by simp at h1 ⊢; omega)]
          simp only [tl, ↓reduceIte, List.getElem_replicate]
          rfl

theorem pad_length (bs : List UInt8) :
    (X86.Pilot.NewCall0CModel.pad bs).length = 136 * (bs.length / 136 + 1) := by
  rw [pad_eq]
  simp only [List.length_append, List.length_map, List.length_range]
  have := Nat.mod_lt bs.length (show 136 > 0 by omega)
  have := Nat.div_add_mod bs.length 136
  omega

/-- **The padded bytes**: `bs` up to its whole blocks, then `final_block`'s bytes. -/
theorem pad_getD (bs : List UInt8) {k : Nat} (hk : k < 136 * (bs.length / 136 + 1)) :
    (X86.Pilot.NewCall0CModel.pad bs).getD k 0 = if k < 136 * (bs.length / 136) then bs.getD k 0
      else padL (bs.drop (136 * (bs.length / 136))) (k - 136 * (bs.length / 136)) := by
  have hr := Nat.mod_lt bs.length (show 136 > 0 by omega)
  have hd := Nat.div_add_mod bs.length 136
  rw [pad_eq]
  have hdl : (bs.drop (136 * (bs.length / 136))).length = bs.length % 136 := by
    rw [List.length_drop]
    omega
  by_cases hkl : k < bs.length
  · rw [List.getD_append _ _ _ _ hkl]
    split
    · rfl
    · unfold padL
      simp only [hdl, show k - 136 * (bs.length / 136) < bs.length % 136 by omega, ↓reduceIte,
        show ¬(k - 136 * (bs.length / 136) = bs.length % 136) by omega,
        show ¬(k - 136 * (bs.length / 136) = 135) by omega, UInt8.xor_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
        show 136 * (bs.length / 136) + (k - 136 * (bs.length / 136)) = k by omega]
  · rw [List.getD_append_right _ _ _ _ (by omega), ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    unfold padL
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
      Option.getD_some]
    simp only [hdl, show ¬(k - 136 * (bs.length / 136) < bs.length % 136) by omega, ↓reduceIte, UInt8.zero_xor]
    have e1 : (k - bs.length = 0) = (k - 136 * (bs.length / 136) = bs.length % 136) := by
      apply propext; omega
    have e2 : (k - bs.length = 135 - bs.length % 136) = (k - 136 * (bs.length / 136) = 135) := by
      apply propext; omega
    simp only [e1, e2]

/-- `absorbL` reads its first `n` blocks only. -/
theorem absorbL_congr (S : KeccakState) {T T' : List UInt8} :
    ∀ n, (∀ k < 136 * n, T.getD k 0 = T'.getD k 0) → absorbL S T n = absorbL S T' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [absorbL.eq_2, absorbL.eq_2, absorbL_congr S n fun k hk => h k (by omega)]
    refine congrArg keccakF1600 (X86.Pilot.HasherModel.xorBlock_congr fun j hj => ?_)
    unfold laneL
    congr 2
    exact List.map_congr_left fun u hu => h _ (by have := List.mem_range.mp hu; omega)

theorem zeroV_eq : (Vector.ofFn fun _ : Fin 25 => (0 : UInt64)) = zeroState := by
  apply Vector.ext
  intro i hi
  simp [zeroState]

/-- **The padded message's blocks** are Keccak-256's state: whole blocks, then `final_block`. -/
theorem absorbAll_pad (bs : List UInt8) :
    absorbAll (X86.Pilot.NewCall0CModel.pad bs).length (Vector.ofFn fun _ => 0) (X86.Pilot.NewCall0CModel.pad bs) =
      digestL zeroState bs := by
  rw [absorbAll_eq (bs.length / 136 + 1) _ _ _ (pad_length bs) (by rw [pad_length]; omega), zeroV_eq,
    absorbL.eq_2]
  unfold digestL finM
  have hb : ∀ k < 136 * (bs.length / 136), (X86.Pilot.NewCall0CModel.pad bs).getD k 0 = bs.getD k 0 :=
    fun k hk => by rw [pad_getD bs (by omega), ite_eq_left_iff.mpr (fun h => absurd hk h)]
  rw [absorbL_congr zeroState _ hb]
  refine congrArg keccakF1600 (X86.Pilot.HasherModel.xorBlock_congr fun j hj => ?_)
  unfold laneL padLane
  congr 2
  refine List.map_congr_left fun u hu => ?_
  have hu8 := List.mem_range.mp hu
  rw [pad_getD bs (by omega), ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  congr 1
  omega

/-- **`kec` is `Merkle.hash`'s bytes.** -/
theorem kec_hash (bs : List UInt8) : kec bs = X86.Model.Pcs.Merkle.hashBytes (X86.Model.Pcs.Merkle.hash bs) := by
  unfold kec X86.Model.Pcs.Merkle.hashBytes X86.Model.Pcs.Merkle.hash
  dsimp only []
  rw [absorbAll_pad]
  exact List.flatMap_congr fun j hj => by rw [getD_digestOf _ (List.mem_range.mp hj)]

/-- **Keccak-256**: `kec` is `formal/`'s digest's bytes. -/
theorem kec_eq (bs : List UInt8) : kec bs = digestBytes (keccak256 bs) := by
  rw [kec_hash]
  exact hashBytes_eq (hash_ok bs)

/-! ## Digests as cells -/

theorem ofNat_ofBytes_wordBytes (w : UInt64) : BitVec.ofNat 64 (Nat.ofBytes (wordBytes w)) = w.toBitVec := by
  rw [X86Bridge.Digest.ofBytes_wordBytes]
  apply BitVec.eq_of_toNat_eq
  simp

/-- **`hash_to_scalars`** of a digest's bytes is `digestCells`. -/
theorem h2s_cells (d : Digest) : (X86.Pilot.NewCall0CModel.h2s (digestBytes d)).map vE = digestCells d := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [w0, w1, w2, w3], _ =>
    have e : digestBytes ⟨⟨[w0, w1, w2, w3]⟩, rfl⟩ =
        wordBytes w0 ++ (wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3)) := by
      simp [digestBytes]
    have l8 : ∀ w, (wordBytes w).length = 8 := fun w => by simp [wordBytes]
    have t0 : (wordBytes w0 ++ (wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3))).take 8 = wordBytes w0 :=
      List.take_left' (l8 w0)
    have t1 : ((wordBytes w0 ++ (wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3))).drop 8).take 8 = wordBytes w1 := by
      rw [List.drop_left' (l8 w0), List.take_left' (l8 w1)]
    have t2 : ((wordBytes w0 ++ (wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3))).drop 16).take 8 = wordBytes w2 := by
      rw [← List.append_assoc, List.drop_left' (by simp [l8]), List.take_left' (l8 w2)]
    have t3 : ((wordBytes w0 ++ (wordBytes w1 ++ (wordBytes w2 ++ wordBytes w3))).drop 24).take 8 = wordBytes w3 := by
      rw [← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp [l8]),
        List.take_of_length_le (by simp [l8])]
    rw [e]
    simp only [X86.Pilot.NewCall0CModel.h2s, t0, t1, t2, t3, List.map_cons, List.map_nil, X86Bridge.Wit.vE_app,
      ofNat_ofBytes_wordBytes]
    rfl

theorem digestBytes_zero : digestBytes (Vector.replicate 4 0) = List.replicate 32 0 := by decide

/-! ## The cap depth -/

theorem log2_nextPowerOfTwo (q : Nat) : Nat.log2 q.nextPowerOfTwo = log2Ceil q := by
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo q
  have h1 : q ≤ 2 ^ k := hk ▸ Nat.le_nextPowerOfTwo q
  have h2 : q.nextPowerOfTwo ≤ 2 ^ log2Ceil q := Nat.nextPowerOfTwo_le (log2Ceil_le_iff.mp le_rfl) ⟨_, rfl⟩
  have h3 : log2Ceil q ≤ k := log2Ceil_le_iff.mpr h1
  rw [hk] at h2 ⊢
  have h4 : k ≤ log2Ceil q := (Nat.pow_le_pow_iff_right (by omega)).mp h2
  rw [Nat.log2_two_pow]
  omega

/-- **`merkle_cap_depth`** is `capDepthOf`. -/
theorem capDepth_eq (q depth : Nat) : X86.Pilot.NewCall0CModel.capDepth q depth = capDepthOf q depth := by
  unfold X86.Pilot.NewCall0CModel.capDepth capDepthOf
  rw [log2_nextPowerOfTwo]
  rfl

end X86Bridge.Pin

end
