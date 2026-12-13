module

public import Zkvm.Extraction.AgreementSet.Fast.Keys
public import Zkvm.Extraction.Fast.Replay
import Common.Lanes
import Snark.Sponge.KeccakHash
import Common.KeccakLanes
import Snark.Rpm.Paths
public import Isa.Semantics.Lemmas
public import Zkvm.FiatShamir.WithHash

/-!
# A block, read off two packed states

The replay keeps a path's states packed (`packState`). The block from a parent's state `s` to its
child's query input `x` is the bytes of their rates' XOR (`blockBytes`). Here it is read off the
numbers, no state unpacked:

* `blockBytesP s x`: its `136` bytes (`blockBytesP_eq`);
* `unpadLenP s x`: the length of the message it ends as a padded last block, on the number of its
  bytes `B = (s ^^^ x) % 2^1088` (`bytesNum_blockBytesP`). A message `m` of `r < 136` bytes pads to
  `B = m + 2^(8r) + 2^1087` (`bytesNum_padded`): the padding's last bit, then its first byte `1`
  above the message. So the block is padded iff bit `1087` is set and `V = B % 2^1087` has
  `V >>> 8r = 1` for some `r`, found by a scan of the lanes from the top, then of the top lane's
  bytes (`topLen`, `topLen_eq_some`). **`unpadLenP_eq`**: `keccakUnpaddedFast`'s length.
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Snark.KeccakHash Snark
  Common
open LeanVM.Protocol.Compile LeanVM.Extraction.Fast Common.Transcript

@[expose] public section

/-! ## The block's bytes -/

/-- The block from the packed state `s` to the packed state `x`: the bytes of their rates'
XOR. -/
def blockBytesP (s x : ℕ) : Bytes :=
  let w := s ^^^ x
  (List.range 17).flatMap fun i ↦ wordBytes (laneOf w i)

theorem laneOf_xor (s x i : ℕ) : laneOf s i ^^^ laneOf x i = laneOf (s ^^^ x) i := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_xor, laneOf, laneOf, laneOf, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    UInt64.toNat_ofNat', Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

theorem lane_unpackState (n : ℕ) {i : ℕ} (hi : i < 25) :
    Keccak.lane (unpackState n) i = laneOf n i := by
  rw [RpmVcv.lane_eq_getElem _ _ hi, unpackState, Vector.getElem_ofFn]

/-- **The block read off the packed states.** -/
theorem blockBytesP_eq (s x : ℕ) :
    blockBytes (unpackState s) (unpackState x) = blockBytesP s x := by
  unfold blockBytes blockBytesP
  refine List.flatMap_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [lane_unpackState _ (by omega), lane_unpackState _ (by omega), laneOf_xor]

/-! ## Bytes as a number -/

/-- The number of a byte string, little-endian. -/
def bytesNum : List UInt8 → ℕ
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesNum bs

theorem bytesNum_append : ∀ l l' : List UInt8,
    bytesNum (l ++ l') = bytesNum l + 2 ^ (8 * l.length) * bytesNum l'
  | [], l' => by simp [bytesNum]
  | b :: l, l' => by
    rw [List.cons_append, bytesNum, bytesNum, bytesNum_append l l', List.length_cons, Nat.mul_succ,
      Nat.pow_add]
    ring

theorem bytesNum_lt : ∀ l : List UInt8, bytesNum l < 2 ^ (8 * l.length)
  | [] => Nat.one_pos
  | b :: l => by
    have h := bytesNum_lt l
    have hb := b.toNat_lt
    rw [bytesNum, List.length_cons, Nat.mul_succ, Nat.pow_add, show (2 : ℕ) ^ 8 = 256 from rfl]
    omega

theorem bytesNum_inj : ∀ {l l' : List UInt8}, l.length = l'.length → bytesNum l = bytesNum l' →
    l = l'
  | [], [], _, _ => rfl
  | b :: l, b' :: l', hl, h => by
    have hb := b.toNat_lt
    have hb' := b'.toNat_lt
    rw [bytesNum, bytesNum] at h
    rw [UInt8.toNat_inj.mp (by omega : b.toNat = b'.toNat),
      bytesNum_inj (by simpa using hl) (by omega : bytesNum l = bytesNum l')]

theorem bytesNum_take : ∀ (l : List UInt8) (r : ℕ), bytesNum (l.take r) = bytesNum l % 2 ^ (8 * r)
  | l, 0 => by simp [bytesNum, Nat.mod_one]
  | [], _ + 1 => by simp [bytesNum]
  | b :: l, r + 1 => by
    have hb : b.toNat < 256 := b.toNat_lt
    rw [List.take_succ_cons, bytesNum, bytesNum, bytesNum_take l r,
      show 8 * (r + 1) = 8 + 8 * r by ring, Nat.pow_add, Nat.mod_mul,
      show (2 : ℕ) ^ 8 = 256 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hb, Nat.zero_add]

theorem bytesNum_wordBytes (w : UInt64) : bytesNum (wordBytes w) = w.toNat := by
  have hw := w.toNat_lt
  simp only [wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil, bytesNum,
    UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  norm_num at hw ⊢
  omega

theorem length_flatMap_wordBytes (f : ℕ → UInt64) :
    ∀ k, ((List.range k).flatMap fun i ↦ wordBytes (f i)).length = 8 * k
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      length_flatMap_wordBytes f k, wordBytes_length]
    ring

theorem bytesNum_lanes (n : ℕ) :
    ∀ k, bytesNum ((List.range k).flatMap fun i ↦ wordBytes (laneOf n i)) = n % 2 ^ (64 * k)
  | 0 => by simp [bytesNum, Nat.mod_one]
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, bytesNum_append,
      bytesNum_lanes n k, length_flatMap_wordBytes, bytesNum_wordBytes, laneOf,
      UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, show 8 * (8 * k) = 64 * k by ring,
      show 64 * (k + 1) = 64 * k + 64 by ring, Nat.pow_add, Nat.mod_mul]

theorem length_blockBytesP (s x : ℕ) : (blockBytesP s x).length = 136 :=
  length_flatMap_wordBytes _ 17

theorem bytesNum_blockBytesP (s x : ℕ) : bytesNum (blockBytesP s x) = (s ^^^ x) % 2 ^ 1088 := by
  rw [show (1088 : ℕ) = 64 * 17 from rfl]
  exact bytesNum_lanes (s ^^^ x) 17

/-! ## The padding as a number -/

/-- A message of `r < 136` bytes pads to its number, `2^(8r)` and `2^1087`. -/
theorem bytesNum_padded {m : Bytes} (hm : m.length < 136) :
    bytesNum (keccakPadded m) = bytesNum m + 2 ^ (8 * m.length) + 2 ^ 1087 := by
  have hp : keccakPadded m = Common.keccakPadBytes m := by
    rw [Common.RpmVcv.keccakPadBytes_eq_padBlock m hm, keccakPadded, Nat.div_eq_of_lt (by exact hm),
      Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append]
  have e : (2 : ℕ) ^ (8 * 135) * 128 = 2 ^ 1087 := by
    rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_add, show 8 * 135 + 7 = 1087 from rfl]
  have h0 : ∀ k, bytesNum (List.replicate k 0) = 0 := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, bytesNum, ih]; rfl
  have hb : (1 : UInt8).toNat = 1 ∧ (128 : UInt8).toNat = 128 ∧ (129 : UInt8).toNat = 129 :=
    ⟨rfl, rfl, rfl⟩
  rw [hp, Common.keccakPadBytes, Nat.mod_eq_of_lt hm]
  by_cases h : m.length = 135
  · rw [ite_eq_left h, ← e, bytesNum_append, h]
    generalize (2 : ℕ) ^ (8 * 135) = Q
    simp only [bytesNum, hb]
    omega
  · have hl : (m ++ [1] ++ List.replicate (134 - m.length) 0).length = 135 := by
      simp only [List.length_append, List.length_singleton, List.length_replicate]
      omega
    rw [ite_eq_right h, ← e, bytesNum_append, bytesNum_append, bytesNum_append, h0, hl]
    generalize (2 : ℕ) ^ (8 * 135) = Q
    simp only [bytesNum, hb]
    omega

/-! ## The scan -/

theorem shiftRight_eq_zero_of_one {u a b : ℕ} (h : u >>> a = 1) (hab : a < b) : u >>> b = 0 := by
  rw [show b = a + (b - a) by omega, Nat.shiftRight_add, h, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))

theorem eq_of_shiftRight_eq_one {u a b : ℕ} (ha : u >>> a = 1) (hb : u >>> b = 1) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [shiftRight_eq_zero_of_one ha h] at hb; cases hb
  · exact h
  · rw [shiftRight_eq_zero_of_one hb h] at ha; cases ha

/-- The highest `i < n` with `V >>> 64·i ≠ 0`. -/
def topLane (V : ℕ) : ℕ → Option ℕ
  | 0 => none
  | i + 1 => if V >>> (64 * i) = 0 then topLane V i else some i

/-- The `k < n` with `u >>> 8·k = 1`, if any (there is at most one). -/
def topByte (u : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => if u >>> (8 * k) = 1 then some k else topByte u k

/-- The `r` with `V >>> 8·r = 1`, `V < 2^1088`: its lane, then its byte. -/
def topLen (V : ℕ) : Option ℕ :=
  match topLane V 17 with
  | some i => (topByte (V >>> (64 * i)) 8).map (8 * i + ·)
  | none => none

theorem topByte_some {u : ℕ} : ∀ {n k : ℕ}, topByte u n = some k → u >>> (8 * k) = 1
  | 0, _, h => by simp [topByte] at h
  | n + 1, k, h => by
    unfold topByte at h
    split_ifs at h with hu
    · cases h
      exact hu
    · exact topByte_some h

theorem topByte_of {u k : ℕ} (hk : u >>> (8 * k) = 1) : ∀ {n : ℕ}, k < n → topByte u n = some k
  | n + 1, h => by
    unfold topByte
    split_ifs with hu
    · rw [show n = k by have := eq_of_shiftRight_eq_one hu hk; omega]
    · have : k ≠ n := fun e ↦ hu (e ▸ hk)
      exact topByte_of hk (by omega)

theorem topLane_of {V i : ℕ} (hi : V >>> (64 * i) ≠ 0) : ∀ {n : ℕ}, i < n →
    (∀ j, i < j → j < n → V >>> (64 * j) = 0) → topLane V n = some i
  | n + 1, h, hz => by
    unfold topLane
    by_cases hn : n = i
    · subst hn
      rw [ite_eq_right hi]
    · rw [ite_eq_left (hz n (by omega) (by omega))]
      exact topLane_of hi (by omega) fun j h1 h2 ↦ hz j h1 (by omega)

/-- **The scan finds the byte where `V` is `1`**. -/
theorem topLen_eq_some {V r : ℕ} (hV : V >>> 1088 = 0) : topLen V = some r ↔ V >>> (8 * r) = 1 := by
  constructor
  · intro h
    cases hi : topLane V 17 with
    | none => simp [topLen, hi] at h
    | some i =>
      simp only [topLen, hi] at h
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [show 8 * (8 * i + k) = 64 * i + 8 * k by ring, Nat.shiftRight_add]
      exact topByte_some hk
  · intro h
    have hr : r < 136 := by
      by_contra hr
      rw [show 8 * r = 1088 + (8 * r - 1088) by omega, Nat.shiftRight_add, hV,
        Nat.zero_shiftRight] at h
      cases h
    have hs : (V >>> (64 * (r / 8))) >>> (8 * (r % 8)) = 1 := by
      rw [← Nat.shiftRight_add, show 64 * (r / 8) + 8 * (r % 8) = 8 * r by omega, h]
    have hi : topLane V 17 = some (r / 8) := by
      refine topLane_of (fun h0 ↦ ?_) (by omega) fun j h1 _ ↦
        shiftRight_eq_zero_of_one h (by omega)
      rw [h0, Nat.zero_shiftRight] at hs
      cases hs
    have hb := topByte_of hs (n := 8) (Nat.mod_lt _ (by norm_num))
    simp only [topLen, hi, hb, Option.map_some, Option.some.injEq]
    omega

/-! ## Unpadding -/

/-- The length of the message the block from `s` to `x` (packed) ends as a padded last block. -/
def unpadLenP (s x : ℕ) : Option ℕ :=
  let B := (s ^^^ x) % 2 ^ 1088
  if B >>> 1087 = 1 then topLen (B % 2 ^ 1087) else none

/-- A padded block's number, `M + 2^(8r) + 2^t` for a message `M < 2^(8r)`, `8r < t`, read
back. -/
theorem padded_num {M r t : ℕ} (hM : M < 2 ^ (8 * r)) (ht : 8 * r < t) :
    M + 2 ^ (8 * r) < 2 ^ t ∧ (M + 2 ^ (8 * r) + 2 ^ t) >>> t = 1 ∧
      (M + 2 ^ (8 * r) + 2 ^ t) % 2 ^ t = M + 2 ^ (8 * r) ∧
      (M + 2 ^ (8 * r)) >>> (8 * r) = 1 := by
  have hK : M + 2 ^ (8 * r) < 2 ^ t := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show 8 * r + 1 ≤ t by omega)
    rw [Nat.pow_succ] at this
    omega
  refine ⟨hK, ?_, ?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hK]
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hK]
  · rw [Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hM]

theorem shiftRight_succ_eq_zero {a t : ℕ} (h : a < 2 ^ t) : a >>> (t + 1) = 0 := by
  rw [Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))]

theorem lt_of_shiftRight_eq_one {V s t : ℕ} (hV : V < 2 ^ t) (h : V >>> s = 1) : s < t := by
  by_contra hs
  rw [Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (hV.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  cases h

/-- **Unpadding read off the packed states**: `keccakUnpaddedFast`'s length on the block. -/
theorem unpadLenP_eq (s x : ℕ) : unpadLenP s x =
    (keccakUnpaddedFast (blockBytes (unpackState s) (unpackState x))).map List.length := by
  rw [blockBytesP_eq]
  have hlen := length_blockBytesP s x
  have hB := bytesNum_blockBytesP s x
  generalize blockBytesP s x = bs at hlen hB ⊢
  unfold unpadLenP
  dsimp only
  generalize (s ^^^ x) % 2 ^ 1088 = B at hB ⊢
  subst hB
  cases h : keccakUnpaddedFast bs with
  | some m =>
    rw [keccakUnpaddedFast_eq, RpmVcv.unpad_eq_some_iff] at h
    have hm : m.length < 136 := by
      have := RpmVcv.length_padded m
      rw [h, hlen] at this
      omega
    obtain ⟨hK, h1, h2, h3⟩ := padded_num (t := 1087) (bytesNum_lt m) (by omega)
    rw [← h, bytesNum_padded hm, ite_eq_left h1, h2, Option.map_some,
      topLen_eq_some (shiftRight_succ_eq_zero hK)]
    exact h3
  | none =>
    rw [Option.map_none]
    split_ifs with h1
    · cases ht : topLen (bytesNum bs % 2 ^ 1087) with
      | none => rfl
      | some r =>
        exfalso
        have hV : bytesNum bs % 2 ^ 1087 < 2 ^ 1087 := Nat.mod_lt _ (by positivity)
        rw [topLen_eq_some (shiftRight_succ_eq_zero hV)] at ht
        have hr : 8 * r < 1087 := lt_of_shiftRight_eq_one hV ht
        have hd : 2 ^ (8 * r) ∣ 2 ^ 1087 := pow_dvd_pow 2 hr.le
        have hV' := Nat.mod_add_div (bytesNum bs % 2 ^ 1087) (2 ^ (8 * r))
        have hB' := Nat.mod_add_div (bytesNum bs) (2 ^ 1087)
        rw [← Nat.shiftRight_eq_div_pow, ht, Nat.mod_mod_of_dvd _ hd] at hV'
        rw [← Nat.shiftRight_eq_div_pow, h1] at hB'
        have hp : keccakPadded (bs.take r) = bs := by
          have hl : (bs.take r).length = r := List.length_take_of_le (by omega)
          refine bytesNum_inj ?_ ?_
          · rw [RpmVcv.length_padded, hl, hlen, Nat.div_eq_of_lt (by omega)]
          · rw [bytesNum_padded (by rw [hl]; omega), hl, bytesNum_take]
            generalize (2 : ℕ) ^ 1087 = P at hV' hB' ⊢
            omega
        rw [keccakUnpaddedFast_eq, (RpmVcv.unpad_eq_some_iff _ _).mpr hp] at h
        cases h
    · rfl

end

end LeanVM.Extraction.AgreementSet.Direct
