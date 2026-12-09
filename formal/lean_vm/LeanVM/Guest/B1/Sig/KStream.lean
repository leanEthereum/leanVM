/-
  LeanVM.Guest.B1.Sig.KStream

  A packed stream of values hashed over continued `KECCAK` rows: the rows absorb Keccak-256 of the
  prefix and the stream's bytes, and a stream write's window is the value at its byte.
-/

module

public import LeanVM.Guest.B1.Sig.KRow
public import LeanVM.Guest.B1.Sig.KBlock
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A packed stream

Both schemes hash a list of 18-byte values after a 40-byte prefix `P ‖ ADRSc` (a one-time key's
chain ends, the FORS roots). The guest holds the values packed in a run of cells `S`, value `i` at
byte `18 i` (`streamWindow_cellsBytes`): the row that computes it writes it there (`sw`), in cells
`18 i / 16` and the next. The message `pre ‖ cellsBytes S` is absorbed one row a block: the first a
fresh odd row over the prefix's three cells and `S`'s first six (`keccakInput_streamHead`), block
`b ≥ 1` a continued row over the nine cells from `(17 b + 1) / 2 - 3`, in the odd layout for even
`b` (`streamBlock_bytes`). A chain of such rows absorbs the message (`stream_chain`), whose digest
is Keccak-256 of the padded data (`stream_keccak`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The values in the cells -/

theorem cellBytes_eq_toBytes (c : E) : cellBytes c = c.toBytes := rfl

/-- **A stream write's window is the value at its byte**: value `i` of the cells' bytes, at byte
`18 i`, is the window at byte `2 (i % 8)` of cells `18 i / 16` and the next. -/
theorem streamWindow_cellsBytes (S : List E) (i : ℕ) (h : 18 * i / 16 + 1 < S.length) :
    streamWindow ⟨i % 8, Nat.mod_lt _ (by decide)⟩ (S.getD (18 * i / 16) 0)
        (S.getD (18 * i / 16 + 1) 0) = ((cellsBytes S).drop (18 * i)).take 18 := by
  set m := 18 * i / 16 with hm
  have hS : S = S.take m ++ (S.getD m 0 :: S.getD (m + 1) 0 :: S.drop (m + 2)) := by
    conv_lhs => rw [← List.take_append_drop m S]
    congr 1
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  have hlen : (cellsBytes (S.take m)).length = 16 * m := by
    rw [length_cellsBytes, List.length_take, Nat.min_eq_left (by omega)]
  have hi : 18 * i = (cellsBytes (S.take m)).length + 2 * (i % 8) := by rw [hlen]; omega
  conv_rhs => rw [hS, cellsBytes_append, cellsBytes_cons, cellsBytes_cons, hi, ← List.drop_drop,
    List.drop_left, ← List.append_assoc]
  unfold streamWindow
  rw [cellBytes_eq_toBytes, cellBytes_eq_toBytes]
  have hab : ((S.getD m 0).toBytes ++ (S.getD (m + 1) 0).toBytes).length = 32 := by
    simp [E.toBytes, K.toBytes]
  conv_rhs => rw [List.drop_append_of_le_length (by rw [hab]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, hab]; omega)]

/-- A list's first `18 n` bytes are its `n` 18-byte values. -/
theorem take_eq_flatMap_values (bs : List UInt8) (n : ℕ) :
    bs.take (18 * n) = (List.range n).flatMap fun i ↦ (bs.drop (18 * i)).take 18 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← ih, List.flatMap_singleton,
      show 18 * (n + 1) = 18 * n + 18 by omega, List.take_add]

/-! ## The rows -/

/-- **A stream's first row**: a fresh odd row, its address lanes under `kp`, no shift and no value,
its prefix `pre` and its cells `3` to `8` the stream's first six, absorbs `pre ‖ cellsBytes S`
into the zero state. -/
theorem prefixState_streamHead {f : KeccakFlags} (hodd : f.odd = true) (hsh : f.shift = none)
    {cells : Fin 9 → E} {imm : K} {pre : List UInt8} (hp : RowPrefix f cells imm pre) {S : List E}
    (hS : ∀ c : Fin 9, 3 ≤ c.val → cells c = S.getD (c.val - 3) 0) :
    prefixState f cells imm = xorRate zeroState (pre ++ cellsBytes S) := by
  apply eq_xorRate_zeroState
  · intro l hl17
    by_cases hl5 : l < 5
    · rw [lane_prefixState_low hodd hp hl5]
      apply eq_of_bytes
      intro k hk
      rw [byteOf_lane _ _ hk, byteOf_lane _ _ hk, List.getD_append _ _ _ _
        (by simp [hp.length]; omega)]
    · have e : Keccak.lane (prefixState f cells imm) l =
          Keccak.lane (messageState (withImmediate cells imm) true) l := by
        unfold prefixState
        rcases f.kp with _ | _ <;> simp [lane_vset, hodd, hsh, show l ≠ 3 ∧ l ≠ 4 by omega]
      rw [e, lane_messageState_odd, dite_eq_left_of_eq_true (eq_true hl17), leLane_eq_drop,
        List.drop_append, List.drop_eq_nil_of_le (by rw [hp.length]; omega),
        List.nil_append, hp.length, show 8 * l - 40 = 8 * (l - 5) by omega, ← leLane_eq_drop,
        leLane_cellsBytes]
      have h3 : cells 3 = S.getD 0 0 := hS 3 (by decide)
      have h4 : cells 4 = S.getD 1 0 := hS 4 (by decide)
      have h5 : cells 5 = S.getD 2 0 := hS 5 (by decide)
      have h6 : cells 6 = S.getD 3 0 := hS 6 (by decide)
      have h7 : cells 7 = S.getD 4 0 := hS 7 (by decide)
      have h8 : cells 8 = S.getD 5 0 := hS 8 (by decide)
      interval_cases l <;> simp [withImmediate, h3, h4, h5, h6, h7, h8]
  · intro l hl hl'
    unfold prefixState
    rcases f.kp with _ | _ <;>
      simp [lane_vset, hodd, hsh, show l ≠ 3 ∧ l ≠ 4 by omega, lane_messageState_odd,
        show ¬ l < 17 by omega]

theorem keccakInput_streamHead {f : KeccakFlags} (hodd : f.odd = true) (hc : f.cont = false)
    (hsh : f.shift = none) (hst : f.start = false) (hch : f.chain = false) (hl : f.nodeL = false)
    (hr : f.nodeR = false) (hd : f.dig = false) {cells : Fin 9 → E} {imm : K} {pre : List UInt8}
    (hp : RowPrefix f cells imm pre) {S : List E}
    (hS : ∀ c : Fin 9, 3 ≤ c.val → cells c = S.getD (c.val - 3) 0) (prev : KeccakState)
    (v : List UInt8) :
    keccakInput f cells imm prev v = some (xorRate zeroState (pre ++ cellsBytes S)) := by
  rw [keccakInput_stages, prefixState_streamHead hodd hsh hp hS]
  generalize xorRate zeroState (pre ++ cellsBytes S) = s0
  unfold valueStage
  simp only [hc, hch, hl, hst, hr, hd, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- **Block `b ≥ 1` of a stream**: the nine cells from `(17 b + 1) / 2 - 3` in the odd layout for
even `b` are the message's bytes from `136 b`. -/
theorem streamBlock_bytes {pre : List UInt8} (hpre : pre.length = 40) (S : List E) {b : ℕ}
    (hb : 1 ≤ b) :
    blockBytes (b % 2 == 0) (S.drop ((17 * b + 1) / 2 - 3)) = (pre ++ cellsBytes S).drop (rate * b) := by
  rw [List.drop_append, List.drop_eq_nil_of_le (as := pre) (by rw [hpre]; simp only [rate]; omega),
    List.nil_append, hpre]
  rcases Nat.even_or_odd' b with ⟨t, rfl | rfl⟩
  · simp only [blockBytes, show 2 * t % 2 = 0 by omega, beq_self_eq_true, ↓reduceIte,
      cellsBytes_drop, List.drop_drop]
    congr 1; simp only [rate]; omega
  · simp only [blockBytes, show (2 * t + 1) % 2 = 1 by omega, beq_iff_eq, one_ne_zero, ↓reduceIte,
      cellsBytes_drop]
    congr 1; simp only [rate]; omega

/-! ## The chain -/

/-- **A chain of rows absorbs a message**: row `b < B` absorbs, into the state it continues (zero
for the first), a block whose first `136` bytes are the message's from `136 b`. -/
theorem stream_chain {M : List UInt8} {B : ℕ} {O : ℕ → KeccakState} {X : ℕ → List UInt8}
    (hX : ∀ b < B, (X b).take rate = (M.drop (rate * b)).take rate)
    (hO : ∀ b < B, O b = absorbBlock (chainPrev zeroState O b) (X b)) :
    ∀ j ≤ B, chainPrev zeroState O j = absorbChunks j zeroState M := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [chainPrev, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, hO j (by omega),
      ih (by omega), ← absorbBlock_take, hX j (by omega), ← absorbChunks_succ]

/-- **The chain's last state is Keccak-256's**: its message's first `136 B` bytes are the padded
data, `B` the data's blocks. -/
theorem stream_keccak {M data : List UInt8} {B : ℕ} {S : KeccakState}
    (hB : B = data.length / rate + 1) (hM : M.take (rate * B) = padBytes data)
    (hS : S = absorbChunks B zeroState M) : digestOf S = keccak256 data := by
  rw [keccak256_eq_absorbChunks, hS, ← hB, ← absorbChunks_take, hM]

/-- **A chain of rows computes the scheme's hash**: its last output's value is the truncated hash of
the data whose padded blocks the rows absorb. -/
theorem stream_value {M data : List UInt8} {B : ℕ} {O : ℕ → KeccakState} {X : ℕ → List UInt8}
    (hX : ∀ b < B, (X b).take rate = (M.drop (rate * b)).take rate)
    (hO : ∀ b < B, O b = absorbBlock (chainPrev zeroState O b) (X b))
    (hB : B = data.length / rate + 1) (hM : M.take (rate * B) = padBytes data) :
    outputValue (O (B - 1)) = HashSig.littleEndianBytes 18 (HashSig.truncateHash
      (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data))) := by
  have hc := stream_chain hX hO B le_rfl
  rw [chainPrev, ite_eq_right (show ¬ B = 0 by rw [hB]; exact Nat.succ_ne_zero _)] at hc
  rw [le18_keccakHash, outputValue_eq_take, stream_keccak hB hM hc]

/-- A padded block of fewer than `135` bytes: the bytes, `0x01`, zeros, `0x80`. -/
theorem padBlock_eq (r : List UInt8) (h : r.length < 135) :
    padBlock r = r ++ [1] ++ List.replicate (134 - r.length) 0 ++ [0x80] := by
  apply ext_getD (by rw [length_padBlock _ (by simp only [rate]; omega)]; simp [rate]; omega)
  intro j hj
  rw [length_padBlock _ (by simp only [rate]; omega)] at hj
  rw [padBlock_getD _ h hj]
  by_cases h1 : j < r.length
  · rw [ite_eq_left h1, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ h1]
  rw [ite_eq_right h1, List.append_assoc, List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem?_getD]
  simp only [List.singleton_append, List.getElem?_cons, List.getElem?_append,
    List.getElem?_replicate, List.length_replicate]
  split_ifs <;> simp_all <;> omega

/-- A flattened map over `0 … n - 1` is one over a function on `Fin n`. -/
theorem flatMap_range_ofFn {α β : Type} {F : β → List α} : ∀ {n : ℕ} (g : ℕ → List α)
    (vals : Fin n → β), (∀ i : Fin n, g i.val = F (vals i)) →
      (List.range n).flatMap g = (List.ofFn vals).flatMap F
  | 0, _, _, _ => by simp
  | n + 1, g, vals, h => by
    rw [List.range_succ, List.ofFn_succ_last, List.flatMap_append, List.flatMap_append,
      flatMap_range_ofFn g (fun i ↦ vals i.castSucc) (fun i ↦ h i.castSucc),
      List.flatMap_singleton, List.flatMap_singleton, ← h (Fin.last n)]
    rfl

/-- **The stream's values**: when each value's window holds the bytes of `vals i`, the cells' first
`18 n` bytes are the values laid out. -/
theorem stream_payload {S : List E} {n : ℕ} (vals : Fin n → BitVec (8 * 18))
    (hv : ∀ i : Fin n, streamWindow ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
      (S.getD (18 * i.val / 16) 0) (S.getD (18 * i.val / 16 + 1) 0) =
        HashSig.littleEndianBytes 18 (vals i))
    (hS : ∀ i : Fin n, 18 * i.val / 16 + 1 < S.length) :
    (cellsBytes S).take (18 * n) = (List.ofFn vals).flatMap (HashSig.littleEndianBytes 18) := by
  rw [take_eq_flatMap_values]
  exact flatMap_range_ofFn _ _ fun i ↦ by rw [← hv i, streamWindow_cellsBytes S i.val (hS i)]

/-- Two lists agreeing on their first `n` bytes agree on a block inside them. -/
theorem block_of_take {L L' : List UInt8} {n : ℕ} (h : L.take n = L'.take n) {b : ℕ}
    (hb : rate * (b + 1) ≤ n) : (L.drop (rate * b)).take rate = (L'.drop (rate * b)).take rate := by
  have e : ∀ X : List UInt8, (X.drop (rate * b)).take rate = ((X.take n).drop (rate * b)).take rate := by
    intro X
    rw [List.drop_take, List.take_take, min_eq_left (by simp only [rate] at *; omega)]
  rw [e L, e L', h]

/-- **A stream closed by two padding cells**: the cells `1` and `2^63` after `T` close the padded
message `pre ‖ cellsBytes T` when they end a block. -/
theorem stream_padCells {pre : List UInt8} (hpre : pre.length = 40) (T : List E) (B : ℕ)
    (hB : 40 + 16 * T.length + 24 = rate * B) :
    (pre ++ cellsBytes (T ++ [LeanVM.Guest.word 1 0, LeanVM.Guest.word (2 ^ 63) 0])).take (rate * B) =
      padBytes (pre ++ cellsBytes T) := by
  have hcl : cellsBytes [LeanVM.Guest.word 1 0, LeanVM.Guest.word (2 ^ 63) 0] =
      [1] ++ List.replicate 22 0 ++ [0x80] ++ List.replicate 8 0 := by decide
  have hlen : (pre ++ cellsBytes T).length = 40 + 16 * T.length := by simp [hpre]
  have hq : (pre ++ cellsBytes T).length / rate = B - 1 := by
    rw [hlen]; simp only [rate] at hB ⊢; omega
  rw [cellsBytes_append, hcl, padBytes, hq, ← List.append_assoc]
  rw [show [1] ++ List.replicate 22 (0 : UInt8) ++ [0x80] ++ List.replicate 8 0 =
    ([1] ++ List.replicate 22 0 ++ [0x80]) ++ List.replicate 8 0 by simp,
    ← List.append_assoc, List.take_left' (by simp; simp only [rate] at hB ⊢; omega)]
  rw [padBlock_eq _ (by simp only [List.length_drop, hlen, rate] at hB ⊢; omega)]
  have e : 134 - (List.drop (rate * (B - 1)) (pre ++ cellsBytes T)).length = 22 := by
    simp only [List.length_drop, hlen, rate] at hB ⊢; omega
  rw [e]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take _ _), List.take_append_drop]
  simp only [List.append_assoc]

/-- The padding block alone in the odd layout: `y` in cell `0` (byte `0`'s `0x01`) and `2^127` in
cell `8` (the last byte's `0x80`). -/
theorem padOnly_blockBytes :
    blockBytes true [LeanVM.Guest.word 0 1, 0, 0, 0, 0, 0, 0, 0, LeanVM.Guest.word 0 (2 ^ 63)] =
      padBlock [] := by decide


end
end LeanVM.Guest.B1.Sig
