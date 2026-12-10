/-
  LeanVM.Guest.B1.Sig.KStream

  A packed stream of values hashed over continued `KECCAK` rows: the rows absorb Keccak-256 of the
  prefix and the stream's bytes, and a stream write's window is the value at its byte.
-/

module

public import LeanVM.Guest.B1.Sig.KRow
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.Value.KeccakChain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# A packed stream

Both schemes hash a list of 18-byte values after a 40-byte prefix `P ‖ ADRSc` (a one-time key's
chain ends, the FORS roots). The guest holds the values packed in a run of cells `S`, value `i` at
byte `18 i` (`streamWindow_cellsBytes`): the row that computes it writes it there (`sw`), in cells
`18 i / 16` and the next. The message `pre ‖ cellsBytes S` is absorbed one row a block: the first a
fresh odd row over the prefix's three cells and `S`'s first six, its capacity cells zero
(`keccakInput_streamHead`); block `b ≥ 1` a plain row whose cells are the state the row before
wrote (`st`) plus the nine stream cells from `(17 b + 1) / 2 - 3`, in the odd layout for even `b`
(`KeccakHolds.out_stream`, `streamBlock_bytes`). The padding is cells after the values, in the
stream or in the last row (`take_padded`, `stream_padCells`, `stream_padLane`, `stream_padCells5`).
A chain of such rows absorbs the message (`stream_chain`), whose digest is Keccak-256 of the padded
data (`stream_keccak`, `stream_digest`, `stream_value`).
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

/-- A fresh odd row's lanes from `5` on are its cells' (the address lanes are `3` and `4`). -/
theorem lane_prefixState_cells {f : KeccakFlags} (hodd : f.odd = true) (hsh : f.shift = none)
    (cells : Fin 13 → E) (imm : K) {l : ℕ} (hl : 5 ≤ l) (hl' : l < 25) :
    Keccak.lane (prefixState f cells imm) l =
      ((cells ⟨(l + 1) / 2, by omega⟩).limb ⟨(l + 1) % 2, by omega⟩).lane := by
  have e : Keccak.lane (prefixState f cells imm) l =
      Keccak.lane (stateOfCells (withImmediate cells imm) true) l := by
    unfold prefixState
    rcases f.kp with _ | _ <;> simp [lane_vset, hodd, hsh, show l ≠ 3 ∧ l ≠ 4 by omega]
  rw [e, lane_stateOfCells_odd _ hl', withImmediate, ite_eq_right (by simp; omega)]

/-- **A stream's first row**: a fresh odd row, no shift and no value, its prefix `pre`, its cells
`3` to `8` the stream's first six and its capacity cells zero, absorbs `pre ‖ cellsBytes S` into the
zero state. -/
theorem prefixState_streamHead {f : KeccakFlags} (hodd : f.odd = true) (hsh : f.shift = none)
    {cells : Fin 13 → E} {imm : K} {pre : List UInt8} (hp : RowPrefix f cells imm pre) {S : List E}
    (hS : ∀ c : Fin 13, 3 ≤ c.val → c.val < 9 → cells c = S.getD (c.val - 3) 0)
    (hcap : ∀ c : Fin 13, 9 ≤ c.val → cells c = 0) :
    prefixState f cells imm = xorRate zeroState (pre ++ cellsBytes S) := by
  apply eq_xorRate_zeroState
  · intro l hl17
    by_cases hl5 : l < 5
    · rw [lane_prefixState_low hodd hp hl5]
      apply eq_of_bytes
      intro k hk
      rw [byteOf_lane _ _ hk, byteOf_lane _ _ hk, List.getD_append _ _ _ _
        (by simp [hp.length]; omega)]
    · rw [lane_prefixState_cells hodd hsh _ _ (by omega) (by omega), leLane_eq_drop,
        List.drop_append, List.drop_eq_nil_of_le (by rw [hp.length]; omega),
        List.nil_append, hp.length, show 8 * l - 40 = 8 * (l - 5) by omega, ← leLane_eq_drop,
        leLane_cellsBytes, hS _ (by simp; omega) (by simp; omega)]
      interval_cases l <;> rfl
  · intro l hl hl'
    rw [lane_prefixState_cells hodd hsh _ _ (by omega) hl', hcap _ (by simp; omega), limb_zero_E]
    rfl

/-- **A stream's first row's input**: with neither a value nor a stream write, the row's input is
`pre ‖ cellsBytes S` XORed into the zero state. -/
theorem keccakInput_streamHead {f : KeccakFlags} (hodd : f.odd = true) (hsh : f.shift = none)
    (hst : f.start = false) (hch : f.chain = false) (hl : f.nodeL = false) (hr : f.nodeR = false)
    (hd : f.dig = false) (he : f.enc = false) {cells : Fin 13 → E} {imm : K} {pre : List UInt8}
    (hp : RowPrefix f cells imm pre) {S : List E}
    (hS : ∀ c : Fin 13, 3 ≤ c.val → c.val < 9 → cells c = S.getD (c.val - 3) 0)
    (hcap : ∀ c : Fin 13, 9 ≤ c.val → cells c = 0) (v : List UInt8) :
    keccakInput f cells imm v = some (xorRate zeroState (pre ++ cellsBytes S)) := by
  rw [keccakInput_stages _ _ _ _ hp.low0, prefixState_streamHead hodd hsh hp hS hcap]
  generalize xorRate zeroState (pre ++ cellsBytes S) = s0
  unfold valueStage
  simp only [hch, hl, hst, hr, hd, he, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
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

/-- **Block `b ≥ 1` of a stream continues the state `O`**: a plain row whose cells are those of
`O` in block `b`'s layout plus the stream's nine cells from `(17 b + 1) / 2 - 3` (the capacity cells
`O`'s) writes `absorbBlock O` of the message's bytes from `136 b`. -/
theorem _root_.LeanVM.Guest.Core.KeccakHolds.out_stream {flags : KeccakFlags} {ins outs : List E}
    {imm : ℕ} {v : Vector UInt8 18} (h : Core.KeccakHolds flags ins outs imm v)
    (hf : plainFlags flags = true) {b : ℕ} (hb : 1 ≤ b) (hodd : flags.odd = (b % 2 == 0))
    {pre : List UInt8} (hpre : pre.length = 40) {S : List E} {O : KeccakState}
    (hI : ∀ c : Fin 13, withImmediate (Core.cells13 ins) (K.ofBits imm) c =
      cellsOfState O flags.odd c + if c.val < 9 then (S.drop ((17 * b + 1) / 2 - 3)).getD c 0 else 0) :
    Core.KeccakWrites flags (absorbBlock O ((pre ++ cellsBytes S).drop (rate * b))) outs := by
  have := h.out_block hf hI
  rwa [hodd, streamBlock_bytes hpre S hb] at this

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

/-- **A stream's rows compute Keccak-256**: a first row over `pre ‖ cellsBytes S` from the zero
state (`keccakInput_streamHead`) and rows `1 ≤ b < B` continuing the row before with the message's
bytes from `136 b` (`KeccakHolds.out_stream`), the message's first `B` blocks the padded data: the
last row's value is the digest's first `18` bytes. -/
theorem stream_digest {pre data : List UInt8} {S : List E} {B : ℕ} {O : ℕ → KeccakState}
    (h0 : O 0 = keccakF1600 (xorRate zeroState (pre ++ cellsBytes S)))
    (hO : ∀ b, 1 ≤ b → b < B → O b = absorbBlock (O (b - 1)) ((pre ++ cellsBytes S).drop (rate * b)))
    (hB : B = data.length / rate + 1) (hM : (pre ++ cellsBytes S).take (rate * B) = padBytes data) :
    outputValue (O (B - 1)) = (digestBytes (keccak256 data)).take 18 := by
  have hO' : ∀ b < B, O b = absorbBlock (chainPrev zeroState O b) ((pre ++ cellsBytes S).drop (rate * b)) := by
    intro b hb
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · rw [h0, chainPrev, ite_eq_left rfl, Nat.mul_zero, List.drop_zero, absorbBlock_eq]
    · rw [chainPrev, ite_eq_right (by omega), hO b hb1 hb]
  have hc := stream_chain (X := fun b ↦ (pre ++ cellsBytes S).drop (rate * b)) (fun _ _ ↦ rfl) hO' B le_rfl
  rw [chainPrev, ite_eq_right (by rw [hB]; exact Nat.succ_ne_zero _)] at hc
  rw [outputValue_eq_take, stream_keccak hB hM hc]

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

/-- **Bytes closed by the padding**: `d` followed by `0x01`, `z` zeros and `0x80` that end a block
are the padded `d`. -/
theorem take_padded (d rest : List UInt8) {z B : ℕ} (hz : z ≤ 134) (hB : d.length + z + 2 = rate * B) :
    (d ++ ([1] ++ List.replicate z 0 ++ [0x80] ++ rest)).take (rate * B) = padBytes d := by
  have hq : d.length / rate = B - 1 := by simp only [rate] at hB ⊢; omega
  have hr : (d.drop (rate * (B - 1))).length = 134 - z := by
    simp only [List.length_drop, rate] at hB ⊢; omega
  rw [padBytes, hq, padBlock_eq _ (by omega), hr, show 134 - (134 - z) = z by omega]
  simp only [List.append_assoc]
  rw [← List.append_assoc (List.take _ _), List.take_append_drop]
  have e : d ++ ([1] ++ (List.replicate z 0 ++ ([0x80] ++ rest))) =
      (d ++ ([1] ++ (List.replicate z 0 ++ [0x80]))) ++ rest := by simp
  rw [e, List.take_left' (by simp; omega)]

/-- **A stream closed by two padding cells**: the cells `1` and `2^63` after `T` close the padded
message `pre ‖ cellsBytes T` when they end a block. -/
theorem stream_padCells {pre : List UInt8} (hpre : pre.length = 40) (T : List E) (B : ℕ)
    (hB : 40 + 16 * T.length + 24 = rate * B) :
    (pre ++ cellsBytes (T ++ [LeanVM.Guest.word 1 0, LeanVM.Guest.word (2 ^ 63) 0])).take (rate * B) =
      padBytes (pre ++ cellsBytes T) := by
  have hcl : cellsBytes [LeanVM.Guest.word 1 0, LeanVM.Guest.word (2 ^ 63) 0] =
      [1] ++ List.replicate 22 0 ++ [0x80] ++ List.replicate 8 0 := by decide
  rw [cellsBytes_append, hcl, ← List.append_assoc]
  exact take_padded _ _ (by norm_num) (by simp [hpre]; omega)

/-- **A stream whose last cell's high limb opens the padding**: the cell `(l, 1)` after `T`, then
seven zero cells and `2^63`, close the padded message `pre ‖ cellsBytes T ‖ l` when they end a
block. -/
theorem stream_padLane {pre : List UInt8} (hpre : pre.length = 40) (T : List E) (l : K) (B : ℕ)
    (hB : 40 + 16 * T.length + 136 = rate * B) :
    (pre ++ cellsBytes (T ++ E.ofLimbs l (K.ofBits 1) :: [0, 0, 0, 0, 0, 0, 0,
      LeanVM.Guest.word (2 ^ 63) 0])).take (rate * B) = padBytes (pre ++ cellsBytes T ++ K.toBytes l) := by
  have hcl : K.toBytes (K.ofBits 1) ++ cellsBytes [0, 0, 0, 0, 0, 0, 0, LeanVM.Guest.word (2 ^ 63) 0] =
      [1] ++ List.replicate 126 0 ++ [0x80] ++ List.replicate 8 0 := by decide
  have e : cellBytes (E.ofLimbs l (K.ofBits 1)) = K.toBytes l ++ K.toBytes (K.ofBits 1) := rfl
  rw [cellsBytes_append, cellsBytes_cons, e, List.append_assoc, hcl, ← List.append_assoc, ← List.append_assoc]
  exact take_padded _ _ (by norm_num) (by simp [hpre, K.toBytes]; omega)

/-- **A stream closed by its padding cells**: the cells `1`, three zeros and `y · 2^63` after `T`
close the padded message `pre ‖ cellsBytes T` when they end a block. -/
theorem stream_padCells5 {pre : List UInt8} (hpre : pre.length = 40) (T : List E) (B : ℕ)
    (hB : 40 + 16 * T.length + 80 = rate * B) :
    (pre ++ cellsBytes (T ++ [LeanVM.Guest.word 1 0, 0, 0, 0, LeanVM.Guest.word 0 (2 ^ 63)])).take
        (rate * B) = padBytes (pre ++ cellsBytes T) := by
  have hcl : cellsBytes [LeanVM.Guest.word 1 0, 0, 0, 0, LeanVM.Guest.word 0 (2 ^ 63)] =
      [1] ++ List.replicate 78 0 ++ [0x80] ++ [] := by decide
  rw [cellsBytes_append, hcl, ← List.append_assoc]
  exact take_padded _ _ (by norm_num) (by simp [hpre]; omega)

/-- The padding block alone in the odd layout: `y` in cell `0` (byte `0`'s `0x01`) and `2^127` in
cell `8` (the last byte's `0x80`). -/
theorem padOnly_blockBytes :
    blockBytes true [LeanVM.Guest.word 0 1, 0, 0, 0, 0, 0, 0, 0, LeanVM.Guest.word 0 (2 ^ 63)] =
      padBlock [] := by decide


end
end LeanVM.Guest.B1.Sig
