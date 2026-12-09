/-
  LeanVM.Guest.B1.Sig.XmssPath

  `verify_lean_xmss`'s leaf index, one-time key's leaf and authentication path, read off its
  commands at the table reader.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.KRow
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.B1.Sig.KNode
public import LeanVM.Guest.B1.Sig.KStream
public import LeanVM.Guest.CoreKeccak
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.Tower
import Common.Codec
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The index, the leaf and the path

* `xIndex_sound`: the windows' dispatches take their arms below `256`, and the arms pin `his[w]`
  to the leaf index they spell, shifted by `8 w`, an index below `2^32`.
* `xLeaf_sound`: the one-time key's ten rows (`xLeaf`) over the stream absorb `P`, the leaf's
  address and the 72 chain ends (the stream's windows, `xEnd`), padded: the last row's value is the
  leaf `LeanXmss.Verification.leafHash`, named by the token at `tk 11`.
* `xPath_sound`: from that token, the 32 node rows (`xNode`), each with a hinted sibling that fits
  its row (`CmdFits`), fold the leaf into the root the top node writes into the claim's cells `3`
  and `4` (`xRootBytes`): `LeanXmss.Verification.treeFold` of the path. A node's address is lane
  `3`'s type and lane `4`'s level and index under the shift (`node_prefix`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : XName → E}

/-- The exponent of `g^a`, `a < 256`. -/
theorem logG_gen_pow_256 {a : ℕ} (ha : a < 256) : logG (gen ^ a) 256 = a :=
  logG_eq ha (by norm_num) (gen_pow_eq_ofK a)

/-- **A window's dispatch**: it takes the arm `xWin ρ w < 256`, the word `g^(xWin ρ w)`. -/
theorem xWindow_arm {w : ℕ} (h : Cmd.SatList rd ρ (xWindow w)) :
    xWin ρ w < 256 ∧ ρ (.win w) = gen ^ xWin ρ w ∧ Cmd.SatList rd ρ (xWindowArm w (xWin ρ w)) := by
  simp only [xWindow, Cmd.SatList] at h
  have hm := h.2.1
  simp only [Cmd.Sat, Tm.eval] at hm
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp hm
  simp only [List.length_map, List.length_range] at hi
  rw [zero_add, ← gen_pow_eq_ofK] at e
  have ha : xWin ρ w = i := by rw [xWin, e, logG_gen_pow_256 hi]
  rw [ha]
  exact ⟨hi, e, by simpa using hs⟩

/-- An arm's last command pins `his[w]`. -/
theorem xWindowArm_his {w b : ℕ} (h : Cmd.SatList rd ρ (xWindowArm w b)) :
    ρ (.his w) = (hisTerm w b).eval ρ := by
  rw [xWindowArm, Cmd.satList_append] at h
  simpa [Cmd.SatList, Cmd.Sat, Tm.eval] using h.2

/-- **The index shifts**: with every window's arm below `256`, `his[w]` is the leaf index above bit
`8w`. -/
theorem xHis_eq {k : ℕ → ℕ} (hk : ∀ w < 4, k w < 256)
    (hp : ∀ w < 4, ρ (.his w) = (hisTerm w (k w)).eval ρ) :
    ∀ w < 4, ρ (.his w) =
      eOfNat ((k 0 + 2 ^ 8 * k 1 + 2 ^ 16 * k 2 + 2 ^ 24 * k 3) / 2 ^ (8 * w)) := by
  have k0 := hk 0 (by omega)
  have k1 := hk 1 (by omega)
  have k2 := hk 2 (by omega)
  have k3 := hk 3 (by omega)
  have step : ∀ w < 3, ∀ a, a < 2 ^ 24 → ρ (.his (w + 1)) = eOfNat a →
      ρ (.his w) = eOfNat (2 ^ 8 * a + k w) := by
    intro w hw a ha e
    have hmul : ρ (.his (w + 1)) * word 256 0 = eOfNat (2 ^ 8 * a) := by
      rw [e, word_eOfNat, mul_comm, show (256 : ℕ) = 2 ^ 8 from rfl,
        eOfNat_two_pow_mul (by omega)]
    rw [hp w (by omega), hisTerm, ite_eq_right (by omega)]
    split
    · rename_i h0; simp only [Tm.eval, hmul, h0, add_zero]
    · simp only [Tm.eval, hmul]
      rw [word_eOfNat, eOfNat_add_of_lt (by have := hk w (by omega); omega)]
  have e3 : ρ (.his 3) = eOfNat (k 3) := by
    rw [hp 3 (by omega), hisTerm, ite_eq_left rfl]
    simp [Tm.eval, word_eOfNat]
  have e2 := step 2 (by omega) (k 3) (by omega) e3
  have e1 := step 1 (by omega) _ (by omega) e2
  have e0 := step 0 (by omega) _ (by omega) e1
  intro w hw
  interval_cases w
  · rw [e0]; congr 1; omega
  · rw [e1]; congr 1; omega
  · rw [e2]; congr 1; omega
  · rw [e3]; congr 1; omega

/-- **The leaf index the windows spell.** -/
theorem xIndex_sound (h : Cmd.SatList rd ρ (unroll 0 4 xWindow)) :
    (∀ w < 4, xWin ρ w < 256 ∧ ρ (.win w) = gen ^ xWin ρ w ∧
      Cmd.SatList rd ρ (xWindowArm w (xWin ρ w))) ∧
    xIdx ρ < 2 ^ 32 ∧ ∀ w < 4, ρ (.his w) = eOfNat (xIdx ρ / 2 ^ (8 * w)) := by
  have hw : ∀ w < 4, Cmd.SatList rd ρ (xWindow w) := fun w hw =>
    (Cmd.satList_unroll _ _ _).mp h w (Nat.zero_le _) hw
  have ha := fun w (hw' : w < 4) => xWindow_arm (hw w hw')
  refine ⟨ha, ?_, ?_⟩
  · have := (ha 0 (by omega)).1; have := (ha 1 (by omega)).1
    have := (ha 2 (by omega)).1; have := (ha 3 (by omega)).1
    unfold xIdx; omega
  · exact xHis_eq (fun w hw => (ha w hw).1)
      (fun w hw' => xWindowArm_his (ha w hw').2.2)

private theorem getD_take_lt (l : List UInt8) {n j : ℕ} (hj : j < n) : (l.take n).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, hj]

private theorem length_toBytes (c : E) : c.toBytes.length = 16 := by
  simp [E.toBytes, K.toBytes]

/-- The stream's cells as the leaf's rows read them: the hinted cells, then the padding's two. -/
def xStreamCells (ρ : XName → E) : List E := (List.range 83).map fun m => (stCell m).eval ρ

theorem length_xStreamCells (ρ : XName → E) : (xStreamCells ρ).length = 83 := by
  simp [xStreamCells]

theorem getD_xStreamCells (ρ : XName → E) {m : ℕ} (hm : m < 81) :
    (xStreamCells ρ).getD m 0 = ρ (.st m) := by
  rw [xStreamCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp [stCell, show m ≠ 81 ∧ m ≠ 82 by omega, Tm.eval]

/-- **The ends tile the stream**: its first `1296` bytes are the 72 ends. -/
theorem xEnds_tile (ρ : XName → E) :
    (cellsBytes (xStreamCells ρ)).take 1296 = (List.range 72).flatMap (xEnd ρ) := by
  rw [show (1296 : ℕ) = 18 * 72 from rfl, take_eq_flatMap_values]
  refine List.flatMap_congr fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hc : xEndCell i = 18 * i / 16 := by unfold xEndCell; omega
  rw [xEnd, hc, ← getD_xStreamCells ρ (by omega), ← getD_xStreamCells ρ (by omega),
    streamWindow_cellsBytes _ _ (by rw [length_xStreamCells]; omega)]

/-- The 72 ends, the one-time key's payload. -/
def xEnds (ρ : XName → E) : List UInt8 := (List.range 72).flatMap (xEnd ρ)

theorem length_xEnds (ρ : XName → E) : (xEnds ρ).length = 1296 := by
  rw [xEnds, List.length_flatMap]
  simp [length_xEnd]

theorem length_thPrefix (P : HashSig.PublicParameter) (A : LeanXmss.AddressFields) :
    (HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes A).length = 40 := by
  simp [HashSig.littleEndianBytes, LeanXmss.addressBytes, HashSig.bigEndianBytes]

/-- **The stream's cells hold the padded key input from byte `40`**, after a 40-byte prefix. -/
theorem xStream_padBytes {pre : List UInt8} (hpre : pre.length = 40) (ρ : XName → E) :
    (padBytes (pre ++ xEnds ρ)).drop 40 = (cellsBytes (xStreamCells ρ)).take 1320 := by
  have hl : (pre ++ xEnds ρ).length = 1336 := by rw [List.length_append, hpre, length_xEnds]
  apply ext_getD
  · rw [List.length_drop, length_padBytes, List.length_take, length_cellsBytes, length_xStreamCells, hl]
    rfl
  intro j hj
  rw [List.length_drop, length_padBytes, hl] at hj
  simp only [rate] at hj
  rw [List.getD_drop, getD_padBytes _ (by rw [hl]; simp only [rate]; omega), hl,
    getD_take_lt _ (by omega)]
  have hd : (pre ++ xEnds ρ).getD (40 + j) 0 = (xEnds ρ).getD j 0 := by
    rw [getD_append_right' (by rw [hpre]; omega), hpre, Nat.add_sub_cancel_left]
  rw [hd]
  by_cases h : j < 1296
  · rw [ite_eq_right (show ¬ 40 + j = 1336 by omega),
      ite_eq_right (show ¬ 40 + j = rate * (1336 / rate + 1) - 1 by simp only [rate]; omega),
      UInt8.xor_zero, UInt8.xor_zero, xEnds,
      ← xEnds_tile, getD_take_lt _ h]
  · rw [getD_of_length_le (by rw [length_xEnds]; omega), getD_cellsBytes]
    have e81 : (xStreamCells ρ).getD 81 0 = word 1 0 := by
      simp [xStreamCells, stCell, Tm.eval, List.getD_eq_getElem?_getD]
    have e82 : (xStreamCells ρ).getD 82 0 = word (2 ^ 63) 0 := by
      simp [xStreamCells, stCell, Tm.eval, List.getD_eq_getElem?_getD]
    interval_cases j <;> simp only [Nat.reduceDiv, Nat.reduceMod, e81, e82] <;> decide

/-- An address's first nine bytes, its layer and tree, are zero. -/
theorem addressBytes_getD_lt (A : LeanXmss.AddressFields) {j : ℕ} (hj : j < 9) :
    (LeanXmss.addressBytes A).getD j 0 = 0 := by
  interval_cases j <;> simp [LeanXmss.addressBytes, HashSig.bigEndianBytes, List.getD_eq_getElem?_getD]

theorem length_littleEndianBytes18 (P : HashSig.PublicParameter) :
    (HashSig.littleEndianBytes 18 P).length = 18 := by
  simp [HashSig.littleEndianBytes]

/-- **The prefix's lanes `0` to `2` are `P`'s.** -/
theorem leLane_thPrefix_P (P : HashSig.PublicParameter) (A : LeanXmss.AddressFields) {l : ℕ}
    (hl : l < 3) :
    littleEndianLane (HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes A) l =
      littleEndianLane (HashSig.littleEndianBytes 18 P) l := by
  apply eq_of_bytes
  intro k hk
  rw [byteOf_lane _ _ hk, byteOf_lane _ _ hk]
  by_cases h : 8 * l + k < 18
  · rw [List.getD_append _ _ _ _ (by rw [length_littleEndianBytes18]; exact h)]
  · rw [List.getD_append_right _ _ _ _ (by rw [length_littleEndianBytes18]; omega),
      length_littleEndianBytes18, addressBytes_getD_lt _ (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_littleEndianBytes18]; omega)]
    rfl

/-- **The prefix's lane `3`**: the address's type and key pair, read big endian. -/
theorem leLane_thPrefix_3 (P : HashSig.PublicParameter) {t kp w2 w3 : ℕ} (ht : t < 256)
    (hkp : kp < 2 ^ 32) :
    littleEndianLane (HashSig.littleEndianBytes 18 P ++
        LeanXmss.addressBytes (LeanXmss.addressFields t kp w2 w3)) 3 =
      byteSwap (UInt64.ofNat (t * 2 ^ 32 + kp)) := by
  apply eq_of_bytes
  intro k hk
  rw [byteOf_lane _ _ hk, byteOf_byteSwap _ hk, byteOf_ofNat' _ (by omega),
    List.getD_append_right _ _ _ _ (by rw [length_littleEndianBytes18]; omega),
    length_littleEndianBytes18]
  apply UInt8.toNat_inj.mp
  interval_cases k <;>
    simp [LeanXmss.addressBytes, LeanXmss.addressFields, HashSig.bigEndianBytes,
      List.getD_eq_getElem?_getD, UInt8.toNat_ofNat', UInt8.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;>
    omega

/-- **The prefix's lane `4`**: the address's two words, read big endian. -/
theorem leLane_thPrefix_4 (P : HashSig.PublicParameter) {t kp w2 w3 : ℕ} (hw2 : w2 < 2 ^ 32)
    (hw3 : w3 < 2 ^ 32) :
    littleEndianLane (HashSig.littleEndianBytes 18 P ++
        LeanXmss.addressBytes (LeanXmss.addressFields t kp w2 w3)) 4 =
      byteSwap (UInt64.ofNat (w2 * 2 ^ 32 + w3)) := by
  apply eq_of_bytes
  intro k hk
  rw [byteOf_lane _ _ hk, byteOf_byteSwap _ hk, byteOf_ofNat' _ (by omega),
    List.getD_append_right _ _ _ _ (by rw [length_littleEndianBytes18]; omega),
    length_littleEndianBytes18]
  apply UInt8.toNat_inj.mp
  interval_cases k <;>
    simp [LeanXmss.addressBytes, LeanXmss.addressFields, HashSig.bigEndianBytes,
      List.getD_eq_getElem?_getD, UInt8.toNat_ofNat', BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;>
    omega


/-! ## The one-time key's leaf -/

/-- The leaf's prefix: `P`, then the leaf's address (type `1`, key pair the index). -/
def leafPre (P : HashSig.PublicParameter) (idx : ℕ) : List UInt8 :=
  HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes (LeanXmss.addressFields 1 idx 0 0)

/-- The message the key's rows absorb: the prefix, then the stream's cells. -/
def leafMsg (pre : List UInt8) (ρ : XName → E) : List UInt8 :=
  pre ++ cellsBytes (xStreamCells ρ)

/-- **The rows' message holds the padded key input.** -/
theorem leafMsg_take {pre : List UInt8} (hp : pre.length = 40) (ρ : XName → E) :
    (leafMsg pre ρ).take 1360 = padBytes (pre ++ xEnds ρ) := by
  have hl : (pre ++ xEnds ρ).length = 1336 := by rw [List.length_append, hp, length_xEnds]
  have e1 : (padBytes (pre ++ xEnds ρ)).take 40 = pre := by
    apply ext_getD (by rw [List.length_take, length_padBytes, hl, hp]; rfl)
    intro j hj
    rw [List.length_take, length_padBytes, hl] at hj
    have hj40 : j < 40 := by simp only [rate] at hj; omega
    rw [getD_take_lt _ hj40, getD_padBytes _ (by rw [hl]; simp only [rate]; omega), hl,
      ite_eq_right (show ¬ j = 1336 by omega),
      ite_eq_right (show ¬ j = rate * (1336 / rate + 1) - 1 by simp only [rate]; omega),
      UInt8.xor_zero, UInt8.xor_zero, getD_append_left' (by rw [hp]; exact hj40)]
  rw [← List.take_append_drop 40 (padBytes (pre ++ xEnds ρ)), e1, xStream_padBytes hp, leafMsg,
    show (1360 : ℕ) = 40 + 1320 from rfl, List.take_add, List.take_left' hp, List.drop_left' hp]

/-- The leaf's first block's message words. -/
def leafMsgs0 : List (Tm XName) :=
  [.v (.c 0), .v (.c 1), .add (.v (.his 0)) (kc (2 ^ 32)), .v (.st 0), .v (.st 1), .v (.st 2),
    .v (.st 3), .v (.st 4), .v (.st 5)]

/-- The leaf's first block's flags. -/
abbrev leafFlags0 : KeccakFlags := .ofBits { odd := true, more := true, kp := true }

/-- The P cells: `(z, P[0..8))` and `(P[8..16), P[16..18))`. -/
structure PCells (ρ : XName → E) (P : HashSig.PublicParameter) : Prop where
  c0 : ((ρ (.c 0)).limb 1).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 0
  c1 : ((ρ (.c 1)).limb 0).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 1
  c2 : ((ρ (.c 1)).limb 1).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 2

theorem cells9_leaf0 (ρ : XName → E) :
    cellsOf leafFlags0 (leafMsgs0.map (Tm.eval ρ)) = cells9 (leafMsgs0.map (Tm.eval ρ)) := by
  funext c; simp only [cellsOf, show leafFlags0.skips c = false by revert c; decide]; rfl

/-- **The leaf's first block's prefix** is `P` and the leaf's address. -/
theorem leaf0_prefix {P : HashSig.PublicParameter} (hP : PCells ρ P) {idx : ℕ} (hidx : idx < 2 ^ 32)
    (hhis : ρ (.his 0) = eOfNat idx) :
    RowPrefix leafFlags0 (cells9 (leafMsgs0.map (Tm.eval ρ))) (K.ofBits 0) (leafPre P idx) := by
  have hc2 : cells9 (leafMsgs0.map (Tm.eval ρ)) 2 = eOfNat (1 * 2 ^ 32 + idx) := by
    show ρ (.his 0) + word (2 ^ 32) 0 = _
    rw [hhis, word_eOfNat, add_comm, show (2 ^ 32 : ℕ) = 2 ^ 32 * 1 from rfl,
      eOfNat_add_of_lt hidx]
    congr 1
  refine ⟨length_thPrefix _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leafPre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c0
  · rw [leafPre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c1
  · rw [leafPre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c2
  · rw [leafPre, leLane_thPrefix_3 _ (by decide) hidx, lane3, hc2]
    rfl
  · rw [leafPre, leLane_thPrefix_4 _ (by decide) (by decide), lane4, hc2]
    show ((0 : K) + K.ofBits 0).lane = byteSwap (UInt64.ofNat (0 * 2 ^ 32 + 0))
    decide


/-! ## The path's nodes -/

/-- Node `r` of window `w` in arm `b`: its flags. -/
def nodeBits (w b r : ℕ) : KeccakFlagBits :=
  let sh : Option (Fin 8) := some ⟨7 - r, by omega⟩
  let l : Bool := b / 2 ^ r % 2 == 0
  if w = 3 ∧ r = 7 then { odd := true, w0 := true, w1 := true, nodeL := l, nodeR := !l, shift := sh, sw := some 2 }
  else { odd := true, more := true, nodeL := l, nodeR := !l, shift := sh }

/-- A node's message words. -/
def nodeMsgs (w : ℕ) : List (Tm XName) :=
  [.v (.c 0), .v (.c 1), winCell w, kc 0, kc 0, kc (2 ^ 32), kc 0, kc 0, kLast]

/-- A node's written words: the next token's run, the top node's the root's cells. -/
def nodeOuts (w r : ℕ) : List (Tm XName) :=
  if w = 3 ∧ r = 7 then [.v (.c 3), .v (.c 4)]
  else [.v (.tk (10 + 8 * w + r)), .v (.tk (10 + 8 * w + r + 1)), .v (.tk (10 + 8 * w + r + 2))]

theorem xNode_eq (w b r : ℕ) :
    xNode w b r = .keccak (nodeMsgs w) (.v (.tk (10 + 8 * w + r + 1))) (nodeOuts w r) (nodeImm w b r)
      (.ofBits (nodeBits w b r)) := by
  unfold xNode nodeBits nodeOuts nodeMsgs
  split <;> rfl

theorem nodeBits_valid (w b r : ℕ) : (nodeBits w b r).valid = true := by
  unfold nodeBits
  cases (b / 2 ^ r % 2 == 0) <;> split <;> rfl

theorem nodeFlags_bits (w b r : ℕ) :
    (KeccakFlags.ofBits (nodeBits w b r)).toKeccakFlagBits = nodeBits w b r := by
  rw [KeccakFlags.ofBits, dite_eq_left (nodeBits_valid w b r)]

/-- The window cell over `his[w + 1] = n`. -/
theorem nodeCell_limb0 (n : ℕ) : ((nodeCell (word n 0)).limb 0).lane = 33554432 := by
  show (K.ofBits 33554432 + (K.ofBits 0 * K.ofBits n + K.ofBits 256 * K.ofBits 0)).lane = _
  rw [show K.ofBits 0 = 0 from rfl, zero_mul, mul_zero, add_zero, add_zero]
  rfl

/-- **A node's address word**: level `8 w + r + 1` and the node's index. -/
theorem node_addrWord {w b r n idx : ℕ} (hw : w < 4) (hr : r < 8) (hidx : idx < 2 ^ 32)
    (hn : n = idx / 2 ^ (8 * w + 8)) (hb : b = idx / 2 ^ (8 * w) % 256) :
    ((nodeCell (word n 0)).limb 1 + K.ofBits (nodeImm w b r)) * K.inv (g ^ (r + 1)) =
      K.ofBits ((8 * w + r + 1) * 2 ^ 32 + idx / 2 ^ (8 * w + r + 1)) := by
  have hn' : n < 2 ^ 24 := by subst hn; interval_cases w <;> omega
  have hq : b / 2 ^ (r + 1) < 2 ^ (7 - r) := by subst hb; interval_cases r <;> omega
  have hnr : n * 2 ^ (7 - r) < 2 ^ 32 := by interval_cases r <;> omega
  rw [nodeImm, node_lane4 hr hn' (c := (8 * w + r + 1) * 2 ^ 32 + b / 2 ^ (r + 1))
    (by interval_cases w <;> interval_cases r <;> omega) rfl, ← K.ofBits_xor]
  congr 1
  have e3 : 2 ^ 32 * (8 * w + r + 1) + n * 2 ^ (7 - r) =
      2 ^ (7 - r) * (2 ^ (25 + r) * (8 * w + r + 1) + n) := by
    have h32 : 2 ^ (7 - r) * 2 ^ (25 + r) = 2 ^ 32 := by rw [← pow_add]; congr 1; omega
    rw [mul_add (2 ^ (7 - r)), ← mul_assoc, h32, mul_comm (2 ^ (7 - r)) n]
  rw [mul_comm _ (2 ^ 32), ← two_pow_mul_xor (lt_trans hq (Nat.pow_lt_pow_right (by norm_num) (by omega))),
    ← Nat.xor_assoc, Nat.xor_comm (n * _), two_pow_mul_xor hnr, e3, two_pow_mul_xor hq,
    ← e3]
  subst hn hb
  interval_cases w <;> interval_cases r <;> omega

theorem nodeFlags_field {w b r : ℕ} {α : Type} (get : KeccakFlagBits → α) :
    get (KeccakFlags.ofBits (nodeBits w b r)).toKeccakFlagBits = get (nodeBits w b r) := by
  rw [nodeFlags_bits]

theorem node_kp (w b r : ℕ) : (KeccakFlags.ofBits (nodeBits w b r)).kp = false := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).kp = (nodeBits w b r).kp from
    nodeFlags_field (·.kp)]
  unfold nodeBits; split <;> rfl

theorem node_dig (w b r : ℕ) : (KeccakFlags.ofBits (nodeBits w b r)).dig = false := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).dig = (nodeBits w b r).dig from
    nodeFlags_field (·.dig)]
  unfold nodeBits; split <;> rfl

theorem node_shift {w b r : ℕ} (hr : r < 8) :
    (KeccakFlags.ofBits (nodeBits w b r)).shift = some ⟨7 - r, by omega⟩ := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).shift = (nodeBits w b r).shift from
    nodeFlags_field (·.shift)]
  unfold nodeBits; split <;> rfl

/-- A node's prefix: `P` and the node's address. -/
def nodePre (P : HashSig.PublicParameter) (lvl ni : ℕ) : List UInt8 :=
  HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes (LeanXmss.addressFields 2 0 lvl ni)

/-- **A node's prefix** is `P` and its address: level `8 w + r + 1`, index `idx / 2^(8 w + r + 1)`. -/
theorem node_prefix {P : HashSig.PublicParameter} (hP : PCells ρ P) {w b r idx : ℕ} (hw : w < 4)
    (hr : r < 8) (hidx : idx < 2 ^ 32) (hb : b = idx / 2 ^ (8 * w) % 256)
    (hcell : (winCell w).eval ρ = nodeCell (word (idx / 2 ^ (8 * w + 8)) 0)) :
    RowPrefix (.ofBits (nodeBits w b r))
      (cellsOf (.ofBits (nodeBits w b r)) ((nodeMsgs w).map (Tm.eval ρ))) (K.ofBits (nodeImm w b r))
      (nodePre P (8 * w + r + 1) (idx / 2 ^ (8 * w + r + 1))) := by
  have hc : ∀ c : Fin 9, c.val < 3 → cellsOf (.ofBits (nodeBits w b r)) ((nodeMsgs w).map (Tm.eval ρ)) c =
      cells9 ((nodeMsgs w).map (Tm.eval ρ)) c := by
    intro c hc
    simp only [cellsOf, KeccakFlagBits.skips, node_dig]
    rw [ite_eq_right]; fin_cases c <;> simp_all
  refine ⟨length_thPrefix _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nodePre, leLane_thPrefix_P _ _ (by decide), hc 0 (by decide)]; exact hP.c0
  · rw [nodePre, leLane_thPrefix_P _ _ (by decide), hc 1 (by decide)]; exact hP.c1
  · rw [nodePre, leLane_thPrefix_P _ _ (by decide), hc 1 (by decide)]; exact hP.c2
  · rw [nodePre, leLane_thPrefix_3 _ (by decide) (by decide), lane3, node_kp, hc 2 (by decide)]
    show (((winCell w).eval ρ).limb 0).lane = _
    rw [hcell, nodeCell_limb0]
    decide
  · rw [nodePre, leLane_thPrefix_4 _ (by omega) (by
        calc idx / 2 ^ (8 * w + r + 1) ≤ idx := Nat.div_le_self _ _
          _ < 2 ^ 32 := hidx), lane4, node_shift hr, hc 2 (by decide)]
    show byteSwap ((((winCell w).eval ρ).limb 1 + _) * _).lane = _
    rw [hcell, show 8 - (7 - r) = r + 1 by omega, node_addrWord hw hr hidx rfl hb]
    rfl


theorem node_nodeL (w b r : ℕ) :
    (KeccakFlags.ofBits (nodeBits w b r)).nodeL = (b / 2 ^ r % 2 == 0) := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).nodeL = (nodeBits w b r).nodeL from
    nodeFlags_field (·.nodeL)]
  unfold nodeBits; split <;> rfl

theorem node_nodeR (w b r : ℕ) :
    (KeccakFlags.ofBits (nodeBits w b r)).nodeR = !(b / 2 ^ r % 2 == 0) := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).nodeR = (nodeBits w b r).nodeR from
    nodeFlags_field (·.nodeR)]
  unfold nodeBits; split <;> rfl

theorem node_more {w b r : ℕ} (h : ¬ (w = 3 ∧ r = 7)) : (KeccakFlags.ofBits (nodeBits w b r)).more = true := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).more = (nodeBits w b r).more from
    nodeFlags_field (·.more)]
  unfold nodeBits; rw [ite_eq_right h]

theorem node_sw (b : ℕ) : (KeccakFlags.ofBits (nodeBits 3 b 7)).sw = some 2 := by
  rw [show (KeccakFlags.ofBits (nodeBits 3 b 7)).sw = (nodeBits 3 b 7).sw from
    nodeFlags_field (·.sw)]
  rfl

theorem node_linked (w b r : ℕ) : (KeccakFlags.ofBits (nodeBits w b r)).linked = true := by
  rw [show (KeccakFlags.ofBits (nodeBits w b r)).linked = (nodeBits w b r).linked from
    nodeFlags_field KeccakFlagBits.linked]
  unfold nodeBits; cases (b / 2 ^ r % 2 == 0) <;> split <;> rfl

/-- **A node's tail cells**: zeros, the `0x01` at byte `76` and the closing `0x80`. -/
theorem node_oddTail (w b r : ℕ) :
    OddTail (cellsOf (.ofBits (nodeBits w b r)) ((nodeMsgs w).map (Tm.eval ρ))) 0 (2 ^ 32) := by
  have hs : ∀ c : Fin 9, (KeccakFlags.ofBits (nodeBits w b r)).skips c = (nodeBits w b r).skips c :=
    fun c => nodeFlags_field (·.skips c)
  unfold cellsOf
  simp only [hs]
  unfold nodeBits
  cases (b / 2 ^ r % 2 == 0) <;> split <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩


/-- An 18-byte value as a digest. -/
def digestOfBytes (v : List UInt8) : HashSig.Digest := HashSig.ofLittleEndianBytes 18 v

theorem le18_digestOfBytes {v : List UInt8} (hv : v.length = 18) :
    HashSig.littleEndianBytes 18 (digestOfBytes v) = v :=
  HashSig.littleEndianBytes_ofLittleEndianBytes hv

theorem length_le18_digest (d : HashSig.Digest) : (HashSig.littleEndianBytes 18 d).length = 18 := by
  simp [HashSig.littleEndianBytes]

/-- The tree's node at level `z + 1` over the children `payload`. -/
abbrev nodeHash (P : HashSig.PublicParameter) (idx z : ℕ) (payload : List UInt8) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.tweakableHash (m := Id) keccakF1600 P
    (.node (z + 1) (idx / 2 ^ (z + 1))) payload)

theorem nodePayload_bytes (a b : HashSig.Digest) :
    HashSig.OverPermutation.nodePayload a b = HashSig.littleEndianBytes 18 a ++ HashSig.littleEndianBytes 18 b :=
  rfl

theorem le18_nodeHash (P : HashSig.PublicParameter) (idx z : ℕ) (payload : List UInt8)
    (hp : payload.length = 36) :
    HashSig.littleEndianBytes 18 (nodeHash P idx z payload) =
      outputValue (keccakF1600 (xorRate zeroState (padBlock (nodePre P (z + 1) (idx / 2 ^ (z + 1)) ++ payload)))) :=
  le18_th _ _ _ (by
    simp [LeanXmss.thInput, HashSig.hasherInput, hp, HashSig.littleEndianBytes, LeanXmss.addressBytes,
      HashSig.bigEndianBytes])

/-- **One node of the path**: from the token naming the state whose value is the current node,
the node row with a fitting sibling `v` computes the parent, and names it by its token (the top
node writes the root into the claim's cells `3` and `4`). -/
theorem path_step {P : HashSig.PublicParameter} (hP : PCells ρ P) {idx : ℕ} (hidx : idx < 2 ^ 32)
    (hwin : ∀ w < 4, xWin ρ w = idx / 2 ^ (8 * w) % 256)
    (hcell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (idx / 2 ^ (8 * w + 8)) 0))
    (hrows : rd.rows ≤ 2 ^ 30) {z : ℕ} (hz : z < 32) {S : KeccakState} {cur : HashSig.Digest}
    (htok : rd.TokenOf (ρ (.tk (z + 11))) S) (hS : outputValue S = HashSig.littleEndianBytes 18 cur)
    {v : List UInt8} (hv : v.length = 18) (hfit : CmdFits rd ρ (xNodeCmd ρ z) v) :
    ∃ p < rd.rows, outputValue (rd.out p) = HashSig.littleEndianBytes 18 (nodeHash P idx z
        (if idx.testBit z then HashSig.OverPermutation.nodePayload (digestOfBytes v) cur
          else HashSig.OverPermutation.nodePayload cur (digestOfBytes v))) ∧
      (z < 31 → rd.TokenOf (ρ (.tk (z + 12))) (rd.out p)) ∧
      (z = 31 → xRootBytes ρ = outputValue (rd.out p)) := by
  have hw : z / 8 < 4 := by omega
  have hr : z % 8 < 8 := Nat.mod_lt _ (by decide)
  have hz8 : 8 * (z / 8) + z % 8 = z := Nat.div_add_mod z 8
  unfold xNodeCmd at hfit
  rw [xNode_eq] at hfit
  simp only [CmdFits] at hfit
  obtain ⟨p, hp, hK, input, hin, hout⟩ := hfit
  have ht : (Tm.v (XName.tk (10 + 8 * (z / 8) + z % 8 + 1))).eval ρ = ρ (.tk (z + 11)) := by
    show ρ _ = _; congr 2; omega
  rw [ht] at hK
  have hprev := hK.prev_of_tokenOf hrows hp (node_linked _ _ _) htok
  rw [hprev] at hin
  have hpre := node_prefix hP hw hr hidx (hwin _ hw) (hcell _ hw) (ρ := ρ)
  rw [hz8] at hpre
  have hbit : (xWin ρ (z / 8) / 2 ^ (z % 8) % 2 == 0) = !idx.testBit z := by
    rw [hwin _ hw, Nat.testBit_eq_decide_div_mod_eq]
    have : idx / 2 ^ (8 * (z / 8)) % 256 / 2 ^ (z % 8) % 2 = idx / 2 ^ z % 2 := by
      conv_rhs => rw [← hz8]
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      generalize idx / 2 ^ (8 * (z / 8)) = y
      interval_cases (z % 8) <;> omega
    rw [this]
    cases h : idx / 2 ^ z % 2 == 1 <;> simp_all
  have hrt := le18_digestOfBytes hv
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · rw [hout, le18_nodeHash _ _ _ _ (by split <;> simp only [nodePayload_bytes, List.length_append, length_le18_digest])]
    by_cases hb : idx.testBit z
    · have hR : (KeccakFlags.ofBits (nodeBits (z / 8) (xWin ρ (z / 8)) (z % 8))).nodeR = true := by
        rw [node_nodeR, hbit, hb]; rfl
      rw [keccakInput_nodeR hR hpre (node_oddTail _ _ _) S hv] at hin
      rw [← Option.some.inj hin, ite_eq_left hb, nodePayload_bytes, hrt, ← hS]
    · have hL : (KeccakFlags.ofBits (nodeBits (z / 8) (xWin ρ (z / 8)) (z % 8))).nodeL = true := by
        rw [node_nodeL, hbit]; simp [hb]
      rw [keccakInput_nodeL hL hpre (node_oddTail _ _ _) S hv] at hin
      rw [← Option.some.inj hin, ite_eq_right hb, nodePayload_bytes, hrt, ← hS]
  · intro hz31
    have hmore := node_more (b := xWin ρ (z / 8)) (show ¬ (z / 8 = 3 ∧ z % 8 = 7) by omega)
    have := KeccakAt.tokenOf_more hp hK hmore
    simp only [nodeOuts, ite_eq_right (show ¬ (z / 8 = 3 ∧ z % 8 = 7) by omega), List.map, Tm.eval,
      List.getD_cons_succ, List.getD_cons_zero] at this
    rwa [show 10 + 8 * (z / 8) + z % 8 + 2 = z + 12 by omega] at this
  · intro hz31
    subst hz31
    have hsw := hK.2.2.1
    rw [show (31 : ℕ) / 8 = 3 from rfl, show (31 : ℕ) % 8 = 7 from rfl, node_sw] at hsw
    exact hsw.2


/-- The path folded `z` levels up from the leaf. -/
noncomputable abbrev xFold (P : HashSig.PublicParameter) (ρ : XName → E) (vals : XSlot → List UInt8)
    (z : ℕ) (leaf : HashSig.Digest) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 P
    ⟨xIdx ρ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩
    (fun z => digestOfBytes (vals (.sib z.val))) z leaf)

theorem xFold_succ (P : HashSig.PublicParameter) (ρ : XName → E) (vals : XSlot → List UInt8)
    {z : ℕ} (hz : z < 32) (leaf : HashSig.Digest) :
    xFold P ρ vals (z + 1) leaf = nodeHash P (xIdx ρ % LeanXmss.lifetime) z
      (if (xIdx ρ % LeanXmss.lifetime).testBit z then
        HashSig.OverPermutation.nodePayload (digestOfBytes (vals (.sib z))) (xFold P ρ vals z leaf)
      else HashSig.OverPermutation.nodePayload (xFold P ρ vals z leaf) (digestOfBytes (vals (.sib z)))) := by
  unfold xFold
  unfold LeanXmss.Verification.treeFold
  rw [HashSig.OverPermutation.foldPath, dite_eq_left (show z < LeanXmss.logLifetime from hz)]
  rfl

/-- **The path**: from the leaf's token, the 32 node rows with fitting siblings reach the root the
top node writes into the claim's cells `3` and `4`. -/
theorem xPath_sound {P : HashSig.PublicParameter} (hP : PCells ρ P) (hrows : rd.rows ≤ 2 ^ 30)
    (hidx : xIdx ρ < 2 ^ 32) (hwin : ∀ w < 4, xWin ρ w < 256)
    (hhis : ∀ w < 4, ρ (.his w) = eOfNat (xIdx ρ / 2 ^ (8 * w)))
    {Sleaf : KeccakState} {leaf : HashSig.Digest} (htok : rd.TokenOf (ρ (.tk 11)) Sleaf)
    (hleaf : outputValue Sleaf = HashSig.littleEndianBytes 18 leaf) {vals : XSlot → List UInt8}
    (hlen : ∀ z < 32, (vals (.sib z)).length = 18)
    (hfit : ∀ z < 32, CmdFits rd ρ (xNodeCmd ρ z) (vals (.sib z))) :
    xRootBytes ρ = HashSig.littleEndianBytes 18 (xFold P ρ vals 32 leaf) := by
  have hmod : xIdx ρ % LeanXmss.lifetime = xIdx ρ := Nat.mod_eq_of_lt (by unfold LeanXmss.lifetime; exact hidx)
  have hwin' : ∀ w < 4, xWin ρ w = xIdx ρ / 2 ^ (8 * w) % 256 := by
    intro w hw
    have := hwin 0 (by omega); have := hwin 1 (by omega); have := hwin 2 (by omega)
    have := hwin 3 (by omega)
    unfold xIdx; interval_cases w <;> omega
  have hcell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (xIdx ρ / 2 ^ (8 * w + 8)) 0) := by
    intro w hw
    by_cases h3 : w = 3
    · subst h3
      rw [Nat.div_eq_of_lt (by omega), word_zero]
      simp [winCell, Tm.eval, nodeCell]
    · rw [winCell, ite_eq_right h3]
      simp only [Tm.eval, nodeCell]
      rw [hhis (w + 1) (by omega), ← word_eOfNat, show 8 * (w + 1) = 8 * w + 8 by ring]
  have step := fun z hz S cur htok hS => path_step hP hidx hwin' hcell hrows (z := z) hz (S := S)
    (cur := cur) htok hS (hlen z hz) (hfit z hz)
  have inv : ∀ z ≤ 31, ∃ S, rd.TokenOf (ρ (.tk (z + 11))) S ∧
      outputValue S = HashSig.littleEndianBytes 18 (xFold P ρ vals z leaf) := by
    intro z
    induction z with
    | zero => intro _; exact ⟨Sleaf, htok, hleaf⟩
    | succ z ih =>
      intro hz
      obtain ⟨S, hS1, hS2⟩ := ih (by omega)
      obtain ⟨p, -, hv, ht, -⟩ := step z (by omega) S _ hS1 hS2
      refine ⟨rd.out p, ht (by omega), ?_⟩
      rw [hv, xFold_succ P ρ vals (z := z) (by omega) leaf, hmod]
  obtain ⟨S, hS1, hS2⟩ := inv 31 le_rfl
  obtain ⟨p, -, hv, -, hroot⟩ := step 31 (by omega) S _ hS1 hS2
  rw [hroot rfl, hv, show (32 : ℕ) = 31 + 1 from rfl, xFold_succ P ρ vals (z := 31) (by omega) leaf, hmod]


/-- Block `b ≥ 1`'s flags: a continued plain block in the layout of its parity. -/
abbrev leafFlagsB (b : ℕ) : KeccakFlags := .ofBits { odd := b % 2 == 0, more := true, cont := true }

theorem leafFlagsB_bits (b : ℕ) :
    (leafFlagsB b).toKeccakFlagBits = { odd := b % 2 == 0, more := true, cont := true } := by
  unfold leafFlagsB KeccakFlags.ofBits
  cases (b % 2 == 0) <;> rfl

theorem leafFlagsB_field {α : Type} (b : ℕ) (get : KeccakFlagBits → α) :
    get (leafFlagsB b).toKeccakFlagBits = get { odd := b % 2 == 0, more := true, cont := true } := by
  rw [leafFlagsB_bits]

/-- The block's message words: nine stream cells from `m`. -/
def leafMsgsB (b : ℕ) : List (Tm XName) := (List.range 9).map fun j => stCell ((17 * b + 1) / 2 - 3 + j)

theorem xLeaf_eq : xLeaf = .keccak leafMsgs0 (.v (.st 5)) [.v (.tk 0), .v (.tk 1), .v (.tk 2)] 0 leafFlags0 ::
    (List.range' 1 9).map fun b => .keccak (leafMsgsB b) (.v (.tk (b + 1)))
      [.v (.tk b), .v (.tk (b + 1)), .v (.tk (b + 2))] 0 (leafFlagsB b) := rfl

private theorem satList_map {α : Type} {f : α → Cmd XName} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map f) → ∀ a ∈ l, Cmd.Sat rd ρ (f a)
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, hs, x, hx => by
    rw [List.map_cons, Cmd.satList_cons] at hs
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hs.1
    · exact satList_map hs.2 x hx

/-- A `KECCAK` command at the table reader holds at a row. -/
private theorem keccak_at (hfree : rd.free = false) {msgs : List (Tm XName)} {tok : Tm XName}
    {outs : List (Tm XName)} {imm : ℕ} {flags : KeccakFlags}
    (h : Cmd.Sat rd ρ (.keccak msgs tok outs imm flags)) :
    ∃ p, p < rd.rows ∧ KeccakAt rd p (msgs.map (Tm.eval ρ)) (tok.eval ρ) (outs.map (Tm.eval ρ)) imm flags := by
  obtain ⟨-, -, h | h⟩ := h
  · rw [hfree] at h; cases h
  · exact h

theorem leafMsgsB_eval (b : ℕ) (hb : b < 10) (hb1 : 1 ≤ b) :
    (leafMsgsB b).map (Tm.eval ρ) = ((xStreamCells ρ).drop ((17 * b + 1) / 2 - 3)).take 9 := by
  apply List.ext_getElem
  · simp [leafMsgsB, length_xStreamCells]; omega
  · intro i h1 h2
    simp [leafMsgsB, xStreamCells]

private theorem blockBytes_take9 (odd : Bool) (L : List E) (hL : 9 ≤ L.length) :
    (blockBytes odd (L.take 9)).take rate = (blockBytes odd L).take rate := by
  have hl : (cellsBytes (L.take 9)).length = 144 := by simp; omega
  have e : cellsBytes L = cellsBytes (L.take 9) ++ cellsBytes (L.drop 9) := by
    rw [← cellsBytes_append, List.take_append_drop]
  unfold blockBytes
  rw [e]
  split
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [rate]; omega)]
  · rw [List.take_append_of_le_length (by simp [rate]; omega)]

/-- **A one-time key's ten rows over the stream**, the first reading the 40-byte prefix `pre`: the
last row's value is the truncated Keccak-256 of `pre` and the 72 ends, and its token names it. -/
theorem xLeaf_soundG (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (h : Cmd.SatList rd ρ xLeaf)
    {pre : List UInt8} (hpre : pre.length = 40)
    (hp0 : RowPrefix leafFlags0 (cells9 (leafMsgs0.map (Tm.eval ρ))) (K.ofBits 0) pre) :
    ∃ q < rd.rows, rd.TokenOf (ρ (.tk 11)) (rd.out q) ∧
      outputValue (rd.out q) = HashSig.littleEndianBytes 18 (HashSig.truncateHash
        (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 (pre ++ xEnds ρ)))) := by
  rw [xLeaf_eq, Cmd.satList_cons] at h
  obtain ⟨h0, hB⟩ := h
  have hrow : ∀ b, ∃ q, 1 ≤ b → b < 10 → q < rd.rows ∧ KeccakAt rd q ((leafMsgsB b).map (Tm.eval ρ))
      (ρ (.tk (b + 1))) [ρ (.tk b), ρ (.tk (b + 1)), ρ (.tk (b + 2))] 0 (leafFlagsB b) := by
    intro b
    by_cases hb : 1 ≤ b ∧ b < 10
    · obtain ⟨q, hq, hK⟩ := keccak_at hfree
        (satList_map hB b (List.mem_range'_1.mpr ⟨hb.1, by omega⟩))
      exact ⟨q, fun _ _ => ⟨hq, hK⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose qB hqB using hrow
  obtain ⟨q0, hq0, hK0⟩ := keccak_at hfree h0
  let q : ℕ → ℕ := fun b => if b = 0 then q0 else qB b
  have hq : ∀ b < 10, q b < rd.rows := by
    intro b hb
    by_cases h0 : b = 0
    · simp only [q, h0, ↓reduceIte]; exact hq0
    · simp only [q, h0, ↓reduceIte]; exact (hqB b (by omega) hb).1
  have hKB : ∀ b, 1 ≤ b → b < 10 → KeccakAt rd (q b) ((leafMsgsB b).map (Tm.eval ρ))
      (ρ (.tk (b + 1))) [ρ (.tk b), ρ (.tk (b + 1)), ρ (.tk (b + 2))] 0 (leafFlagsB b) := by
    intro b h1 hb
    simp only [q, show b ≠ 0 by omega, ↓reduceIte]
    exact (hqB b h1 hb).2
  -- each block names its output by the token at `tk (b + 2)`
  have htok : ∀ b < 10, rd.TokenOf (ρ (.tk (b + 2))) (rd.out (q b)) := by
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      exact KeccakAt.tokenOf_more hq0 hK0 rfl
    · have hmore : (leafFlagsB b).more = true := leafFlagsB_field b (·.more)
      exact KeccakAt.tokenOf_more (hq b hb) (hKB b (by omega) hb) hmore
  let S := xStreamCells ρ
  let O : ℕ → KeccakState := fun b => rd.out (q b)
  let X : ℕ → List UInt8 := fun b =>
    if b = 0 then leafMsg pre ρ else blockBytes (b % 2 == 0) ((leafMsgsB b).map (Tm.eval ρ))
  have hX : ∀ b < 10, (X b).take rate = ((leafMsg pre ρ).drop (rate * b)).take rate := by
    intro b hb
    by_cases h0 : b = 0
    · subst h0; simp [X]
    · simp only [X, h0, ↓reduceIte]
      rw [leafMsgsB_eval b hb (by omega), blockBytes_take9 _ _ (by simp [length_xStreamCells]; omega),
        streamBlock_bytes hpre _ (by omega)]
      rfl
  have hO : ∀ b < 10, O b = absorbBlock (chainPrev zeroState O b) (X b) := by
    intro b hb
    by_cases h0 : b = 0
    · subst h0
      obtain ⟨v, input, hin, hout⟩ := hK0.1
      have hp := hp0
      rw [← cells9_leaf0] at hp
      have hS : ∀ c : Fin 9, 3 ≤ c.val → cellsOf leafFlags0 (leafMsgs0.map (Tm.eval ρ)) c =
          (xStreamCells ρ).getD (c.val - 3) 0 := by
        intro c hc
        rw [cells9_leaf0]
        fin_cases c
        all_goals first
          | (exfalso; simp at hc; done)
          | (simp only [cells9, leafMsgs0, List.map, Tm.eval, List.getD_cons_succ, List.getD_cons_zero]
             rw [getD_xStreamCells ρ (by norm_num)])
      rw [keccakInput_streamHead rfl rfl rfl rfl rfl rfl rfl rfl hp hS] at hin
      simp only [O, q, X, chainPrev, ↓reduceIte, absorbBlock_eq]
      rw [hout, ← Option.some.inj hin]
      rfl
    · obtain ⟨v, input, hin, hout⟩ := (hKB b (by omega) hb).1
      have hprev : rd.prev (q b) = O (b - 1) := by
        have ht := htok (b - 1) (by omega)
        rw [show b - 1 + 2 = b + 1 by omega] at ht
        exact (hKB b (by omega) hb).prev_of_tokenOf hrows (hq b hb)
          (leafFlagsB_field b KeccakFlagBits.linked) ht
      have hplain : plainFlags (leafFlagsB b) = true := by
        unfold leafFlagsB KeccakFlags.ofBits; cases (b % 2 == 0) <;> rfl
      have hcont : (leafFlagsB b).cont = true := leafFlagsB_field b (·.cont)
      have hodd : (leafFlagsB b).odd = (b % 2 == 0) := leafFlagsB_field b (·.odd)
      have hcells : cellsOf (leafFlagsB b) ((leafMsgsB b).map (Tm.eval ρ)) =
          blockMsg ((leafMsgsB b).map (Tm.eval ρ)) := by
        funext c
        have : (leafFlagsB b).skips c = false := by
          rw [show (leafFlagsB b).skips c = KeccakFlagBits.skips { odd := b % 2 == 0, more := true, cont := true } c
            from leafFlagsB_field b (·.skips c)]
          revert c; cases (b % 2 == 0) <;> decide
        simp only [cellsOf, this]; rfl
      rw [keccakInput_plain hplain, hcont, ite_eq_left rfl, withImmediate_zero, hcells, hodd, hprev] at hin
      simp only [O, X, chainPrev, h0, ↓reduceIte]
      rw [hout, ← Option.some.inj hin, keccak_cont]
  have hB : (10 : ℕ) = (pre ++ xEnds ρ).length / rate + 1 := by
    rw [List.length_append, hpre, length_xEnds]; rfl
  have hval := stream_value hX hO hB (leafMsg_take hpre ρ)
  refine ⟨q 9, hq 9 (by omega), htok 9 (by omega), ?_⟩
  rw [show q 9 = q (10 - 1) from rfl]
  exact hval

/-- **The one-time key's leaf**: the ten rows over the stream compute the leaf's hash, and the last
names it by its token. -/
theorem xLeaf_sound (hfree : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (h : Cmd.SatList rd ρ xLeaf)
    {P : HashSig.PublicParameter} (hP : PCells ρ P) {idx : ℕ} (hidx : idx < 2 ^ 32)
    (hhis : ρ (.his 0) = eOfNat idx) :
    ∃ q < rd.rows, rd.TokenOf (ρ (.tk 11)) (rd.out q) ∧
      outputValue (rd.out q) = HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.leafHash
        (m := Id) keccakF1600 P ⟨idx % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩
        (fun i => digestOfBytes (xEnd ρ i.val)))) := by
  obtain ⟨q, hq, htok, hval⟩ := xLeaf_soundG hfree hrows h (length_thPrefix _ _) (leaf0_prefix hP hidx hhis)
  refine ⟨q, hq, htok, hval.trans ?_⟩
  have hpay : HashSig.digestsPayload (fun i : Fin LeanXmss.chainCount => digestOfBytes (xEnd ρ i.val)) =
      xEnds ρ := by
    unfold HashSig.digestsPayload xEnds
    exact (flatMap_range_ofFn (xEnd ρ) _ fun i => (le18_digestOfBytes (length_xEnd ρ i.val)).symm).symm
  have hmod : idx % LeanXmss.lifetime = idx := Nat.mod_eq_of_lt (by unfold LeanXmss.lifetime; exact hidx)
  simp only [LeanXmss.Verification.leafHash, LeanXmss.Verification.tweakableHash, LeanXmss.th,
    LeanXmss.hashDomainFields, hpay, hmod]
  rfl


end
end LeanVM.Guest.B1.Sig
