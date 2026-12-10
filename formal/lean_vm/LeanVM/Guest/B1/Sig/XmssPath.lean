/-
  LeanVM.Guest.B1.Sig.XmssPath

  `verify_lean_xmss`'s leaf index, one-time key's leaf and authentication path, read off its
  commands.
-/

module

public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.B1.Sig.KNode
public import LeanVM.Guest.B1.Sig.KStream
public import LeanVM.Guest.Value.KeccakChain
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
  address and the 72 chain ends (the stream's windows, `xEnd`), padded, each block but the first
  XORed into the state the block before wrote (`KeccakHolds.out_stream`): the last row writes the
  leaf `LeanXmss.Verification.leafHash` into the slot `slot 0`, `slot 1`.
* `xPath_sound`: from that slot, the 32 node rows (`xNode`), each with a hinted sibling that fits
  its row (`CmdFits`) and the slot the row below wrote, fold the leaf into the root the top node
  writes into the claim's cells `3` and `4` (`xRootBytes`): `LeanXmss.Verification.treeFold` of the
  path. A node's address is lane `3`'s type and lane `4`'s level and index under the shift
  (`node_prefix`).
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

/-- The stream's cells, `stream[m]` for `m < 83`. -/
def xStreamCells (ρ : XName → E) : List E := (List.range 83).map fun m => ρ (.st m)

theorem length_xStreamCells (ρ : XName → E) : (xStreamCells ρ).length = 83 := by
  simp [xStreamCells]

theorem getD_xStreamCells (ρ : XName → E) {m : ℕ} (hm : m < 83) :
    (xStreamCells ρ).getD m 0 = ρ (.st m) := by
  rw [xStreamCells, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
  rfl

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

/-- The stream's padding cells, which the prologue pins: `0x01` at lane `167`, `0x80` at lane `169`. -/
def StreamPad (ρ : XName → E) : Prop := ρ (.st 81) = word 1 0 ∧ ρ (.st 82) = word (2 ^ 63) 0

/-- **The stream's cells hold the padded key input from byte `40`**, after a 40-byte prefix. -/
theorem xStream_padBytes {pre : List UInt8} (hpre : pre.length = 40) {ρ : XName → E} (hpad : StreamPad ρ) :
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
    have e81 : (xStreamCells ρ).getD 81 0 = word 1 0 := by rw [getD_xStreamCells ρ (by omega), hpad.1]
    have e82 : (xStreamCells ρ).getD 82 0 = word (2 ^ 63) 0 := by
      rw [getD_xStreamCells ρ (by omega), hpad.2]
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
theorem leafMsg_take {pre : List UInt8} (hp : pre.length = 40) {ρ : XName → E} (hpad : StreamPad ρ) :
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
  rw [← List.take_append_drop 40 (padBytes (pre ++ xEnds ρ)), e1, xStream_padBytes hp hpad, leafMsg,
    show (1360 : ℕ) = 40 + 1320 from rfl, List.take_add, List.take_left' hp, List.drop_left' hp]

/-- The P cells: `(0, P[0..8))` and `(P[8..16), P[16..18))`. -/
structure PCells (ρ : XName → E) (P : HashSig.PublicParameter) : Prop where
  low : (ρ (.c 0)).limb 0 = 0
  c0 : ((ρ (.c 0)).limb 1).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 0
  c1 : ((ρ (.c 1)).limb 0).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 1
  c2 : ((ρ (.c 1)).limb 1).lane = littleEndianLane (HashSig.littleEndianBytes 18 P) 2

/-- The key's first block's read words. -/
def leafIns0 : List (Tm XName) :=
  [.v (.c 0), .v (.c 1), .add (.v (.his 0)) (kc (2 ^ 32)), .v (.st 0), .v (.st 1), .v (.st 2),
    .v (.st 3), .v (.st 4), .v (.st 5)] ++ capZero

/-- The key's first block's flags. -/
abbrev leafFlags0 : KeccakFlags := .ofBits { odd := true, kp := true, st := true }

/-- **The key's first block's prefix** is `P` and the leaf's address. -/
theorem leaf0_prefix {ρ : XName → E} {P : HashSig.PublicParameter} (hP : PCells ρ P) {idx : ℕ}
    (hidx : idx < 2 ^ 32) (hhis : ρ (.his 0) = eOfNat idx) :
    RowPrefix leafFlags0 (cells13 (leafIns0.map (Tm.eval ρ))) (K.ofBits 0) (leafPre P idx) := by
  have hc2 : cells13 (leafIns0.map (Tm.eval ρ)) 2 = eOfNat (1 * 2 ^ 32 + idx) := by
    show ρ (.his 0) + word (2 ^ 32) 0 = _
    rw [hhis, word_eOfNat, add_comm, show (2 ^ 32 : ℕ) = 2 ^ 32 * 1 from rfl,
      eOfNat_add_of_lt hidx]
    congr 1
  refine ⟨length_thPrefix _ _, hP.low, ?_, ?_, ?_, ?_, ?_⟩
  · rw [leafPre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c0
  · rw [leafPre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c1
  · rw [leafPre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c2
  · rw [leafPre, leLane_thPrefix_3 _ (by decide) hidx, lane3, hc2]
    rfl
  · rw [leafPre, leLane_thPrefix_4 _ (by decide) (by decide), lane4, hc2]
    show ((0 : K) + K.ofBits 0).lane = byteSwap (UInt64.ofNat (0 * 2 ^ 32 + 0))
    decide

/-! ## The path's nodes -/

/-- A row that leaves no cell unread reads its thirteen words as they are. -/
theorem cellsOf_eq_cells13 {f : KeccakFlags} (hd : f.dig = false) (hs : f.start = false) (ws : List E) :
    cellsOf f ws = cells13 ws := by
  funext c
  simp [cellsOf, KeccakFlagBits.unread, hd, hs]

/-- Node `r` of window `w` in arm `b`: its flags. -/
def nodeBits (w b r : ℕ) : KeccakFlagBits :=
  let sh : Option (Fin 8) := some ⟨7 - r, by omega⟩
  let l : Bool := b / 2 ^ r % 2 == 0
  if w = 3 ∧ r = 7 then { odd := true, w0 := true, w1 := true, nodeL := l, nodeR := !l, shift := sh, sw := some 2 }
  else { odd := true, w0 := true, w1 := true, trunc := true, nodeL := l, nodeR := !l, shift := sh }

/-- Node `z`'s read words: the slot node `z - 1` wrote, in window `w`'s cell. -/
def nodeIns (w z : ℕ) : List (Tm XName) :=
  [.v (.c 0), .v (.c 1), winCell w, .v (.slot (2 * z - 2)), .v (.slot (2 * z - 1)), kc (2 ^ 32), kc 0,
    kc 0, kTop] ++ capZero

/-- A node's written words: its slot, the top node's the root's cells. -/
def nodeOuts (w r : ℕ) : List (Tm XName) :=
  if w = 3 ∧ r = 7 then [.v (.c 3), .v (.c 4)]
  else [.v (.slot (2 * (8 * w + r + 1))), .v (.slot (2 * (8 * w + r + 1) + 1))]

theorem xNode_eq (w b r : ℕ) :
    xNode w b r = .keccak (nodeIns w (8 * w + r + 1)) (nodeOuts w r) (nodeImm w b r)
      (.ofBits (nodeBits w b r)) := by
  unfold xNode nodeBits nodeOuts nodeIns
  split <;> rfl

theorem nodeBits_valid (w b r : ℕ) : (nodeBits w b r).valid = true := by
  unfold nodeBits
  cases (b / 2 ^ r % 2 == 0) <;> split <;> rfl

/-- A node's flags, read. -/
theorem nodeFlags {w b r : ℕ} (hr : r < 8) :
    (KeccakFlags.ofBits (nodeBits w b r)).odd = true ∧ (KeccakFlags.ofBits (nodeBits w b r)).kp = false ∧
      (KeccakFlags.ofBits (nodeBits w b r)).dig = false ∧ (KeccakFlags.ofBits (nodeBits w b r)).st = false ∧
      (KeccakFlags.ofBits (nodeBits w b r)).start = false ∧ (KeccakFlags.ofBits (nodeBits w b r)).w0 = true ∧
      (KeccakFlags.ofBits (nodeBits w b r)).w1 = true ∧
      (KeccakFlags.ofBits (nodeBits w b r)).shift = some ⟨7 - r, by omega⟩ ∧
      (KeccakFlags.ofBits (nodeBits w b r)).nodeL = (b / 2 ^ r % 2 == 0) ∧
      (KeccakFlags.ofBits (nodeBits w b r)).nodeR = !(b / 2 ^ r % 2 == 0) ∧
      (KeccakFlags.ofBits (nodeBits w b r)).sw = (if w = 3 ∧ r = 7 then some 2 else none) ∧
      (KeccakFlags.ofBits (nodeBits w b r)).trunc = !(decide (w = 3 ∧ r = 7)) := by
  simp only [ofBits_bits (nodeBits_valid w b r)]
  unfold nodeBits
  split <;> simp_all
  omega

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

/-- A node's prefix: `P` and the node's address. -/
def nodePre (P : HashSig.PublicParameter) (lvl ni : ℕ) : List UInt8 :=
  HashSig.littleEndianBytes 18 P ++ LeanXmss.addressBytes (LeanXmss.addressFields 2 0 lvl ni)

/-- **A node's prefix** is `P` and its address: level `8 w + r + 1`, index `idx / 2^(8 w + r + 1)`. -/
theorem node_prefix {ρ : XName → E} {P : HashSig.PublicParameter} (hP : PCells ρ P) {w b r idx : ℕ}
    (hw : w < 4) (hr : r < 8) (hidx : idx < 2 ^ 32) (hb : b = idx / 2 ^ (8 * w) % 256)
    (hcell : (winCell w).eval ρ = nodeCell (word (idx / 2 ^ (8 * w + 8)) 0)) :
    RowPrefix (.ofBits (nodeBits w b r)) (cells13 ((nodeIns w (8 * w + r + 1)).map (Tm.eval ρ)))
      (K.ofBits (nodeImm w b r)) (nodePre P (8 * w + r + 1) (idx / 2 ^ (8 * w + r + 1))) := by
  obtain ⟨-, hkp, -, -, -, -, -, hsh, -⟩ := nodeFlags (w := w) (b := b) hr
  refine ⟨length_thPrefix _ _, hP.low, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nodePre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c0
  · rw [nodePre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c1
  · rw [nodePre, leLane_thPrefix_P _ _ (by decide)]; exact hP.c2
  · rw [nodePre, leLane_thPrefix_3 _ (by decide) (by decide), lane3, hkp]
    show (((winCell w).eval ρ).limb 0).lane = _
    rw [hcell, nodeCell_limb0]
    decide
  · rw [nodePre, leLane_thPrefix_4 _ (by omega) (by
        calc idx / 2 ^ (8 * w + r + 1) ≤ idx := Nat.div_le_self _ _
          _ < 2 ^ 32 := hidx), lane4, hsh]
    show byteSwap ((((winCell w).eval ρ).limb 1 + _) * _).lane = _
    rw [hcell, show 8 - (7 - r) = r + 1 by omega, node_addrWord hw hr hidx rfl hb]
    rfl

/-- **A node's tail cells**: the slot, the `0x01` at byte `76`, zeros, the closing `0x80`, the zero
capacity. -/
theorem node_oddTail (ρ : XName → E) (w z : ℕ) :
    OddTail (cells13 ((nodeIns w z).map (Tm.eval ρ))) (ρ (.slot (2 * z - 2))) (ρ (.slot (2 * z - 1)))
      (2 ^ 32) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun c hc => by fin_cases c <;> first | rfl | (simp at hc)⟩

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

/-- **One node of the path**: from the slot holding the current node, the node row with a
fitting sibling `v` writes the parent into its slot (the top node the root into the claim's cells
`3` and `4`). -/
theorem path_step {ρ : XName → E} {P : HashSig.PublicParameter} (hP : PCells ρ P) {idx : ℕ}
    (hidx : idx < 2 ^ 32) (hwin : ∀ w < 4, xWin ρ w = idx / 2 ^ (8 * w) % 256)
    (hcell : ∀ w < 4, (winCell w).eval ρ = nodeCell (word (idx / 2 ^ (8 * w + 8)) 0))
    {z : ℕ} (hz : z < 32) {cur : HashSig.Digest}
    (hS : SlotOf (ρ (.slot (2 * (z + 1) - 2))) (ρ (.slot (2 * (z + 1) - 1)))
      (HashSig.littleEndianBytes 18 cur))
    {v : Vector UInt8 18} (hfit : CmdFits ρ (xNodeCmd ρ z) v) :
    (z < 31 → SlotOf (ρ (.slot (2 * (z + 1)))) (ρ (.slot (2 * (z + 1) + 1)))
      (HashSig.littleEndianBytes 18 (nodeHash P idx z
        (if idx.testBit z then HashSig.OverPermutation.nodePayload (digestOfBytes v.toList) cur
          else HashSig.OverPermutation.nodePayload cur (digestOfBytes v.toList))))) ∧
    (z = 31 → xRootBytes ρ = HashSig.littleEndianBytes 18 (nodeHash P idx z
        (if idx.testBit z then HashSig.OverPermutation.nodePayload (digestOfBytes v.toList) cur
          else HashSig.OverPermutation.nodePayload cur (digestOfBytes v.toList)))) := by
  have hw : z / 8 < 4 := by omega
  have hr : z % 8 < 8 := Nat.mod_lt _ (by decide)
  have hz8 : 8 * (z / 8) + z % 8 = z := Nat.div_add_mod z 8
  obtain ⟨-, -, hdig, hst, hstart, hw0, hw1, -, hL, hR, hsw, htr⟩ :=
    nodeFlags (w := z / 8) (b := xWin ρ (z / 8)) hr
  unfold xNodeCmd at hfit
  rw [xNode_eq] at hfit
  obtain ⟨input, hin, hwr⟩ := hfit
  rw [cellsOf_eq_cells13 hdig hstart] at hin
  have hpre := node_prefix hP hw hr hidx (hwin _ hw) (hcell _ hw) (ρ := ρ)
  rw [hz8] at hpre hin
  have hbit : (xWin ρ (z / 8) / 2 ^ (z % 8) % 2 == 0) = !idx.testBit z := by
    rw [hwin _ hw, Nat.testBit_eq_decide_div_mod_eq]
    have : idx / 2 ^ (8 * (z / 8)) % 256 / 2 ^ (z % 8) % 2 = idx / 2 ^ z % 2 := by
      conv_rhs => rw [← hz8]
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      generalize idx / 2 ^ (8 * (z / 8)) = y
      interval_cases (z % 8) <;> omega
    rw [this]
    cases h : idx / 2 ^ z % 2 == 1 <;> simp_all
  have hrt := le18_digestOfBytes (v := v.toList) (by simp)
  have hO : outputValue (keccakF1600 input) = HashSig.littleEndianBytes 18 (nodeHash P idx z
      (if idx.testBit z then HashSig.OverPermutation.nodePayload (digestOfBytes v.toList) cur
        else HashSig.OverPermutation.nodePayload cur (digestOfBytes v.toList))) := by
    rw [le18_nodeHash _ _ _ _ (by split <;> simp only [nodePayload_bytes, List.length_append, length_le18_digest])]
    by_cases hb : idx.testBit z
    · have hR' : (KeccakFlags.ofBits (nodeBits (z / 8) (xWin ρ (z / 8)) (z % 8))).nodeR = true := by
        rw [hR, hbit, hb]; rfl
      rw [keccakInput_nodeR hR' hpre hS (node_oddTail ρ _ _) (by simp)] at hin
      rw [← Option.some.inj hin, ite_eq_left hb, nodePayload_bytes, hrt]
    · have hL' : (KeccakFlags.ofBits (nodeBits (z / 8) (xWin ρ (z / 8)) (z % 8))).nodeL = true := by
        rw [hL, hbit]; simp [hb]
      rw [keccakInput_nodeL hL' hpre hS (node_oddTail ρ _ _) (by simp)] at hin
      rw [← Option.some.inj hin, ite_eq_right hb, nodePayload_bytes, hrt]
  unfold KeccakWrites at hwr
  rw [ite_eq_right (by simp [hst])] at hwr
  refine ⟨fun hz31 => ?_, fun hz31 => ?_⟩
  · have hnt : ¬ (z / 8 = 3 ∧ z % 8 = 7) := by omega
    have ho : nodeOuts (z / 8) (z % 8) = [.v (.slot (2 * (z + 1))), .v (.slot (2 * (z + 1) + 1))] := by
      rw [nodeOuts, ite_eq_right hnt, hz8]
    rw [hsw, ite_eq_right hnt, ho] at hwr
    have htr' : (KeccakFlags.ofBits (nodeBits (z / 8) (xWin ρ (z / 8)) (z % 8))).trunc = true := by
      rw [htr, decide_eq_false hnt]; rfl
    obtain ⟨e0, e1⟩ := hwr
    have a0 := e0 hw0
    have a1 := e1 hw1
    rw [htr'] at a1
    simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ] at a0 a1
    rw [a0, a1, ← hO]
    exact slotOf_output _
  · subst hz31
    have ho : nodeOuts (31 / 8) (31 % 8) = [.v (.c 3), .v (.c 4)] := rfl
    rw [hsw, ite_eq_left (show 31 / 8 = 3 ∧ 31 % 8 = 7 by decide), ho] at hwr
    show streamWindow 2 (ρ (.c 3)) (ρ (.c 4)) = _
    rw [← hO]
    exact hwr

/-- The path folded `z` levels up from the leaf. -/
noncomputable abbrev xFold (P : HashSig.PublicParameter) (ρ : XName → E) (vals : XSlot → Vector UInt8 18)
    (z : ℕ) (leaf : HashSig.Digest) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 P
    ⟨xIdx ρ % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩
    (fun z => digestOfBytes (vals (.sib z.val)).toList) z leaf)

theorem xFold_succ (P : HashSig.PublicParameter) (ρ : XName → E) (vals : XSlot → Vector UInt8 18)
    {z : ℕ} (hz : z < 32) (leaf : HashSig.Digest) :
    xFold P ρ vals (z + 1) leaf = nodeHash P (xIdx ρ % LeanXmss.lifetime) z
      (if (xIdx ρ % LeanXmss.lifetime).testBit z then
        HashSig.OverPermutation.nodePayload (digestOfBytes (vals (.sib z)).toList) (xFold P ρ vals z leaf)
      else HashSig.OverPermutation.nodePayload (xFold P ρ vals z leaf) (digestOfBytes (vals (.sib z)).toList)) := by
  unfold xFold
  unfold LeanXmss.Verification.treeFold
  rw [HashSig.OverPermutation.foldPath, dite_eq_left (show z < LeanXmss.logLifetime from hz)]
  rfl

/-- **The path**: from the leaf's slot, the 32 node rows with fitting siblings reach the root the
top node writes into the claim's cells `3` and `4`. -/
theorem xPath_sound {ρ : XName → E} {P : HashSig.PublicParameter} (hP : PCells ρ P)
    (hidx : xIdx ρ < 2 ^ 32) (hwin : ∀ w < 4, xWin ρ w < 256)
    (hhis : ∀ w < 4, ρ (.his w) = eOfNat (xIdx ρ / 2 ^ (8 * w)))
    {leaf : HashSig.Digest} (hleaf : SlotOf (ρ (.slot 0)) (ρ (.slot 1)) (HashSig.littleEndianBytes 18 leaf))
    {vals : XSlot → Vector UInt8 18} (hfit : ∀ z < 32, CmdFits ρ (xNodeCmd ρ z) (vals (.sib z))) :
    xRootBytes ρ = HashSig.littleEndianBytes 18 (xFold P ρ vals 32 leaf) := by
  have hmod : xIdx ρ % LeanXmss.lifetime = xIdx ρ :=
    Nat.mod_eq_of_lt (by unfold LeanXmss.lifetime; exact hidx)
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
  have inv : ∀ z ≤ 31, SlotOf (ρ (.slot (2 * (z + 1) - 2))) (ρ (.slot (2 * (z + 1) - 1)))
      (HashSig.littleEndianBytes 18 (xFold P ρ vals z leaf)) := by
    intro z
    induction z with
    | zero => intro _; exact hleaf
    | succ z ih =>
      intro hz
      have h := (path_step hP hidx hwin' hcell (z := z) (by omega) (ih (by omega)) (hfit z (by omega))).1
        (by omega)
      rw [show 2 * (z + 1 + 1) - 2 = 2 * (z + 1) by omega, show 2 * (z + 1 + 1) - 1 = 2 * (z + 1) + 1 by omega,
        xFold_succ P ρ vals (z := z) (by omega) leaf, hmod]
      exact h
  have h := (path_step hP hidx hwin' hcell (z := 31) (by omega) (inv 31 le_rfl) (hfit 31 (by omega))).2 rfl
  rw [h, show (32 : ℕ) = 31 + 1 from rfl, xFold_succ P ρ vals (z := 31) (by omega) leaf, hmod]

/-! ## The one-time key's blocks -/

/-- The states the key's blocks compute over the message `M`: the first absorbs it into the zero
state, block `b + 1` the message's bytes from `136 (b + 1)` into block `b`'s. -/
def keyO (M : List UInt8) : ℕ → KeccakState
  | 0 => keccakF1600 (xorRate zeroState M)
  | b + 1 => absorbBlock (keyO M b) (M.drop (rate * (b + 1)))

/-- A middle block's flags: its parity's layout, its state written in the next block's. -/
abbrev midBits (b : ℕ) : KeccakFlagBits := { odd := b % 2 == 0, st := true, outOdd := b % 2 == 1 }

theorem midBits_valid (b : ℕ) : (midBits b).valid = true := by
  unfold midBits
  cases (b % 2 == 0) <;> cases (b % 2 == 1) <;> rfl

/-- The last block's flags: the even layout, the leaf's slot. -/
abbrev lastBits : KeccakFlagBits := { w0 := true, w1 := true, trunc := true }

theorem xLeaf_eq : xLeaf = .keccak leafIns0 (xStateRun 0) 0 leafFlags0 ::
    (List.range' 1 8).map (fun b => .keccak (xBlockIns b) (xStateRun b) 0 (.ofBits (midBits b))) ++
    [.keccak (xBlockIns 9) [.v (.slot 0), .v (.slot 1)] 0 (.ofBits lastBits)] := rfl

theorem xStateRun_getD (ρ : XName → E) (b : ℕ) (c : Fin 13) :
    ((xStateRun b).map (Tm.eval ρ)).getD c.val 0 = ρ (.state (13 * b + c.val)) := by
  obtain ⟨k, hk⟩ := c
  simp [xStateRun, List.getD_eq_getElem?_getD, hk, Tm.eval]

theorem parity_succ (b : ℕ) : (b % 2 == 1) = ((b + 1) % 2 == 0) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; omega)

/-- **A continued block of the key**: its cells the stream's nine from `(17 b + 1) / 2 - 3` XORed
into the cells of the state block `b - 1` computed, in block `b`'s layout, it writes block `b`'s
state. -/
theorem key_block {ρ : XName → E} {pre : List UInt8} (hpre : pre.length = 40) {b : ℕ} (hb : 1 ≤ b)
    (hb9 : b ≤ 9) {flags : KeccakFlags} (hf : plainFlags flags = true) (hodd : flags.odd = (b % 2 == 0))
    (hprev : ∀ c : Fin 13, ρ (.state (13 * (b - 1) + c.val)) =
      cellsOfState (keyO (leafMsg pre ρ) (b - 1)) flags.odd c)
    {outs : List E} {v : Vector UInt8 18} (h : KeccakHolds flags ((xBlockIns b).map (Tm.eval ρ)) outs 0 v) :
    KeccakWrites flags (keyO (leafMsg pre ρ) b) outs := by
  have hI : ∀ c : Fin 13, cells13 ((xBlockIns b).map (Tm.eval ρ)) c =
      if c.val < 9 then ρ (.st ((17 * b + 1) / 2 - 3 + c.val)) + ρ (.state (13 * (b - 1) + c.val))
      else ρ (.state (13 * (b - 1) + c.val)) := by
    intro c
    fin_cases c <;> rfl
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hprev hI
  refine h.out_stream hf hb hodd hpre (S := xStreamCells ρ) (O := keyO (leafMsg pre ρ) b') fun c => ?_
  rw [withImmediate_zero, hI c, ← hprev c]
  by_cases h9 : c.val < 9
  · rw [ite_eq_left h9, ite_eq_left h9, List.getD_drop, getD_xStreamCells _ (by omega), add_comm]
  · rw [ite_eq_right h9, ite_eq_right h9, add_zero]

/-- **The key's last state's value is the truncated Keccak-256** of the prefix and the 72 ends. -/
theorem keyO_value {ρ : XName → E} {pre : List UInt8} (hpre : pre.length = 40) (hpad : StreamPad ρ) :
    outputValue (keyO (leafMsg pre ρ) 9) = HashSig.littleEndianBytes 18 (HashSig.truncateHash
      (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 (pre ++ xEnds ρ)))) := by
  have hX : ∀ b < 10, ((fun b => if b = 0 then leafMsg pre ρ else (leafMsg pre ρ).drop (rate * b)) b).take rate =
      ((leafMsg pre ρ).drop (rate * b)).take rate := by
    intro b _
    by_cases h0 : b = 0
    · subst h0; simp
    · simp [h0]
  have hO : ∀ b < 10, keyO (leafMsg pre ρ) b = absorbBlock (chainPrev zeroState (keyO (leafMsg pre ρ)) b)
      ((fun b => if b = 0 then leafMsg pre ρ else (leafMsg pre ρ).drop (rate * b)) b) := by
    intro b _
    cases b with
    | zero => exact (absorbBlock_eq _ _).symm
    | succ b => simp [chainPrev, keyO]
  have hB10 : (10 : ℕ) = (pre ++ xEnds ρ).length / rate + 1 := by
    rw [List.length_append, hpre, length_xEnds]; rfl
  have hval := stream_value hX hO hB10 (by rw [show rate * 10 = 1360 from rfl]; exact leafMsg_take hpre hpad)
  rw [show (10 : ℕ) - 1 = 9 from rfl] at hval
  exact hval

/-- **A one-time key's ten rows over the stream**, the first reading the 40-byte prefix `pre`: the
last row writes into the leaf's slot the truncated Keccak-256 of `pre` and the 72 ends. -/
theorem xLeaf_soundG {rd : Reader} {ρ : XName → E} (h : Cmd.SatList rd ρ xLeaf) {pre : List UInt8}
    (hpre : pre.length = 40) (hpad : StreamPad ρ)
    (hp0 : RowPrefix leafFlags0 (cells13 (leafIns0.map (Tm.eval ρ))) (K.ofBits 0) pre) :
    SlotOf (ρ (.slot 0)) (ρ (.slot 1)) (HashSig.littleEndianBytes 18 (HashSig.truncateHash
      (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 (pre ++ xEnds ρ))))) := by
  rw [xLeaf_eq, Cmd.satList_append, Cmd.satList_cons] at h
  obtain ⟨⟨h0, hB⟩, h9, -⟩ := h
  -- the first block
  have hs0 : ∀ c : Fin 13, ρ (.state c.val) = cellsOfState (keyO (leafMsg pre ρ) 0) false c := by
    obtain ⟨-, -, v, input, hin, hwr⟩ := h0
    rw [cellsOf_eq_cells13 (by decide) (by decide)] at hin
    have hS : ∀ c : Fin 13, 3 ≤ c.val → c.val < 9 →
        cells13 (leafIns0.map (Tm.eval ρ)) c = (xStreamCells ρ).getD (c.val - 3) 0 := by
      intro c h3 h9
      obtain ⟨k, hk⟩ := c
      simp only at h3 h9
      interval_cases k <;> (rw [getD_xStreamCells _ (by norm_num)]; rfl)
    have hcap : ∀ c : Fin 13, 9 ≤ c.val → cells13 (leafIns0.map (Tm.eval ρ)) c = 0 := by
      intro c h9
      obtain ⟨k, hk⟩ := c
      simp only at h9
      interval_cases k <;> rfl
    rw [keccakInput_streamHead (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hp0 hS hcap] at hin
    intro c
    have e := hwr.cell (by decide) c
    rw [← Option.some.inj hin, xStateRun_getD, show leafFlags0.outOdd = false by decide, Nat.mul_zero, Nat.zero_add] at e
    exact e
  -- the middle blocks
  have hmid : ∀ b ≤ 8, ∀ c : Fin 13, ρ (.state (13 * b + c.val)) =
      cellsOfState (keyO (leafMsg pre ρ) b) (b % 2 == 1) c := by
    intro b
    induction b with
    | zero => intro _ c; simpa using hs0 c
    | succ b ih =>
      intro hb c
      obtain ⟨-, -, v, hv⟩ := (satList_map.mp hB) (b + 1) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      have e := ofBits_bits (midBits_valid (b + 1))
      have hw := key_block (flags := .ofBits (midBits (b + 1))) hpre (b := b + 1) (by omega) (by omega)
        (by simp [plainFlags, e]) (by simp [e]) (fun c => by
          rw [Nat.add_sub_cancel, ih (by omega) c]; simp [e, parity_succ]) hv
      have e2 := hw.cell (by simp [e]) c
      rw [xStateRun_getD] at e2
      rw [e2]
      simp [e]
  -- the last block
  have hlast : SlotOf (ρ (.slot 0)) (ρ (.slot 1)) (outputValue (keyO (leafMsg pre ρ) 9)) := by
    obtain ⟨-, -, v, hv⟩ := h9
    have hw := key_block (flags := .ofBits lastBits) hpre (b := 9) (by omega) le_rfl (by decide) (by decide)
      (fun c => by rw [show 9 - 1 = 8 from rfl, hmid 8 le_rfl c]; rfl) hv
    unfold KeccakWrites at hw
    rw [ite_eq_right (by decide)] at hw
    obtain ⟨e0, e1⟩ := hw
    have a0 := e0 (by decide)
    have a1 := e1 (by decide)
    simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ] at a0 a1
    rw [a0, a1]
    exact slotOf_output _
  rw [← keyO_value hpre hpad]
  exact hlast

/-- **The one-time key's leaf**: the ten rows over the stream write the leaf's hash into the leaf's
slot. -/
theorem xLeaf_sound {rd : Reader} {ρ : XName → E} (h : Cmd.SatList rd ρ xLeaf) (hpad : StreamPad ρ)
    {P : HashSig.PublicParameter} (hP : PCells ρ P) {idx : ℕ} (hidx : idx < 2 ^ 32)
    (hhis : ρ (.his 0) = eOfNat idx) :
    SlotOf (ρ (.slot 0)) (ρ (.slot 1)) (HashSig.littleEndianBytes 18 (Id.run (LeanXmss.Verification.leafHash
        (m := Id) keccakF1600 P ⟨idx % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩
        (fun i => digestOfBytes (xEnd ρ i.val))))) := by
  have hpay : HashSig.digestsPayload (fun i : Fin LeanXmss.chainCount => digestOfBytes (xEnd ρ i.val)) =
      xEnds ρ := by
    unfold HashSig.digestsPayload xEnds
    exact (flatMap_range_ofFn (xEnd ρ) _ fun i => (le18_digestOfBytes (length_xEnd ρ i.val)).symm).symm
  have hmod : idx % LeanXmss.lifetime = idx := Nat.mod_eq_of_lt (by unfold LeanXmss.lifetime; exact hidx)
  have e : HashSig.truncateHash (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600
      (leafPre P idx ++ xEnds ρ))) = Id.run (LeanXmss.Verification.leafHash (m := Id) keccakF1600 P
        ⟨idx % LeanXmss.lifetime, Nat.mod_lt _ (by decide)⟩ (fun i => digestOfBytes (xEnd ρ i.val))) := by
    simp only [LeanXmss.Verification.leafHash, LeanXmss.Verification.tweakableHash, LeanXmss.th,
      LeanXmss.hashDomainFields, hpay, hmod]
    rfl
  have h' := xLeaf_soundG h (length_thPrefix _ _) hpad (leaf0_prefix hP hidx hhis)
  unfold leafPre at e
  rw [e] at h'
  exact h'

end
end LeanVM.Guest.B1.Sig
