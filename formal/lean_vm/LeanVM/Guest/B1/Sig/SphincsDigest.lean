/-
  LeanVM.Guest.B1.Sig.SphincsDigest

  `verify_lean_sphincs`'s `H_msg`: one even `dig` row over the claim's cells and the frame's
  constants, its hinted value `R`, whose two written cells are the message digest; with the
  dispatches' bits, the index and the FORS leaf indices `Sphincs.messageDigest` reads.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.KDigest
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-!
# `H_msg`

A canonical claim's cells (`Node.LeanSphincsClaim.cells`) hold `P` in the QP cells (`SpQP`,
`spQP_canon`) and the padded block of `X₀ = 0^18 ‖ P ‖ root ‖ M'` two lanes a cell (`spCell_canon`).
`H_msg`'s row (`spDigCmd`: `dig`, even, the claim's cells `2` to `4`, the frame's two constant cells,
the claim's cells `5` to `7`) reads its hinted value `R` as the block's first 18 bytes, so it hashes
the padded block of `X = R ‖ P ‖ root ‖ M'` (`keccakInput_dig`): `X` and `X₀` agree past byte 18, and
the frame's cells are `X`'s lanes `8` to `11` for every key and message. Its written cells `d[0]`,
`d[1]` are the 32 bytes of Keccak-256 of `X` (`sp_dig_bytes`), so `Sphincs.messageDigest` of `R` is
the windows' index and the FORS trees' leaves (`sp_messageDigest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## Bytes -/

theorem wordBytes_leLane_take {B : List UInt8} {a : ℕ} (h : 8 * a + 8 ≤ B.length) :
    wordBytes (littleEndianLane B a) = (B.drop (8 * a)).take 8 := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  have hk : k < 8 := by simpa using h1
  have e1 := getD_wordBytes (littleEndianLane B a) hk
  rw [List.getD_eq_getElem _ _ h1] at e1
  rw [e1, show ((littleEndianLane B a) >>> (8 * k).toUInt64).toUInt8 = byteOf (littleEndianLane B a) k from rfl,
    byteOf_lane _ _ hk]
  simp [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

/-- A cell of `B`'s lanes `a` and `a + 1`. -/
def cellL (B : List UInt8) (a : ℕ) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane B a)) (K.ofLane (littleEndianLane B (a + 1)))

/-- **A cell of two consecutive lanes of `B` holds `B`'s sixteen bytes from the first.** -/
theorem cellBytes_ofLanes {B : List UInt8} {a : ℕ} (h : 8 * a + 16 ≤ B.length) :
    cellBytes (cellL B a) = (B.drop (8 * a)).take 16 := by
  simp only [cellL, cellBytes, ofLimbs_limb0, ofLimbs_limb1, K.toBytes, lane_ofLane]
  rw [wordBytes_leLane_take (by omega), wordBytes_leLane_take (by omega),
    show (16 : ℕ) = 8 + 8 from rfl, List.take_add, List.drop_drop, show 8 * a + 8 = 8 * (a + 1) by omega]

theorem limb_cellL (B : List UInt8) (a : ℕ) (j : Fin 2) :
    ((cellL B a).limb j).lane = littleEndianLane B (a + j.val) := by
  fin_cases j <;> rfl

/-- Lane `l < 17` of the even layout: limb `l % 2` of cell `l / 2`. -/
theorem evenLane_lt17 (cells : Fin 13 → E) {l : ℕ} (hl : l < 17) :
    evenLane cells l = ((cells ⟨l / 2, by omega⟩).limb ⟨l % 2, by omega⟩).lane := by
  have h1 : laneCellIdx false l = l / 2 := by simp [laneCellIdx]; omega
  have h2 : laneLimbIdx false l = l % 2 := by simp [laneLimbIdx]; omega
  simp only [evenLane, dite_eq_left (show l < 25 by omega), laneLimb]
  congr 3
  simp [h1]

/-- Two byte strings agreeing on a lane's eight bytes agree on the lane. -/
theorem leLane_congr {A B : List UInt8} {l : ℕ} (h : ∀ k < 8, A.getD (8 * l + k) 0 = B.getD (8 * l + k) 0) :
    littleEndianLane A l = littleEndianLane B l :=
  eq_of_bytes fun k hk => by rw [byteOf_lane _ _ hk, byteOf_lane _ _ hk, h k hk]

/-! ## `X` -/

/-- `X`'s length, `132`, for 18-byte `R`, `P`, `root` and a 36-byte message. -/
theorem length_mdi {R P root msg : Sphincs.Bytes} (hR : R.length = 18) (hP : P.length = 18)
    (hr : root.length = 18) (hm : msg.length = 36) :
    (Sphincs.messageDigestInput R P root msg).length = 132 := by
  simp [Sphincs.messageDigestInput, Sphincs.messageFrame, Sphincs.contextString, hR, hP, hr, hm]

/-- `X` past `R`. -/
theorem getD_mdi_ge {R P root msg : Sphincs.Bytes} (hR : R.length = 18) {j : ℕ} (hj : 18 ≤ j) :
    (Sphincs.messageDigestInput R P root msg).getD j 0 = (P ++ root ++ Sphincs.messageFrame ++ msg).getD (j - 18) 0 := by
  simp only [Sphincs.messageDigestInput, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by omega), hR]

/-- `X`'s frame, bytes `54` to `95`. -/
theorem getD_mdi_frame {R P root msg : Sphincs.Bytes} (hR : R.length = 18) (hP : P.length = 18)
    (hr : root.length = 18) {j : ℕ} (hj : 54 ≤ j) (hj' : j < 96) :
    (Sphincs.messageDigestInput R P root msg).getD j 0 = Sphincs.messageFrame.getD (j - 54) 0 := by
  rw [getD_mdi_ge hR (by omega), List.append_assoc, List.append_assoc,
    List.getD_append_right _ _ _ _ (by omega), hP, List.getD_append_right _ _ _ _ (by omega), hr,
    List.getD_append _ _ _ _ (by simp [Sphincs.messageFrame, Sphincs.contextString]; omega)]
  rw [show j - 18 - 18 - 18 = j - 54 by omega]

/-- `X`'s first 18 bytes: `R`. -/
theorem getD_mdi_lt {R P root msg : Sphincs.Bytes} (hR : R.length = 18) {j : ℕ} (hj : j < 18) :
    (Sphincs.messageDigestInput R P root msg).getD j 0 = R.getD j 0 := by
  simp only [Sphincs.messageDigestInput, List.append_assoc]
  rw [List.getD_append _ _ _ _ (by omega)]

/-- A padded 132-byte block below byte `132`: the bytes. -/
theorem padBlock132_getD {X : List UInt8} (hX : X.length = 132) {j : ℕ} (hj : j < 132) :
    (padBlock X).getD j 0 = X.getD j 0 := by
  rw [padBlock_getD X (by omega) (by omega), hX, ite_eq_left hj]

/-- Two padded blocks of `132`-byte strings agreeing from byte `k` agree from byte `k`. -/
theorem padBlock_getD_ge {X X' : List UInt8} (hX : X.length = 132) (hX' : X'.length = 132) {k : ℕ}
    (h : ∀ j, k ≤ j → j < 132 → X.getD j 0 = X'.getD j 0) {j : ℕ} (hj : k ≤ j) :
    (padBlock X).getD j 0 = (padBlock X').getD j 0 := by
  by_cases h136 : j < 136
  · rw [padBlock_getD X (by omega) h136, padBlock_getD X' (by omega) h136, hX, hX']
    split
    · exact h j hj (by omega)
    · rfl
  · rw [List.getD_eq_default _ _ (by rw [length_padBlock _ (by simp [rate]; omega)]; simp [rate]; omega),
      List.getD_eq_default _ _ (by rw [length_padBlock _ (by simp [rate]; omega)]; simp [rate]; omega)]

/-! ## The canonical claim's cells -/

/-- **The QP cells hold `P`**: cell `0`'s high limb its lane `0`, cell `1` its lanes `1` and `2`,
cell `0`'s low limb zero. -/
structure SpQP (c0 c1 : E) (P : List UInt8) : Prop where
  length : P.length = 18
  low0 : c0.limb 0 = 0
  lane0 : (c0.limb 1).lane = littleEndianLane P 0
  lane1 : (c1.limb 0).lane = littleEndianLane P 1
  lane2 : (c1.limb 1).lane = littleEndianLane P 2

/-- The key's `P`, its first 18 bytes, and its root, the rest. -/
abbrev spP (pk : Sphincs.PublicKey) : Sphincs.Bytes := pk.bytes.toList.take 18
abbrev spRoot (pk : Sphincs.PublicKey) : Sphincs.Bytes := pk.bytes.toList.drop 18

/-- The canonical claim's block: `X₀ = 0^18 ‖ P ‖ root ‖ M'`, padded. -/
abbrev spB0 (pk : Sphincs.PublicKey) (m : HashSig.Message) : Sphincs.Bytes :=
  padBlock (Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spRoot pk) m.bytes.toList)

theorem length_spP (pk : Sphincs.PublicKey) : (spP pk).length = 18 := by simp
theorem length_spRoot (pk : Sphincs.PublicKey) : (spRoot pk).length = 18 := by simp

/-- **A canonical claim's cells**: `P` in the QP cells, the block's lanes `2` to `7` and `12` to `17`
two a cell. -/
theorem spCell_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    ρ (.c 0) = E.ofLimbs 0 (K.ofLane (littleEndianLane (spP pk) 0)) ∧
      ρ (.c 1) = E.ofLimbs (K.ofLane (littleEndianLane (spP pk) 1)) (K.ofLane (littleEndianLane (spP pk) 2)) ∧
      ρ (.c 2) = cellL (spB0 pk m) 2 ∧ ρ (.c 3) = cellL (spB0 pk m) 4 ∧ ρ (.c 4) = cellL (spB0 pk m) 6 ∧
      ρ (.c 5) = cellL (spB0 pk m) 12 ∧ ρ (.c 6) = cellL (spB0 pk m) 14 ∧ ρ (.c 7) = cellL (spB0 pk m) 16 := by
  have hl : (Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spRoot pk) m.bytes.toList).length < rate := by
    rw [length_mdi (by simp) (length_spP pk) (length_spRoot pk) (by simp)]; decide
  have e : ∀ i < 8, ρ (.c i) = (Node.LeanSphincsClaim.cells (pk, m)).getD i 0 := fun i hi => by
    have := congrArg (fun l : List E => l.getD i 0) hc
    simpa [spCs, hi] using this
  have hb : (if (Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spRoot pk) m.bytes.toList).length < rate
      then spB0 pk m else Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spRoot pk) m.bytes.toList) =
      spB0 pk m := ite_eq_left hl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e _ (by omega)] <;>
    simp only [Node.LeanSphincsClaim.cells, Node.packedClaimCells, hb, List.getD_cons_succ, List.getD_cons_zero,
      cellL]

/-- **A canonical claim's QP cells hold the key's `P`.** -/
theorem spQP_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) : SpQP (ρ (.c 0)) (ρ (.c 1)) (spP pk) := by
  obtain ⟨h0, h1, -⟩ := spCell_canon hc
  rw [h0, h1]
  exact ⟨length_spP pk, by simp, by simp, by simp, by simp⟩

/-- **A bottom-layer row's prefix** from the QP cells: `P ‖ ADRS(0, tree, type, keyPair, w2, w3)`. -/
theorem rowPrefix_qp {f : KeccakFlags} {cells : Fin 13 → E} {imm : K} {P : List UInt8}
    {tree type keyPair w2 w3 : ℕ} (hq : SpQP (cells 0) (cells 1) P) (ht : tree < 2 ^ 24) (hty : type < 256)
    (hkp : keyPair < 2 ^ 32) (hw2 : w2 < 2 ^ 32) (hw3 : w3 < 2 ^ 32)
    (h3 : lane3 f cells = byteSwap (UInt64.ofNat (2 ^ 40 * tree + 2 ^ 32 * type + keyPair)))
    (h4 : lane4 f cells imm = byteSwap (UInt64.ofNat (2 ^ 32 * w2 + w3))) :
    RowPrefix f cells imm (P ++ Sphincs.address 0 tree type keyPair w2 w3) :=
  rowPrefix_sp hq.length hq.low0 hq.lane0 hq.lane1 (by rw [hq.lane2]; simp) (by norm_num) ht hty hkp hw2 hw3
    h3 h4

/-! ## The frame -/

/-- `X` with every part zero but the frame. -/
abbrev spXz : Sphincs.Bytes :=
  Sphincs.messageDigestInput (List.replicate 18 0) (List.replicate 18 0) (List.replicate 18 0) (List.replicate 36 0)

/-- **The frame's constant cells** are the frame's lanes `8` to `11`. -/
theorem spFrame_lanes : spFrame0 = cellL (padBlock spXz) 8 ∧ spFrame1 = cellL (padBlock spXz) 10 := by
  decide +kernel

/-- Lanes `8` to `11` of every `X` are the frame's. -/
theorem spFrame_lane {R P root msg : Sphincs.Bytes} (hR : R.length = 18) (hP : P.length = 18)
    (hr : root.length = 18) (hm : msg.length = 36) {l : ℕ} (hl : 8 ≤ l) (hl' : l < 12) :
    littleEndianLane (padBlock spXz) l = littleEndianLane (padBlock (Sphincs.messageDigestInput R P root msg)) l := by
  apply leLane_congr
  intro k hk
  rw [padBlock132_getD (length_mdi (by simp) (by simp) (by simp) (by simp)) (by omega),
    padBlock132_getD (length_mdi hR hP hr hm) (by omega), getD_mdi_frame (by simp) (by simp) (by simp) (by omega)
      (by omega), getD_mdi_frame hR hP hr (by omega) (by omega)]

/-! ## The row -/

theorem spDig_flags :
    let f : KeccakFlags := .ofBits { dig := true, w0 := true, w1 := true }
    f.dig = true ∧ f.start = false ∧ f.st = false ∧ f.sw = none ∧ f.w0 = true ∧ f.w1 = true ∧ f.trunc = false := by
  decide

/-- **`H_msg`'s cells are the digest**: with a canonical claim's cells and the hinted value `R`,
`d[0]` and `d[1]` hold the 32 bytes of Keccak-256 of `R ‖ P ‖ root ‖ M'`. -/
theorem sp_dig_bytes {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {R : Vector UInt8 18} (hfit : CmdFits ρ spDigCmd R) :
    (ρ (.d 0)).toBytes ++ (ρ (.d 1)).toBytes =
      Id.run (Sphincs.keccak (m := Id) keccakF1600
        (Sphincs.messageDigestInput R.toList (spP pk) (spRoot pk) m.bytes.toList)) := by
  obtain ⟨hd, hst, hst', hsw, hw0, hw1, htr⟩ := spDig_flags
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := spCell_canon hc
  obtain ⟨hF0, hF1⟩ := spFrame_lanes
  have hRl : R.toList.length = 18 := by simp
  have hX := length_mdi (msg := m.bytes.toList) hRl (length_spP pk) (length_spRoot pk) (by simp)
  have hX0 := length_mdi (msg := m.bytes.toList) (R := List.replicate 18 0) (by simp) (length_spP pk)
    (length_spRoot pk) (by simp)
  generalize hXd : Sphincs.messageDigestInput R.toList (spP pk) (spRoot pk) m.bytes.toList = X at hX
  -- the claim's block and `X`'s agree past `R`
  have hge : ∀ j, 18 ≤ j → (spB0 pk m).getD j 0 = (padBlock X).getD j 0 := fun j hj =>
    padBlock_getD_ge hX0 hX (fun j hj _ => by rw [← hXd, getD_mdi_ge (by simp) hj, getD_mdi_ge hRl hj]) hj
  have hlane : ∀ l, 3 ≤ l → littleEndianLane (spB0 pk m) l = littleEndianLane (padBlock X) l :=
    fun l hl => leLane_congr fun k _ => hge _ (by omega)
  have hfr : ∀ l, 8 ≤ l → l < 12 → littleEndianLane (padBlock spXz) l = littleEndianLane (padBlock X) l :=
    fun l h1 h2 => hXd ▸ spFrame_lane hRl (length_spP pk) (length_spRoot pk) (by simp) h1 h2
  obtain ⟨input, hin, hw⟩ := (hfit : Core.KeccakHolds _ _ _ _ _)
  have hcells : ∀ c : Fin 13, Core.cellsOf (.ofBits { dig := true, w0 := true, w1 := true })
      ((([kn 0, sv (.c 2), sv (.c 3), sv (.c 4), .const spFrame0, .const spFrame1, sv (.c 5), sv (.c 6),
        sv (.c 7)] ++ capZero) : List (Tm SphName)).map (Tm.eval ρ)) c =
      [0, cellL (spB0 pk m) 2, cellL (spB0 pk m) 4, cellL (spB0 pk m) 6, cellL (padBlock spXz) 8,
        cellL (padBlock spXz) 10, cellL (spB0 pk m) 12, cellL (spB0 pk m) 14, cellL (spB0 pk m) 16, 0, 0, 0,
        0].getD c.val 0 := by
    rintro ⟨n, hn⟩
    interval_cases n <;>
      simp [Core.cellsOf, KeccakFlagBits.unread, Core.cells13, capZero, hd, hst, h2, h3, h4, h5, h6, h7, hF0,
        hF1, Tm.eval, word_zero]
  rw [keccakInput_dig (D := padBlock X) hd ?hR ?h2 ?hmid ?hcap] at hin
  case hR =>
    intro i hi
    rw [padBlock132_getD hX (by omega), ← hXd, getD_mdi_lt hRl hi]
  case h2 =>
    intro k hk
    rw [hcells]
    simp only [Fin.val_one, List.getD_cons_succ, List.getD_cons_zero]
    rw [show (0 : Fin 2) = ⟨0, by omega⟩ from rfl, limb_cellL]
    show byteOf (littleEndianLane (spB0 pk m) (2 + 0)) k = _
    rw [byteOf_lane _ _ hk]
    split
    · show (padBlock (Sphincs.messageDigestInput (List.replicate 18 0) (spP pk) (spRoot pk) m.bytes.toList)).getD _ 0 = 0
      rw [padBlock132_getD hX0 (by omega), getD_mdi_lt (by simp) (by omega)]
      rename_i hk2
      interval_cases k <;> rfl
    · rw [hge _ (by omega)]
  case hmid =>
    intro l hl3 hl17
    rw [evenLane_lt17 _ hl17, hcells]
    by_cases hfl : 8 ≤ l ∧ l < 12
    · obtain ⟨h8, h12⟩ := hfl
      interval_cases l <;> simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
        limb_cellL] <;> exact hfr _ (by omega) (by omega)
    · interval_cases l <;> simp only [Nat.reduceDiv, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
        limb_cellL] <;> first
        | exact absurd ⟨by omega, by omega⟩ hfl
        | exact hlane _ (by omega)
  case hcap =>
    intro c hc9
    rw [hcells]
    rcases c with ⟨n, hn⟩
    simp only at hc9 ⊢
    interval_cases n <;> simp
  rw [← Option.some.inj hin] at hw
  unfold Core.KeccakWrites at hw
  rw [ite_eq_right (by simp [hst']), hsw] at hw
  have e0 := hw.1 hw0
  have e1 := hw.2 hw1
  simp only [List.map_cons, List.map_nil, Tm.eval, List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  rw [htr] at e1
  rw [← hXd, sp_keccak_one _ (by rw [hXd, hX]; decide), hXd, e0, e1]
  simp [E.toBytes, K.toBytes, firstOutputCell, secondOutputCell, digestBytes, digestOf]

/-- **The message digest of `R` is the windows' index and the FORS trees' leaves**: with a canonical
claim's cells, `H_msg`'s hinted value `R` and the check's commands. -/
theorem sp_messageDigest (hs : Cmd.SatList rd ρ sphincsRef) {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hc : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {R : Vector UInt8 18} (hfit : CmdFits ρ spDigCmd R) :
    Id.run (Sphincs.messageDigest (m := Id) keccakF1600 R.toList (spP pk) (spRoot pk) m.bytes.toList) =
      (spIndexOf ρ, spIndicesOf ρ) := by
  rw [messageDigest_eq, ← sp_dig_bytes hc hfit, sp_md_cells hs]

end
end LeanVM.Guest.B1.Sig
