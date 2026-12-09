/-
  LeanVM.Guest.B1.Sig.SphincsDigest

  `verify_lean_sphincs`'s claim row and `H_msg`, read off its commands at a table reader: the
  claim's cells hashed into the claim, and the message digest's FORS leaves and index.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsFors
public import LeanVM.Guest.B1.Sig.KClaim
public import LeanVM.Facts.DigestValue
public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.SpTop
import LeanVM.Guest.B1.Sig.KDigest
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import LeanVM.ToMathlib.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The claim and the message digest

* `spClaim_sound`: the claim row hashes the eight hinted cells (`spCs`), and the two words at the
  claim's pointer are the digest's cells.
* `spHmsg_sound`: with the cells a key's and a message's, `H_msg`'s two rows (plain, even) read
  `X = R ‖ PK.seed ‖ PK.root ‖ M'` padded, then `X ‖ 0x01` padded: `R`'s first sixteen bytes the
  cell `r0`, its last two the byte table's words at `rt[0]` and `rt[1]` in `d1c`, the rest the
  claim's cells and `FRAME`'s constants (`hmsg_block`). Their written cells `d0[0]`, `d0[1]`, `d1`
  are the digest's (`spMessageDigest_halves`).
* `spDigest_sound`: those cells are the accumulators the windows wrote (`spDigest`), so the
  digest's FORS leaves are the windows' arms (`spForsLeaf`) and its index the layers' bytes and the
  top window's.

The range checks of `rt[0]`, `rt[1]` and `junk[0]` are read as their meaning (`SpRangeOK`): each
word a power `g^a`, `a < 256`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The claim row -/

/-- A `KECCAK` command at a table reader holds at some row. -/
theorem sp_keccakWords_row (hfree : rd.free = false) {msgs : List E} {tok : E}
    {outs : List E} {imm : ℕ} {flags : KeccakFlags} (h : KeccakWords rd msgs tok outs imm flags) :
    ∃ p, p < rd.rows ∧ KeccakAt rd p msgs tok outs imm flags := by
  rcases h.2.2 with h | h
  · simp [hfree] at h
  · exact h

/-- The claim row's and `H_msg`'s first row's flags. -/
abbrev spW01Flags : KeccakFlags := .ofBits { w0 := true, w1 := true }

/-- `H_msg`'s second row's flags. -/
abbrev spW0Flags : KeccakFlags := .ofBits { w0 := true }

theorem spW01Flags_facts : plainFlags spW01Flags = true ∧ spW01Flags.odd = false ∧
    spW01Flags.cont = false ∧ spW01Flags.sw = none ∧ spW01Flags.w0 = true ∧
    spW01Flags.w1 = true ∧ spW01Flags.trunc = false ∧ ∀ c, spW01Flags.skips c = false := by
  decide

theorem spW0Flags_facts : plainFlags spW0Flags = true ∧ spW0Flags.odd = false ∧
    spW0Flags.cont = false ∧ spW0Flags.sw = none ∧ spW0Flags.w0 = true ∧
    ∀ c, spW0Flags.skips c = false := by
  decide

theorem spClaim_msgs (ρ : SphName → E) :
    ((List.range 8).map (fun i => (Tm.v (SphName.c i) : Tm SphName)) ++ [nc (2 ^ 63 + 1)]).map (Tm.eval ρ) =
      spCs ρ ++ [claimPad] := by
  simp [spCs, Tm.eval, claimPad, List.range_succ]

/-- **The claim at the pointer is the digest of the hinted cells.** -/
theorem spClaim_sound (hfree : rd.free = false) (hs : Cmd.SatList rd ρ spPrologue) :
    ClaimAt rd.read (ρ .signer) (Node.cellsDigest (spCs ρ)) := by
  obtain ⟨hpl, hod, hco, hsw, hw0', hw1', htr, hsk⟩ := spW01Flags_facts
  rw [spPrologue, Cmd.satList_append] at hs
  obtain ⟨hl0, hl1, hk, -⟩ := hs.1
  change LoadHolds rd (ρ .signer) 0 (ρ (.sk 0)) at hl0
  change LoadHolds rd (ρ .signer) 1 (ρ (.sk 1)) at hl1
  change KeccakWords rd (((List.range 8).map (fun i => (Tm.v (SphName.c i) : Tm SphName)) ++
    [nc (2 ^ 63 + 1)]).map (Tm.eval ρ)) ((nc (2 ^ 63 + 1)).eval ρ) [ρ (.sk 0), ρ (.sk 1)] 0
    spW01Flags at hk
  rw [spClaim_msgs] at hk
  obtain ⟨p, -, hat⟩ := sp_keccakWords_row hfree hk
  obtain ⟨⟨v, input, hin, hout⟩, -, hw, -⟩ := hat
  have hcs : (spCs ρ).length = 8 := by simp [spCs]
  have hcells : cellsOf spW01Flags (spCs ρ ++ [claimPad]) = blockMsg (spCs ρ ++ [claimPad]) := by
    funext c
    simp only [cellsOf, hsk, Bool.false_eq_true, ite_false, cells9, blockMsg]
  rw [hcells, keccakInput_claim hpl hod hco _ hcs] at hin
  rw [← Option.some.inj hin] at hout
  obtain ⟨h0, h1⟩ := claim_outputs _ hcs
  rw [hsw] at hw
  obtain ⟨hw0, hw1⟩ := hw
  have e0 := hw0 hw0'
  have e1 := hw1 hw1'
  rw [hout, h0] at e0
  rw [hout, htr, h1] at e1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
  refine ⟨?_, ?_⟩
  · simpa [digestCells, Node.cellsDigest, e0] using hl0
  · simpa [digestCells, Node.cellsDigest, e1] using hl1

/-! ## `H_msg`'s input -/

/-- `X = R ‖ PK.seed ‖ PK.root ‖ M'`, `H_msg`'s 132 bytes. -/
abbrev spX (R : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) : List UInt8 :=
  Sphincs.Verification.messageDigestInput R pk.publicSeed pk.root m

theorem length_spX (R : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    (spX R pk m).length = 132 := by
  simp [spX, Sphincs.Verification.messageDigestInput, Sphincs.framedMessage, Sphincs.contextString,
    HashSig.littleEndianBytes]

/-- `X` past `R`: the same for every randomizer. -/
theorem spX_drop18 (R R' : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    (spX R pk m).drop 18 = (spX R' pk m).drop 18 := by
  simp only [spX, Sphincs.Verification.messageDigestInput, List.append_assoc]
  rw [List.drop_left' (by simp [HashSig.littleEndianBytes]),
    List.drop_left' (by simp [HashSig.littleEndianBytes])]

theorem spX_getD_ge (R R' : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    {j : ℕ} (hj : 18 ≤ j) : (spX R pk m).getD j 0 = (spX R' pk m).getD j 0 := by
  have h := congrArg (fun l => l.getD (j - 18) 0) (spX_drop18 R R' pk m)
  simp only [List.getD_drop] at h
  rwa [Nat.add_sub_cancel' hj] at h

/-- `X` from byte `54`: the framed message. -/
theorem spX_drop54 (R : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    (spX R pk m).drop 54 = Sphincs.framedMessage m := by
  simp only [spX, Sphincs.Verification.messageDigestInput]
  exact List.drop_left' (by simp [HashSig.littleEndianBytes])

theorem spX_take18 (R : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    (spX R pk m).take 18 = HashSig.littleEndianBytes 18 R := by
  simp only [spX, Sphincs.Verification.messageDigestInput, List.append_assoc]
  exact List.take_left' (by simp [HashSig.littleEndianBytes])

/-- A padded block of `132` bytes: the bytes, then the padding. -/
theorem padBlock132_getD {X : List UInt8} (hX : X.length = 132) {j : ℕ} (hj : j < 132) :
    (padBlock X).getD j 0 = X.getD j 0 := by
  rw [padBlock_getD X (by omega) (by omega), hX, ite_eq_left hj]

/-- Two padded blocks of `132`-byte strings agreeing from byte `18` agree from byte `18`. -/
theorem padBlock_getD_ge {X X' : List UInt8} (hX : X.length = 132) (hX' : X'.length = 132)
    (h : ∀ j, 18 ≤ j → X.getD j 0 = X'.getD j 0) {j : ℕ} (hj : 18 ≤ j) :
    (padBlock X).getD j 0 = (padBlock X').getD j 0 := by
  by_cases h136 : j < 136
  · rw [padBlock_getD X (by omega) h136, padBlock_getD X' (by omega) h136, hX, hX', h j hj]
  · rw [List.getD_eq_default _ _ (by rw [length_padBlock _ (by simp [rate]; omega)]; simp [rate]; omega),
      List.getD_eq_default _ _ (by rw [length_padBlock _ (by simp [rate]; omega)]; simp [rate]; omega)]

/-! ## Bytes of cells -/

theorem cellByte_eq_getD (c : E) {b : ℕ} (hb : b < 16) : cellByte c b = (cellBytes c).getD b 0 := by
  unfold cellByte cellBytes
  by_cases h8 : b < 8
  · have e : (⟨b / 8 % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp; omega)
    rw [e, List.getD_append _ _ _ _ (by simp [K.toBytes]; omega), Nat.mod_eq_of_lt h8]
  · have e : (⟨b / 8 % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp; omega)
    rw [e, List.getD_append_right _ _ _ _ (by simp [K.toBytes]; omega)]
    simp only [K.toBytes, length_wordBytes]
    congr 1
    omega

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

/-- **A cell of two consecutive lanes of `B` holds `B`'s sixteen bytes from the first.** -/
theorem cellBytes_ofLanes {B : List UInt8} {a : ℕ} (h : 8 * a + 16 ≤ B.length) :
    cellBytes (E.ofLimbs (K.ofLane (littleEndianLane B a)) (K.ofLane (littleEndianLane B (a + 1)))) =
      (B.drop (8 * a)).take 16 := by
  simp only [cellBytes, ofLimbs_limb0, ofLimbs_limb1, K.toBytes, lane_ofLane]
  rw [wordBytes_leLane_take (by omega), wordBytes_leLane_take (by omega),
    show (16 : ℕ) = 8 + 8 from rfl, List.take_add, List.drop_drop, show 8 * a + 8 = 8 * (a + 1) by ring]

/-- **Nine cells hold a block's 136 bytes**: each of the first eight its sixteen, the last its
eight. -/
theorem cellsBytes9_take {a0 a1 a2 a3 a4 a5 a6 a7 a8 : E} {B : List UInt8} (hB : B.length = 136)
    (h0 : cellBytes a0 = (B.drop 0).take 16) (h1 : cellBytes a1 = (B.drop 16).take 16)
    (h2 : cellBytes a2 = (B.drop 32).take 16) (h3 : cellBytes a3 = (B.drop 48).take 16)
    (h4 : cellBytes a4 = (B.drop 64).take 16) (h5 : cellBytes a5 = (B.drop 80).take 16)
    (h6 : cellBytes a6 = (B.drop 96).take 16) (h7 : cellBytes a7 = (B.drop 112).take 16)
    (h8 : (cellBytes a8).take 8 = B.drop 128) :
    (cellsBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8]).take 136 = B := by
  apply ext_getD (by simp [hB])
  intro j hj
  simp only [List.length_take, length_cellsBytes, List.length_cons, List.length_nil] at hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD,
    getD_cellsBytes, cellByte_eq_getD _ (Nat.mod_lt _ (by norm_num))]
  have hcell : ∀ i < 8, ∀ a : E, cellBytes a = (B.drop (16 * i)).take 16 → j / 16 = i →
      (cellBytes a).getD (j % 16) 0 = B.getD j 0 := by
    intro i hi a ha hji
    rw [ha, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (Nat.mod_lt _ (by norm_num)),
      List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    congr 1; omega
  have hq : j / 16 < 9 := by omega
  interval_cases hji : j / 16
  · exact hcell 0 (by norm_num) _ h0 rfl
  · exact hcell 1 (by norm_num) _ h1 rfl
  · exact hcell 2 (by norm_num) _ h2 rfl
  · exact hcell 3 (by norm_num) _ h3 rfl
  · exact hcell 4 (by norm_num) _ h4 rfl
  · exact hcell 5 (by norm_num) _ h5 rfl
  · exact hcell 6 (by norm_num) _ h6 rfl
  · exact hcell 7 (by norm_num) _ h7 rfl
  · have := congrArg (fun l => l.getD (j % 16) 0) h8
    simp only [List.getD_drop] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega), ← List.getD_eq_getElem?_getD] at this
    show (cellBytes a8).getD (j % 16) 0 = B.getD j 0
    rw [this]; congr 1; omega

/-- **A plain fresh even row over nine cells holding a block** absorbs the block into the zero
state. -/
theorem keccakInput_block {f : KeccakFlags} (hf : plainFlags f = true) (hod : f.odd = false)
    (hco : f.cont = false) (hsk : ∀ c, f.skips c = false) {L : List E} {D : List UInt8}
    (hB : (cellsBytes L).take 136 = padBlock D) (prev : KeccakState) (v : List UInt8) :
    keccakInput f (cellsOf f L) (K.ofBits 0) prev v = some (xorRate zeroState (padBlock D)) := by
  have hcells : cellsOf f L = blockMsg L := by
    funext c
    simp only [cellsOf, hsk, Bool.false_eq_true, ite_false, cells9, blockMsg]
  rw [hcells, keccakInput_plain hf, withImmediate_zero, hco, hod, ite_eq_right (by decide),
    messageState_blockMsg, ← xorRate_take zeroState (blockBytes false L), ← hB]
  rfl

/-! ## The canonical cells -/

theorem getD_dropTake (L : List UInt8) {a n j : ℕ} (hj : j < n) :
    ((L.drop a).take n).getD j 0 = L.getD (a + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD]

theorem getD_take_lt (L : List UInt8) {n j : ℕ} (hj : j < n) : (L.take n).getD j 0 = L.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, ← List.getD_eq_getElem?_getD]

/-- A canonical claim's cell `i`, of the key's fields and the message. -/
def spClaimCell (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (i : ℕ) : E :=
  (Node.packedClaimCells (HashSig.littleEndianBytes 18 pk.publicSeed) (spX 0 pk m) 12).getD i 0

theorem spCells_eq {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (h : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) {i : ℕ} (hi : i < 8) :
    ρ (.c i) = spClaimCell pk.fields m i := by
  have := congrArg (fun l : List E => l.getD i 0) h
  simpa [spCs, hi, spClaimCell, Node.LeanSphincsClaim.cells] using this

theorem spX_lt_rate (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    ∀ R, (spX R pk m).length < rate := fun R => by rw [length_spX]; decide

theorem spClaimCell_lanes (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) {i : ℕ} (hi : 2 ≤ i)
    (hi' : i < 7) : spClaimCell pk m i = E.ofLimbs
      (K.ofLane (littleEndianLane (padBlock (spX 0 pk m)) (if i < 5 then 2 * i - 2 else 2 * i + 2)))
      (K.ofLane (littleEndianLane (padBlock (spX 0 pk m)) ((if i < 5 then 2 * i - 2 else 2 * i + 2) + 1))) := by
  interval_cases i <;> simp [spClaimCell, Node.packedClaimCells, spX_lt_rate pk m]

theorem spClaimCell_seven (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    spClaimCell pk m 7 = E.ofLimbs (K.ofLane (littleEndianLane (padBlock (spX 0 pk m)) 16)) 0 := by
  have h17 : littleEndianLane (padBlock (spX 0 pk m)) 17 = 0 := by
    rw [leLane_eq_drop, List.drop_eq_nil_of_le (by
      rw [length_padBlock _ (le_of_lt (spX_lt_rate pk m 0))]; decide), leLane_nil]
  simp [spClaimCell, Node.packedClaimCells, spX_lt_rate pk m]
  exact congrArg K.ofLane h17

/-- **A canonical claim's QP cells**: `PK.seed`, layer `0`. -/
theorem spQP_of_canon {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (h : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    SpQP (ρ (.c 0)) (ρ (.c 1)) pk.fields.publicSeed 0 := by
  rw [spCells_eq h (by norm_num), spCells_eq h (by norm_num)]
  refine ⟨?_, ?_, ?_⟩ <;> simp [spClaimCell, Node.packedClaimCells]

/-! ## `H_msg`'s blocks -/

/-- Lists agreeing from byte `k` agree on a window there. -/
theorem dropTake_congr {L L' : List UInt8} {k : ℕ} (h : ∀ j, k ≤ j → L.getD j 0 = L'.getD j 0)
    {a n : ℕ} (ha : k ≤ a) (hl : L.length = L'.length) : (L.drop a).take n = (L'.drop a).take n := by
  apply ext_getD (by simp [hl])
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  rw [getD_dropTake _ (by omega), getD_dropTake _ (by omega), h _ (by omega)]

theorem length_padBlock132 {X : List UInt8} (hX : X.length ≤ 135) : (padBlock X).length = 136 :=
  length_padBlock _ (by simp [rate]; omega)

/-- `FRAME`'s two constant cells hold the context's last 32 bytes. -/
theorem frame_bytes : cellBytes spFrame0 ++ cellBytes spFrame1 = Sphincs.contextString.drop 8 := by
  decide

/-- **`X`'s bytes `64` to `95`**: the context's last 32. -/
theorem spBlock_frame (R : Sphincs.Randomizer) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) :
    ((padBlock (spX R pk m)).drop 64).take 32 = Sphincs.contextString.drop 8 := by
  have hX := length_spX R pk m
  have hB := length_padBlock132 (by omega : (spX R pk m).length ≤ 135)
  have e1 : ((padBlock (spX R pk m)).drop 64).take 32 = ((spX R pk m).drop 64).take 32 := by
    apply ext_getD (by simp [hB, hX])
    intro j hj
    simp only [List.length_take, List.length_drop, hB] at hj
    rw [getD_dropTake _ (by omega), getD_dropTake _ (by omega), padBlock132_getD hX (by omega)]
  rw [e1, show (64 : ℕ) = 54 + 10 from rfl, ← List.drop_drop, spX_drop54]
  simp [Sphincs.framedMessage, Sphincs.contextString]

/-- A word of a 16-bit number's bytes: its two bytes, then zeros. -/
theorem cellBytes_word16 {n : ℕ} (hn : n < 2 ^ 16) {t : ℕ} (ht : t < 16) :
    (cellBytes (word n 0)).getD t 0 = if t = 0 then UInt8.ofNat n else if t = 1 then UInt8.ofNat (n / 256)
      else 0 := by
  simp only [cellBytes, word, ofLimbs_limb0, ofLimbs_limb1, K.toBytes, lane_ofBits]
  by_cases h8 : t < 8
  · rw [List.getD_append _ _ _ _ (by simp; omega), getD_wordBytes _ h8,
      show ((UInt64.ofNat n) >>> (8 * t).toUInt64).toUInt8 = byteOf (UInt64.ofNat n) t from rfl,
      byteOf_ofNat' _ h8]
    apply UInt8.toNat_inj.mp
    interval_cases t <;> simp [UInt8.toNat_ofNat'] <;> omega
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [length_wordBytes]
    rw [getD_wordBytes _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

theorem le18_zero_getD {t : ℕ} (ht : t < 2) :
    (HashSig.littleEndianBytes 18 (0 : Sphincs.Randomizer)).getD (16 + t) 0 = 0 := by
  interval_cases t <;> decide

/-- **`H_msg`'s first block**: the cell `r0` (`R`'s first sixteen bytes), `d1c` (the claim's cell
`2` with `R`'s last two bytes), the claim's cells and `FRAME`'s constants hold `X`, padded. -/
theorem hmsg_block1 (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) {r0 d1c : E} {a0 a1 : ℕ}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (hd : d1c = spClaimCell pk m 2 + word (a0 + 256 * a1) 0)
    {R : Sphincs.Randomizer}
    (hR : HashSig.littleEndianBytes 18 R = r0.toBytes ++ [UInt8.ofNat a0, UInt8.ofNat a1]) :
    (cellsBytes [r0, d1c, spClaimCell pk m 3, spClaimCell pk m 4, spFrame0, spFrame1, spClaimCell pk m 5,
      spClaimCell pk m 6, spClaimCell pk m 7]).take 136 = padBlock (spX R pk m) := by
  have hX := length_spX R pk m
  have hX0 := length_spX 0 pk m
  have hB := length_padBlock132 (by omega : (spX R pk m).length ≤ 135)
  have hB0 := length_padBlock132 (by omega : (spX 0 pk m).length ≤ 135)
  have hge : ∀ j, 18 ≤ j → (padBlock (spX 0 pk m)).getD j 0 = (padBlock (spX R pk m)).getD j 0 :=
    fun j hj => padBlock_getD_ge hX0 hX (fun j hj => spX_getD_ge 0 R pk m hj) hj
  have hcl0 : ∀ i, 2 ≤ i → i < 7 → cellBytes (spClaimCell pk m i) =
      ((padBlock (spX 0 pk m)).drop (8 * (if i < 5 then 2 * i - 2 else 2 * i + 2))).take 16 := by
    intro i hi hi'
    rw [spClaimCell_lanes pk m hi hi', cellBytes_ofLanes (by rw [hB0]; split <;> omega)]
  have hcl : ∀ i, 3 ≤ i → i < 7 → cellBytes (spClaimCell pk m i) =
      ((padBlock (spX R pk m)).drop (8 * (if i < 5 then 2 * i - 2 else 2 * i + 2))).take 16 := by
    intro i hi hi'
    rw [hcl0 i (by omega) hi']
    exact dropTake_congr hge (by split <;> omega) (by rw [hB0, hB])
  have hfr := spBlock_frame R pk m
  rw [← frame_bytes] at hfr
  have hlf : (cellBytes spFrame0).length = 16 := by simp
  have hRb : ∀ j < 18, (padBlock (spX R pk m)).getD j 0 = (HashSig.littleEndianBytes 18 R).getD j 0 := by
    intro j hj
    rw [padBlock132_getD hX (by omega), ← spX_take18 R pk m, getD_take_lt _ hj]
  have hRb0 : ∀ j < 18, (padBlock (spX 0 pk m)).getD j 0 =
      (HashSig.littleEndianBytes 18 (0 : Sphincs.Randomizer)).getD j 0 := by
    intro j hj
    rw [padBlock132_getD hX0 (by omega), ← spX_take18 0 pk m, getD_take_lt _ hj]
  refine cellsBytes9_take hB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- `R`'s first sixteen bytes
    apply ext_getD (by simp [hB])
    intro j hj
    simp only [length_cellBytes] at hj
    rw [getD_dropTake _ hj, Nat.zero_add, hRb j (by omega), hR,
      List.getD_append _ _ _ _ (by simp [E.toBytes, K.toBytes]; omega)]
    rfl
  · -- `d1c`
    apply ext_getD (by simp [hB])
    intro t ht
    simp only [length_cellBytes] at ht
    rw [← cellByte_eq_getD _ ht, hd, cellByte_add, cellByte_eq_getD _ ht, cellByte_eq_getD _ ht,
      hcl0 2 (by norm_num) (by norm_num), cellBytes_word16 (by omega) ht, getD_dropTake _ ht,
      getD_dropTake _ ht]
    simp only [show (2 : ℕ) < 5 from by norm_num, ↓reduceIte, show 8 * (2 * 2 - 2) = 16 from rfl]
    by_cases h2 : 2 ≤ t
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), UInt8.xor_zero, hge _ (by omega)]
    · rw [hRb0 _ (by omega), le18_zero_getD (by omega), UInt8.zero_xor, hRb _ (by omega), hR,
        List.getD_append_right _ _ _ _ (by simp [E.toBytes, K.toBytes])]
      have hl16 : r0.toBytes.length = 16 := by simp [E.toBytes, K.toBytes]
      rw [hl16, Nat.add_sub_cancel_left]
      have e0 : UInt8.ofNat (a0 + 256 * a1) = UInt8.ofNat a0 := by
        apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega
      have e1 : UInt8.ofNat ((a0 + 256 * a1) / 256) = UInt8.ofNat a1 := by
        apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega
      interval_cases t
      · simp only [↓reduceIte, List.getD_cons_zero, e0]
      · simp only [one_ne_zero, ↓reduceIte, List.getD_cons_succ, List.getD_cons_zero, e1]
  · have := hcl 3 (by norm_num) (by norm_num); simpa using this
  · have := hcl 4 (by norm_num) (by norm_num); simpa using this
  · have := congrArg (List.take 16) hfr
    rw [List.take_take, List.take_left' hlf] at this
    simpa using this.symm
  · have := congrArg (List.drop 16) hfr
    rw [List.drop_left' hlf, List.drop_take, List.drop_drop] at this
    simpa using this.symm
  · have := hcl 5 (by norm_num) (by norm_num); simpa using this
  · have := hcl 6 (by norm_num) (by norm_num); simpa using this
  · rw [spClaimCell_seven]
    simp only [cellBytes, ofLimbs_limb0, K.toBytes, lane_ofLane]
    rw [List.take_left' (by simp), wordBytes_leLane_take (by rw [hB0])]
    apply ext_getD (by rw [List.length_take, List.length_drop, List.length_drop, hB0, hB]; rfl)
    intro j hj
    simp only [List.length_take, List.length_drop, hB0] at hj
    rw [getD_dropTake _ (by omega), List.getD_drop, hge _ (by omega)]

/-- **Nine cells holding a block, the last changed**: the bytes below `128` stay the first block's,
the last cell's first eight give the rest. -/
theorem cellsBytes9_last {a0 a1 a2 a3 a4 a5 a6 a7 a8 a8' : E} {B B2 : List UInt8} (hB2 : B2.length = 136)
    (h : (cellsBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8]).take 136 = B)
    (hlow : ∀ j < 128, B.getD j 0 = B2.getD j 0) (h8 : (cellBytes a8').take 8 = B2.drop 128) :
    (cellsBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8']).take 136 = B2 := by
  apply ext_getD (by simp [hB2])
  intro j hj
  simp only [List.length_take, length_cellsBytes, List.length_cons, List.length_nil] at hj
  rw [getD_take_lt _ (by omega), getD_cellsBytes]
  by_cases hlo : j < 128
  · have he : ∀ i < 8, [a0, a1, a2, a3, a4, a5, a6, a7, a8'].getD i 0 = [a0, a1, a2, a3, a4, a5, a6, a7, a8].getD i 0 := by
      intro i hi; interval_cases i <;> rfl
    rw [he _ (by omega), ← getD_cellsBytes, ← getD_take_lt _ (show j < 136 by omega), h, hlow j hlo]
  · have hq : j / 16 = 8 := by omega
    rw [hq, cellByte_eq_getD _ (Nat.mod_lt _ (by norm_num))]
    show (cellBytes a8').getD (j % 16) 0 = _
    rw [← getD_take_lt _ (show j % 16 < 8 by omega), h8, List.getD_drop]
    congr 1; omega

theorem cellBytes_word_getD (n : ℕ) {t : ℕ} (ht : t < 8) :
    (cellBytes (word n 0)).getD t 0 = UInt8.ofNat (n % 2 ^ 64 / 256 ^ t) := by
  simp only [cellBytes, word, ofLimbs_limb0, K.toBytes]
  rw [List.getD_append _ _ _ _ (by simp; omega), getD_wordBytes _ ht,
    show (((K.ofBits n).lane) >>> (8 * t).toUInt64).toUInt8 = byteOf (K.ofBits n).lane t from rfl,
    byteOf_lane_ofBits _ ht]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  interval_cases t <;> omega

/-- **`H_msg`'s second block**: the first's cells, the last with `0x01` at byte `133`, hold
`X ‖ 0x01`, padded. -/
theorem hmsg_block2 (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) {r0 d1c : E} {a0 a1 : ℕ}
    (ha0 : a0 < 256) (ha1 : a1 < 256) (hd : d1c = spClaimCell pk m 2 + word (a0 + 256 * a1) 0)
    {R : Sphincs.Randomizer}
    (hR : HashSig.littleEndianBytes 18 R = r0.toBytes ++ [UInt8.ofNat a0, UInt8.ofNat a1]) :
    (cellsBytes [r0, d1c, spClaimCell pk m 3, spClaimCell pk m 4, spFrame0, spFrame1, spClaimCell pk m 5,
      spClaimCell pk m 6, spClaimCell pk m 7 + word (2 ^ 40) 0]).take 136 = padBlock (spX R pk m ++ [1]) := by
  have hX := length_spX R pk m
  have hX0 := length_spX 0 pk m
  have hX2 : (spX R pk m ++ [1]).length = 133 := by simp [hX]
  have hB2 := length_padBlock132 (by omega : (spX R pk m ++ [1]).length ≤ 135)
  refine cellsBytes9_last hB2 (hmsg_block1 pk m ha0 ha1 hd hR) (fun j hj => ?_) ?_
  · rw [padBlock132_getD hX (by omega), padBlock_getD _ (by omega) (by omega), hX2, ite_eq_left (by omega),
      List.getD_append _ _ _ _ (by omega)]
  · apply ext_getD (by simp [hB2])
    intro k hk
    simp only [List.length_take, length_cellBytes] at hk
    rw [getD_take_lt _ (by omega), ← cellByte_eq_getD _ (by omega), cellByte_add,
      cellByte_eq_getD _ (by omega), cellByte_eq_getD _ (by omega), cellBytes_word_getD _ (by omega),
      spClaimCell_seven]
    simp only [cellBytes, ofLimbs_limb0, K.toBytes, lane_ofLane]
    rw [List.getD_append _ _ _ _ (by simp; omega), getD_wordBytes _ (by omega),
      show ((littleEndianLane (padBlock (spX 0 pk m)) 16) >>> (8 * k).toUInt64).toUInt8 =
        byteOf (littleEndianLane (padBlock (spX 0 pk m)) 16) k from rfl, byteOf_lane _ _ (by omega),
      List.getD_drop, padBlock_getD _ (by omega) (by omega), padBlock_getD _ (by omega) (by omega), hX0, hX2]
    have hlt : k < 8 := by omega
    by_cases hk4 : k < 4
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), List.getD_append _ _ _ _ (by omega),
        spX_getD_ge 0 R pk m (by omega)]
      have : UInt8.ofNat (2 ^ 40 % 2 ^ 64 / 256 ^ k) = 0 := by interval_cases k <;> rfl
      rw [this, UInt8.xor_zero]
    · interval_cases k <;> simp [hX]

/-! ## The message digest from its rows' cells -/

/-- A digest of the number `T`. -/
abbrev spDigestOf (T : ℕ) : Sphincs.MessageDigest := BitVec.ofNat (8 * Sphincs.digestByteCount) T

theorem spKeccakHash_fun :
    (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 : List UInt8 → Id _) = Node.keccakBits :=
  rfl

/-- **`H_msg` from its two calls' cells**: the first call's two cells, then the second call's first
seven bytes. -/
theorem spMessageDigest_halves (pk : Sphincs.PublicKeyFields) (R : Sphincs.Randomizer) (m : HashSig.Message) :
    Id.run (Sphincs.Verification.messageDigest (m := Id) keccakF1600 pk R m) =
      spDigestOf (cellNat (digestHalves (keccak256 (spX R pk m))).1 +
        2 ^ 128 * cellNat (digestHalves (keccak256 (spX R pk m))).2 +
        2 ^ 256 * (cellNat (digestHalves (keccak256 (spX R pk m ++ [1]))).1 % 2 ^ 56)) := by
  simp only [Sphincs.Verification.messageDigest, Sphincs.Verification.messageDigestCall, spKeccakHash_fun,
    Id.run, bind, pure, sp_sequenceFin_id]
  rw [Sphincs.truncateMessageDigest]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, digestValue_eq_sum]
  rw [Fin.sum_univ_eq_sum_range (fun c => (Node.keccakBits (spX R pk m ++ List.replicate c 1)).toNat *
      2 ^ (256 * c)) Sphincs.digestCallCount,
    show Sphincs.digestCallCount = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, keccakBits_toNat, keccakBits_toNat]
  simp only [List.replicate_zero, List.append_nil, List.replicate_one, Nat.mul_zero, pow_zero, mul_one,
    zero_add]
  generalize spX R pk m = B0
  have a0 := cellNat_lt (digestHalves (keccak256 B0)).1
  have b0 := cellNat_lt (digestHalves (keccak256 B0)).2
  generalize cellNat (digestHalves (keccak256 B0)).1 = A0 at *
  generalize cellNat (digestHalves (keccak256 B0)).2 = C0 at *
  generalize cellNat (digestHalves (keccak256 (B0 ++ [1]))).1 = A1
  generalize cellNat (digestHalves (keccak256 (B0 ++ [1]))).2 = C1
  have h2N : 2 ^ (8 * Sphincs.digestByteCount) = 2 ^ 256 * 2 ^ 56 := by
    rw [← pow_add]
    exact congrArg (fun x => 2 ^ x) (show 8 * Sphincs.digestByteCount = 256 + 56 from rfl)
  rw [h2N]
  omega

/-! ## The digest's fields -/

theorem spDigestOf_toNat {T : Nat} (hT : T < 2 ^ (8 * Sphincs.digestByteCount)) :
    (spDigestOf T).toNat = T := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT]

theorem testBit_spByte (T k j : Nat) :
    (spByte T k).testBit j = (decide (j < 8) && T.testBit (8 * k + j)) := by
  rw [spByte, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm j]

theorem spByte_lt (T k : Nat) : spByte T k < 2 ^ 8 := Nat.mod_lt _ (by positivity)

theorem spMessageDigestByte_eq {T p : Nat} (hT : T < 2 ^ (8 * Sphincs.digestByteCount)) :
    Sphincs.messageDigestByte (spDigestOf T) p = spByte T p := by
  rw [Sphincs.messageDigestByte, BitVec.extractLsb'_toNat, spDigestOf_toNat hT, Nat.shiftRight_eq_div_pow,
    spByte]

/-- **Bit `p`, most significant first, is `T`'s bit `spMdPos p`.** -/
theorem spMessageDigestBit_eq {T p : Nat} (hT : T < 2 ^ (8 * Sphincs.digestByteCount)) :
    Sphincs.messageDigestBit (spDigestOf T) p = (T.testBit (spMdPos p)).toNat := by
  rw [Sphincs.messageDigestBit, spMessageDigestByte_eq hT, ← Nat.toNat_testBit, spMdPos, testBit_spByte]
  simp [show 7 - p % 8 < 8 by omega]

/-- **FORS tree `c`'s leaf is `spForsLeafN`** (`base_2b`, FIPS 205 Algorithm 19). -/
theorem spDigestForsLeaves_val {T : Nat} (hT : T < 2 ^ (8 * Sphincs.digestByteCount))
    (c : Sphincs.ForsTreeIndex) : (Sphincs.digestForsLeaves (spDigestOf T) c).val = spForsLeafN T c.val := by
  have hb : ∀ j < 10, Sphincs.messageDigestBit (spDigestOf T) (10 * c.val + j) =
      (T.testBit (spMdPos (10 * c.val + j))).toNat := fun j _ => spMessageDigestBit_eq hT
  have hl := spForsLeafN_lt T c.val
  simp only [Sphincs.digestForsLeaves, Sphincs.forsLeafOfNat, Sphincs.forsTreeHeight]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  rw [hb 0 (by norm_num), hb 1 (by norm_num), hb 2 (by norm_num), hb 3 (by norm_num),
    hb 4 (by norm_num), hb 5 (by norm_num), hb 6 (by norm_num), hb 7 (by norm_num),
    hb 8 (by norm_num), hb 9 (by norm_num)]
  simp only [spForsLeafN, bitsVal, Nat.add_zero] at hl ⊢
  simp (disch := omega) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_zero] at hl ⊢
  norm_num at hl ⊢
  omega

/-- **The index is the tree index's low 18 bits of bytes 35 to 37, big endian, then byte 38**
(FIPS 205 Algorithm 19). -/
theorem spDigestIndex_val {T : Nat} (hT : T < 2 ^ (8 * Sphincs.digestByteCount)) :
    (Sphincs.digestIndex (spDigestOf T)).val =
      ((spByte T 35 % 4) * 2 ^ 16 + spByte T 36 * 2 ^ 8 + spByte T 37) * 2 ^ 8 + spByte T 38 := by
  have b35 := spByte_lt T 35
  have b36 := spByte_lt T 36
  have b37 := spByte_lt T 37
  have b38 := spByte_lt T 38
  simp only [Sphincs.digestIndex, Sphincs.messageDigestBigEndian, Sphincs.forsMessageByteCount,
    Sphincs.treeIndexByteCount, Sphincs.leafIndexByteCount, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil, spMessageDigestByte_eq hT]
  norm_num at b35 b36 b37 b38 ⊢
  omega

/-! ## The range checks and the byte table -/

/-- **The range checks' meaning** (`assert log x < 256`): `rt[0]`, `rt[1]` and `junk[0]` are powers
`g^a`, `a < 256`. -/
def SpRangeOK (ρ : SphName → E) : Prop :=
  (∀ j < 2, spRt ρ j < 256 ∧ ρ (.rt j) = gen ^ spRt ρ j) ∧ ∃ a < 256, ρ (.junk 0) = gen ^ a

/-- **A read of the byte table at `g^a`** is the word of `a`. -/
theorem byte_load {read : K → Option E} {bb d : E} (hbb : ByteBits read bb) {a : ℕ} (ha : a < 256)
    (h : LoadHolds read (bb * gen ^ a) 0 d) : d = word a 0 := by
  obtain ⟨-, h⟩ := h
  obtain ⟨-, hb⟩ := hbb a ha
  have e : (bb * gen ^ a).limb 0 * addressOfIndex 0 = bb.limb 0 * addressOfIndex a := by
    rw [gen_pow_eq_ofK, show (addressOfIndex 0 : K) = 1 from pow_zero _, mul_one]
    conv_lhs => rw [eq_ofLimbs bb]
    rw [ofLimbs_mul_ofK, ofLimbs_limb0]
  rw [e, hb] at h
  exact (Option.some.inj h).symm

theorem spWord_mul_two_pow {a k : ℕ} (hk : k < 64) (ha : a < 2 ^ (64 - k)) :
    word a 0 * word (2 ^ k) 0 = word (a * 2 ^ k) 0 := by
  rw [word_eOfNat, word_eOfNat, word_eOfNat, eOfNat, eOfNat, eOfNat, ← ofK_mul, ofBits_mul_two_pow hk ha]

/-! ## `H_msg`'s rows -/

/-- The randomizer the check reads: `r0`'s sixteen bytes, then `R`'s last two off the byte table. -/
noncomputable abbrev spR (ρ : SphName → E) : Sphincs.Randomizer := HashSig.ofLittleEndianBytes 18 (spRBytes ρ)

theorem le18_spR (ρ : SphName → E) : HashSig.littleEndianBytes 18 (spR ρ) =
    (ρ .r0).toBytes ++ [UInt8.ofNat (spRt ρ 0), UInt8.ofNat (spRt ρ 1)] :=
  le18_spDigestOfBytes (by simp [spRBytes, E.toBytes, K.toBytes])

theorem firstOutputCell_one {D : List UInt8} (h : D.length < 136) :
    firstOutputCell (keccakF1600 (xorRate zeroState (padBlock D))) = (digestHalves (keccak256 D)).1 := by
  rw [keccak256_one D h, digestHalves_digestOf]

theorem secondOutputCell_one {D : List UInt8} (h : D.length < 136) :
    secondOutputCell false (keccakF1600 (xorRate zeroState (padBlock D))) = (digestHalves (keccak256 D)).2 := by
  rw [keccak256_one D h, digestHalves_digestOf]; rfl

/-- **`H_msg`'s rows**: with the claim's cells a key's and a message's, the first row's two written
cells are Keccak-256 of `X`, the second's first of `X ‖ 0x01`. -/
theorem spHmsg_rows (hfree : rd.free = false) (hbb : ByteBits rd.read (ρ .bb))
    (hs : Cmd.SatList rd ρ spPrologue) (hR : SpRangeOK ρ) {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hcan : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    ρ (.d0 0) = (digestHalves (keccak256 (spX (spR ρ) pk.fields m))).1 ∧
      ρ (.d0 1) = (digestHalves (keccak256 (spX (spR ρ) pk.fields m))).2 ∧
      ρ .d1 = (digestHalves (keccak256 (spX (spR ρ) pk.fields m ++ [1]))).1 := by
  obtain ⟨hrt0, hg0⟩ := hR.1 0 (by norm_num)
  obtain ⟨hrt1, hg1⟩ := hR.1 1 (by norm_num)
  rw [spPrologue] at hs
  simp only [Cmd.satList_append] at hs
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, h5⟩, -⟩ := hs
  obtain ⟨hl0, hl1, hd1c, hk1, hk2, -⟩ := h5
  change LoadHolds rd (ρ .bb * ρ (.rt 0)) 0 (ρ (.rb 0)) at hl0
  change LoadHolds rd (ρ .bb * ρ (.rt 1)) 0 (ρ (.rb 1)) at hl1
  rw [hg0] at hl0
  rw [hg1] at hl1
  have hb0 := byte_load hbb hrt0 hl0
  have hb1 := byte_load hbb hrt1 hl1
  change ρ .d1c = ρ (.c 2) + ρ (.rb 0) + ρ (.rb 1) * word 256 0 at hd1c
  have hd : ρ .d1c = spClaimCell pk.fields m 2 + word (spRt ρ 0 + 256 * spRt ρ 1) 0 := by
    rw [hd1c, hb0, hb1, spCells_eq hcan (i := 2) (by norm_num), show (256 : ℕ) = 2 ^ 8 from rfl,
      spWord_mul_two_pow (by norm_num) (by omega), add_assoc, word_add_word, Nat.xor_zero, Nat.xor_comm,
      Nat.mul_comm, two_pow_mul_xor (by omega), Nat.add_comm]
  have hc : ∀ i, i < 8 → ρ (.c i) = spClaimCell pk.fields m i := fun i hi => spCells_eq hcan hi
  have hX := length_spX (spR ρ) pk.fields m
  -- the first row
  obtain ⟨hpl, hod, hco, hsw, hw0', hw1', htr, hsk⟩ := spW01Flags_facts
  obtain ⟨p1, -, hat1⟩ := sp_keccakWords_row hfree hk1
  obtain ⟨⟨v1, input1, hin1, hout1⟩, -, hw1, -⟩ := hat1
  have hm1 : ([Tm.v SphName.r0, Tm.v SphName.d1c, Tm.v (SphName.c 3), Tm.v (SphName.c 4), Tm.const spFrame0,
      Tm.const spFrame1, Tm.v (SphName.c 5), Tm.v (SphName.c 6), Tm.v (SphName.c 7)] : List (Tm SphName)).map
      (Tm.eval ρ) = [ρ .r0, ρ .d1c, spClaimCell pk.fields m 3, spClaimCell pk.fields m 4, spFrame0, spFrame1,
        spClaimCell pk.fields m 5, spClaimCell pk.fields m 6, spClaimCell pk.fields m 7] := by
    simp [Tm.eval, hc 3 (by norm_num), hc 4 (by norm_num), hc 5 (by norm_num), hc 6 (by norm_num),
      hc 7 (by norm_num)]
  rw [hm1, keccakInput_block hpl hod hco hsk (hmsg_block1 pk.fields m hrt0 hrt1 hd (le18_spR ρ))] at hin1
  rw [← Option.some.inj hin1] at hout1
  rw [hsw] at hw1
  have e00 := hw1.1 hw0'
  have e01 := hw1.2 hw1'
  rw [hout1, firstOutputCell_one (by omega)] at e00
  rw [hout1, htr, secondOutputCell_one (by omega)] at e01
  -- the second row
  obtain ⟨hpl2, hod2, hco2, hsw2, hw02, hsk2⟩ := spW0Flags_facts
  obtain ⟨p2, -, hat2⟩ := sp_keccakWords_row hfree hk2
  obtain ⟨⟨v2, input2, hin2, hout2⟩, -, hw2, -⟩ := hat2
  have hm2 : ([Tm.v SphName.r0, Tm.v SphName.d1c, Tm.v (SphName.c 3), Tm.v (SphName.c 4), Tm.const spFrame0,
      Tm.const spFrame1, Tm.v (SphName.c 5), Tm.v (SphName.c 6), Tm.add (Tm.v (SphName.c 7)) (nc (2 ^ 40))] :
      List (Tm SphName)).map (Tm.eval ρ) = [ρ .r0, ρ .d1c, spClaimCell pk.fields m 3, spClaimCell pk.fields m 4,
        spFrame0, spFrame1, spClaimCell pk.fields m 5, spClaimCell pk.fields m 6,
        spClaimCell pk.fields m 7 + word (2 ^ 40) 0] := by
    simp [Tm.eval, nc, hc 3 (by norm_num), hc 4 (by norm_num), hc 5 (by norm_num), hc 6 (by norm_num),
      hc 7 (by norm_num)]
  rw [hm2, keccakInput_block hpl2 hod2 hco2 hsk2 (hmsg_block2 pk.fields m hrt0 hrt1 hd (le18_spR ρ))] at hin2
  rw [← Option.some.inj hin2] at hout2
  rw [hsw2] at hw2
  have e1 := hw2.1 hw02
  rw [hout2, firstOutputCell_one (by simp [hX])] at e1
  exact ⟨by simpa [Tm.eval] using e00, by simpa [Tm.eval] using e01, by simpa [Tm.eval] using e1⟩

/-! ## The digest's cells from the windows -/

theorem cellNat_word_mul {B k : ℕ} (hk : k ≤ 56) (hB : B < 256) :
    cellNat (word B 0 * word (2 ^ k) 0) = 2 ^ k * B := by
  rw [spWord_mul_two_pow (by omega) (by
    calc B < 2 ^ 8 := hB
      _ ≤ 2 ^ (64 - k) := Nat.pow_le_pow_right (by norm_num) (by omega)),
    spCellNat_word (by
      calc B * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hB (by positivity)
        _ = 2 ^ (8 + k) := (pow_add _ _ _).symm
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num), Nat.mul_comm]
  simp

/-- The index's bytes: the layers', then the top window's. -/
def spKb (B0 B1 B2 h : ℕ) (l : ℕ) : ℕ := [B0, B1, B2, h].getD l 0

/-- **The third cell's low seven bytes**: the windows' sum and the index's bytes. -/
theorem spD1_cellNat {S : ℕ} {B0 B1 B2 : ℕ} (hS : cellNat ((spAccBefore 2 spTopStep).eval ρ) = S)
    (hb0 : ρ (.b 0) = word B0 0) (hb1 : ρ (.b 1) = word B1 0) (hb2 : ρ (.b 2) = word B2 0)
    (hB0 : B0 < 256) (hB1 : B1 < 256) (hB2 : B2 < 256) (hh : spTopH ρ < 256)
    (hacc : ρ (.acc 2 spTopStep) = (spAddC spTopAcc (spTopH ρ * 2 ^ 24)).eval ρ)
    {u : ℕ} (hu : u < 256) (hun : ρ .unused = word u 0) (hj : IsInK (ρ (.junk 1)))
    (hd1 : ρ .d1 = ρ (.acc 2 spTopStep) + ρ .unused * word (2 ^ 56) 0 + ρ (.junk 1) * (yShl 0).eval ρ) :
    cellNat (ρ .d1) % 2 ^ 56 = (S ^^^ spIdxN (spKb B0 B1 B2 (spTopH ρ))) % 2 ^ 56 := by
  have hy : (yShl 0).eval ρ = y := by rw [eval_yShl, pow_zero, y_eq]; rfl
  have hj' : ρ (.junk 1) = E.ofLimbs ((ρ (.junk 1)).limb 0) 0 := by
    conv_lhs => rw [eq_ofLimbs (ρ (.junk 1))]
    rw [show (ρ (.junk 1)).limb 1 = 0 from hj]
  have hjy : cellNat (ρ (.junk 1) * (yShl 0).eval ρ) = 2 ^ 64 * kToNat ((ρ (.junk 1)).limb 0) := by
    rw [hy, hj', ofLimbs_mul_y, cellNat, ofLimbs_limb0, ofLimbs_limb1]
    simp [kToNat_zero]
  have hacc' : cellNat (ρ (.acc 2 spTopStep)) =
      S ^^^ 2 ^ 48 * B0 ^^^ 2 ^ 40 * B1 ^^^ 2 ^ 32 * B2 ^^^ 2 ^ 24 * spTopH ρ := by
    rw [hacc, eval_spAddC (fun w h => by simp [spTopAcc] at h)]
    simp only [spTopAcc, Tm.eval, nc, hb0, hb1, hb2, spCellNat_add]
    rw [hS, cellNat_word_mul (by norm_num) hB0, cellNat_word_mul (by norm_num) hB1,
      cellNat_word_mul (by norm_num) hB2, cellNat_spWordN (by omega), Nat.mul_comm (spTopH ρ)]
  have e1 : 2 ^ 56 * u % 2 ^ 56 = 0 := by simp
  have e2 : 2 ^ 64 * kToNat ((ρ (.junk 1)).limb 0) % 2 ^ 56 = 0 := by
    rw [show (2 : ℕ) ^ 64 = 2 ^ 56 * 2 ^ 8 from rfl, Nat.mul_assoc]; simp
  rw [hd1, spCellNat_add, spCellNat_add, hacc', hun, cellNat_word_mul (by norm_num) hu, hjy,
    Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, e1, e2, Nat.xor_zero, Nat.xor_zero]
  refine congrArg (· % 2 ^ 56) ?_
  simp only [spIdxN, spKb, List.getD_cons_zero, List.getD_cons_succ, Nat.xor_assoc]

/-- **`verify_lean_sphincs`'s message digest**: with the claim's cells a key's and a message's,
`H_msg` of the key, the randomizer the check reads (`spR`) and the message has the FORS windows'
arms as its FORS leaves, and as its index the layers' bytes below the top window's low two bits. -/
theorem spDigest_sound (hfree : rd.free = false) (hbb : ByteBits rd.read (ρ .bb))
    (hpro : Cmd.SatList rd ρ spPrologue) (htrees : ∀ ch < spTrees, Cmd.SatList rd ρ (spForsTree ch))
    (htop : Cmd.SatList rd ρ spTop) (hdig : Cmd.SatList rd ρ spDigest) (hR : SpRangeOK ρ)
    (hb : ∀ l < 3, ∃ B < 256, ρ (.b l) = word B 0) {pk : Sphincs.PublicKey} {m : HashSig.Message}
    (hcan : spCs ρ = Node.LeanSphincsClaim.cells (pk, m)) :
    (∀ ch : Sphincs.ForsTreeIndex,
      Sphincs.digestForsLeaves (Id.run (Sphincs.Verification.messageDigest (m := Id) keccakF1600 pk.fields
        (spR ρ) m)) ch = Sphincs.forsLeafOfNat (spForsLeaf ρ ch)) ∧
    (Sphincs.digestIndex (Id.run (Sphincs.Verification.messageDigest (m := Id) keccakF1600 pk.fields
        (spR ρ) m))).val =
      ((spTopH ρ % 4) * 2 ^ 16 + cellNat (ρ (.b 2)) * 2 ^ 8 + cellNat (ρ (.b 1))) * 2 ^ 8 +
        cellNat (ρ (.b 0)) := by
  obtain ⟨B0, hB0, hb0⟩ := hb 0 (by norm_num)
  obtain ⟨B1, hB1, hb1⟩ := hb 1 (by norm_num)
  obtain ⟨B2, hB2, hb2⟩ := hb 2 (by norm_num)
  obtain ⟨hk, hok⟩ := spAccOk_trees htrees
  obtain ⟨hh, -, harm⟩ := spTop_arm htop
  obtain ⟨-, -, -, hacc, -⟩ := harm
  obtain ⟨u, hu, hgu⟩ := hR.2
  obtain ⟨-, hun, hinK, he0, he1, he2, -⟩ := hdig
  change LoadHolds rd (ρ .bb * ρ (.junk 0)) 0 (ρ .unused) at hun
  rw [hgu] at hun
  have hun' := byte_load hbb hu hun
  obtain ⟨d00, d01, d1⟩ := spHmsg_rows hfree hbb hpro hR hcan
  have c0 : cellNat (ρ (.d0 0)) = spAcc (spKf ρ) 0 := by
    rw [show ρ (.d0 0) = (spAccBefore 0 spTopStep).eval ρ from he0, spAccBefore_top hok hk (by norm_num)]
  have c1 : cellNat (ρ (.d0 1)) = spAcc (spKf ρ) 1 := by
    rw [show ρ (.d0 1) = (spAccBefore 1 spTopStep).eval ρ from he1, spAccBefore_top hok hk (by norm_num)]
  have c2 := spD1_cellNat (spAccBefore_top hok hk (q := 2) (by norm_num)) hb0 hb1 hb2 hB0 hB1 hB2 hh hacc hu
    hun' hinK.1 he2
  have hkb : ∀ l < 4, spKb B0 B1 B2 (spTopH ρ) l < 256 := by
    intro l hl; interval_cases l <;> simpa [spKb]
  set kb := spKb B0 B1 B2 (spTopH ρ)
  have hD : Id.run (Sphincs.Verification.messageDigest (m := Id) keccakF1600 pk.fields (spR ρ) m) =
      spDigestOf (spDigestN (spKf ρ) kb) := by
    rw [spMessageDigest_halves, ← d00, ← d01, ← d1, c0, c1, c2]
    rfl
  have hT := spDigestN_eq (spKf ρ) kb hkb
  have a0 := spAcc_lt (spKf ρ) 0
  have a1 := spAcc_lt (spKf ρ) 1
  have a2 := spAcc_two_lt (spKf ρ)
  have hk0 := hkb 0 (by norm_num)
  have hk1 := hkb 1 (by norm_num)
  have hk2 := hkb 2 (by norm_num)
  have hk3 := hkb 3 (by norm_num)
  have hlt : spDigestN (spKf ρ) kb < 2 ^ (8 * Sphincs.digestByteCount) := by
    rw [hT, show 8 * Sphincs.digestByteCount = 312 from rfl]
    omega
  rw [hD]
  refine ⟨fun ch => Fin.ext ?_, ?_⟩
  · rw [spDigestForsLeaves_val hlt, hT, spForsLeafN_of_acc (spKf ρ) hk _ ch.isLt]
    have h0 := hk ch ch.isLt 0 (by norm_num)
    have h1 := hk ch ch.isLt 1 (by norm_num)
    simp only [spKf, Nat.add_zero] at h0 h1 ⊢
    have hL : spForsLeaf ρ ch < 2 ^ Sphincs.forsTreeHeight := by
      simp only [spForsLeaf, Sphincs.forsTreeHeight]; omega
    show _ = spForsLeaf ρ ch % 2 ^ Sphincs.forsTreeHeight
    rw [Nat.mod_eq_of_lt hL]
    rfl
  · rw [spDigestIndex_val hlt, hT]
    obtain ⟨e35, e36, e37, e38⟩ := spByte_of_acc (spKf ρ) kb hkb
    rw [e35, e36, e37, e38]
    simp [kb, spKb, hb0, hb1, hb2, spCellNat_word (by omega : B0 < 2 ^ 64) (by norm_num : (0 : ℕ) < 2 ^ 64),
      spCellNat_word (by omega : B1 < 2 ^ 64) (by norm_num : (0 : ℕ) < 2 ^ 64),
      spCellNat_word (by omega : B2 < 2 ^ 64) (by norm_num : (0 : ℕ) < 2 ^ 64)]

end
end LeanVM.Guest.B1.Sig
