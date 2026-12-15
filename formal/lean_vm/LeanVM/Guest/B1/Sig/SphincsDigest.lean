/-
  LeanVM.Guest.B1.Sig.SphincsDigest

  `verify_lean_sphincs`'s claim and `H_msg`: the hinted words are `root ‖ P ‖ M`, the check writes
  them at the pointer, and its digest row hashes `R ‖ P ‖ root ‖ M'`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.KBlock
import LeanVM.Guest.Value.Tower
import LeanVM.Facts.Lanes
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The claim and `H_msg`

The check's hint `h` has thirteen words (`claim_cells`): `P`'s five 32-bit words `h[0..5]`, the
root's last four bytes `h[5]`, its limbs `h[6]` and `h[7]`, the message's five limbs `h[8..13]`.
They are in `K` (`spInK`) and the 32-bit ones, with `R`'s last four bytes `rnd[1]`, are below
`2^32` (`spRangeRows`, `rangeRow_sat`): `spHint` reads their numbers (`sp_hint`).

* The five words at `signer` are the cells of `root ‖ P ‖ M` (`sp_claim_sound`), the claim of the
  key `P ‖ root` and the message the hint spells (`spPk`, `spMsg`).
* `H_msg`'s row (`spDigCmd`) reads `R[0..16]`, the cells `dg[1..8]` the hint builds, the frame's
  cell and `CLOSE`; its two output cells are Keccak-256 of `R ‖ P ‖ root ‖ M'` (`sp_digest_row`),
  so with the windows' index and FORS leaves (`SpDigestBits.spMdOf`) they are the message digest
  of the claim (`sp_messageDigest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The hint's numbers -/

/-- The number a word of `K` holds. -/
def wnum (x : E) : ℕ := kToNat (x.limb 0)

theorem wnum_lt (x : E) : wnum x < 2 ^ 64 := kToNat_lt _

/-- **A word of `K` is its number's**. -/
theorem word_wnum {x : E} (h : IsInK x) : x = word (wnum x) 0 := by
  conv_lhs => rw [eq_ofK_limb h]
  show ofK (x.limb 0) = ofK (K.ofBits (kToNat (x.limb 0)))
  rw [ofBits_kToNat]

theorem wnum_word {n : ℕ} (h : n < 2 ^ 64) : wnum (word n 0) = n := by
  simp only [wnum, word, ofLimbs_limb0, kToNat_ofBits, Nat.mod_eq_of_lt h]

/-- **The hint's numbers** (`h[i]`'s). -/
def spHint (ρ : SphName → E) : Hint where
  p i := wnum (ρ (.h i))
  rt := wnum (ρ (.h 5))
  l0 := wnum (ρ (.h 6))
  l1 := wnum (ρ (.h 7))
  m i := wnum (ρ (.h (8 + i)))

/-- The prologue's parts the hint's meaning reads. -/
theorem sp_prologue (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ spInK ∧ Cmd.SatList rd ρ spRangeRows ∧ Cmd.SatList rd ρ spStores ∧
      Cmd.Sat rd ρ spDigCmd := by
  simp only [sphincsRef, spPrologue, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hin, hrr⟩, -⟩, hst⟩, hdig⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs
  exact ⟨hin, hrr, hst, hdig⟩

/-- **The hinted words `h[6..13]` are in `K`** (`h[0..6]` and `rnd[1]` are the range rows'). -/
theorem spInK_facts (h : Cmd.SatList rd ρ spInK) : ∀ k, 6 ≤ k → k < 13 → IsInK (ρ (.h k)) := by
  simp only [spInK, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨⟨⟨h6, h12⟩, -⟩, -⟩ := h
  intro k hk6 hk
  by_cases hk12 : k = 12
  · subst hk12
    exact h12.1
  · obtain ⟨a, b⟩ := h6 (k / 2) (by omega) (by omega)
    rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with e | e
    · rw [e]; exact a
    · rw [e]; exact b

theorem sph_yW_eq : yW = y := rfl

/-- **The first range row's reads**: the second cells of its slots `(h[0], h[1])` and `(h[1], h[2])`
are numbers below `2^32` in `K`, cell `2`'s high limb is below `2^16` and cell `5`'s low `16` bits
are zero. -/
theorem spRangeRow0_facts (h : spRangeRow0.Sat rd ρ) :
    SlotTail (ρ (.h 1)) ∧ SlotTail (ρ (.h 2)) ∧ (ρ (.h 1)).limb 2 = 0 ∧ (ρ (.h 2)).limb 2 = 0 ∧
      ((y * ρ (.edge 3)).limb 1).lane >>> 16 = 0 ∧
      ((word (2 ^ 16) 0 * ρ (.edge 1)).limb 0).lane &&& 0xFFFF = 0 := by
  have h' := h.2.2
  have e := (valRow_iff (thFlags_val 0) (c0 := 0) (t := 0) (a := y * ρ (.edge 3))
    (n1 := word (2 ^ 16) 0 * ρ (.edge 1)) (n2 := 0) (n3 := 0) (n4 := 0) (s0 := ρ (.h 0))
    (s1 := ρ (.h 1)) (u0 := ρ (.h 1)) (u1 := ρ (.h 2))
    (outs := [ρ (.spare 0 0), ρ (.spare 0 1)])).mp (by
    convert h' using 3 <;> simp [valWords, zeroRun, Tm.eval, sph_yW_eq, word_zero, sv])
  obtain ⟨ht, ⟨h2, h5, hs, hu⟩, -⟩ := e
  exact ⟨hs, hu, ht 14, ht 16, h2, h5⟩

/-- **A `range_row`'s two value slots**: the second cells are numbers below `2^32` in `K`, and
cell `2`'s high limb is below `2^16`. -/
theorem spRangeRow_facts {a0 a1 b0 b1 c2 : Tm SphName} {outs : List (Tm SphName)}
    (h : (rangeRow a0 a1 b0 b1 c2 outs).Sat rd ρ) :
    SlotTail (a1.eval ρ) ∧ SlotTail (b1.eval ρ) ∧ (a1.eval ρ).limb 2 = 0 ∧ (b1.eval ρ).limb 2 = 0 ∧
      ((c2.eval ρ).limb 1).lane >>> 16 = 0 := by
  obtain ⟨t1, t2, s, z1, z2, -⟩ := rangeRow_sat h
  exact ⟨t1, t2, z1, z2, s⟩

theorem wnum_lt32 {x : E} (hx : SlotTail x) (h2 : x.limb 2 = 0) : wnum x < 2 ^ 32 := by
  obtain ⟨n, hn, e⟩ := slotTail_word hx h2
  rw [e, wnum_word (by omega)]
  exact hn

theorem wnum_word32 {x : E} (hx : SlotTail x) (h2 : x.limb 2 = 0) : x = word (wnum x) 0 ∧ wnum x < 2 ^ 32 := by
  obtain ⟨n, hn, e⟩ := slotTail_word hx h2
  rw [e, wnum_word (by omega)]
  exact ⟨rfl, hn⟩

/-- **The range rows**: `h[0..6]`, `rnd[1]` and `junk[0]` are words of numbers below `2^32`. -/
theorem spRangeRows_facts (h : Cmd.SatList rd ρ spRangeRows) :
    (∀ k < 6, ρ (.h k) = word (wnum (ρ (.h k))) 0 ∧ wnum (ρ (.h k)) < 2 ^ 32) ∧
      (ρ (.rnd 1) = word (wnum (ρ (.rnd 1))) 0 ∧ wnum (ρ (.rnd 1)) < 2 ^ 32) ∧
      (ρ (.junk 0) = word (wnum (ρ (.junk 0))) 0 ∧ wnum (ρ (.junk 0)) < 2 ^ 32) := by
  simp only [spRangeRows, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨r0, r1, r2, r3⟩ := h
  obtain ⟨a0, b0, c0, d0, -⟩ := spRangeRow0_facts r0
  obtain ⟨a1, b1, c1, d1, -⟩ := spRangeRow_facts r1
  obtain ⟨a2, b2, c2, d2, -⟩ := spRangeRow_facts r2
  obtain ⟨a3, b3, c3, d3, -⟩ := spRangeRow_facts r3
  simp only [Tm.eval] at a1 b1 c1 d1 a2 b2 c2 d2 a3 b3 c3 d3
  refine ⟨fun k hk => ?_, wnum_word32 a3 c3, wnum_word32 b3 d3⟩
  interval_cases k
  exacts [wnum_word32 b2 d2, wnum_word32 a0 c0, wnum_word32 b0 d0, wnum_word32 a1 c1,
    wnum_word32 b1 d1, wnum_word32 a2 c2]

/-- **The hint's numbers**: in range, and the hinted words are theirs, as is `R`'s last four
bytes' word. -/
theorem sp_hint (hs : Cmd.SatList rd ρ sphincsRef) :
    (spHint ρ).Ok ∧ (spHint ρ).Words (fun k => ρ (.h k)) (ρ (.rnd 1)) (wnum (ρ (.rnd 1))) ∧
      wnum (ρ (.rnd 1)) < 2 ^ 32 := by
  obtain ⟨hin, hrr, -, -⟩ := sp_prologue hs
  have hk := spInK_facts hin
  obtain ⟨h32, ⟨hr1, hr32⟩, -⟩ := spRangeRows_facts hrr
  have wd : ∀ k < 13, ρ (.h k) = word (wnum (ρ (.h k))) 0 := fun k hk' => by
    by_cases h6 : k < 6
    · exact (h32 k h6).1
    · exact word_wnum (hk k (by omega) hk')
  refine ⟨⟨fun i hi => (h32 i (by omega)).2, (h32 5 (by omega)).2, wnum_lt _, wnum_lt _,
    fun i _ => wnum_lt _⟩, ⟨fun i hi => wd i (by omega), wd 5 (by omega), wd 6 (by omega),
      wd 7 (by omega), fun i hi => wd (8 + i) (by omega), hr1⟩, hr32⟩

/-! ## The claim -/

/-- **A cell's bytes read back**: `Prover.cellOfBytes` of a cell's bytes and more is the cell, its
top limb zero. -/
theorem sph_cellOfBytes_cellBytes {c : E} (h : c.limb 2 = 0) (rest : List UInt8) :
    Prover.cellOfBytes (cellBytes c ++ rest) = c := by
  have e : cellBytes c ++ rest =
      wordBytes (c.limb 0).lane ++ (wordBytes (c.limb 1).lane ++ rest) := by
    simp [cellBytes, K.toBytes, List.append_assoc]
  rw [Prover.cellOfBytes, e, littleEndianLane_eq_drop _ 1, Nat.mul_one,
    List.drop_left' (by simp [wordBytes_eq]), littleEndianLane_wordBytes_append,
    littleEndianLane_wordBytes_append]
  conv_rhs => rw [eq_ofLimbs_of_limb2 h]

/-- **Cells read back from their bytes**. -/
theorem sph_cellsOfBytes_cellsBytes : ∀ cs : List E, (∀ c ∈ cs, c.limb 2 = 0) →
    Prover.cellsOfBytes (cellsBytes cs) = cs
  | [], _ => rfl
  | c :: cs, h => by
    have ih := sph_cellsOfBytes_cellsBytes cs fun c hc => h c (List.mem_cons_of_mem _ hc)
    have hc16 : (cellBytes c).length = 16 := by simp [cellBytes, K.toBytes, wordBytes_eq]
    have hl : (cellBytes c ++ cellsBytes cs).length / 16 = cs.length + 1 := by
      simp only [List.length_append, hc16, length_cellsBytes]
      omega
    have hb : ∀ i, (cellBytes c ++ cellsBytes cs).drop (16 * (i + 1)) = (cellsBytes cs).drop (16 * i) :=
      fun i => by
        rw [show 16 * (i + 1) = 16 + 16 * i by omega, ← List.drop_drop, List.drop_left' hc16]
    rw [cellsBytes_cons, Prover.cellsOfBytes, hl, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ (· :: ·) ?_ ?_
    · simpa using sph_cellOfBytes_cellBytes (h c List.mem_cons_self) (cellsBytes cs)
    · rw [Prover.cellsOfBytes, show (cellsBytes cs).length / 16 = cs.length by simp] at ih
      refine Eq.trans ?_ ih
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, hb]

/-- **The key the hint spells**: `P ‖ root`. -/
def spPk (h : Hint) : Sphincs.PublicKey := Sphincs.PublicKey.ofBytes (h.pBytes ++ h.rootBytes)

/-- **The message the hint spells**. -/
def spMsg (h : Hint) : HashSig.Message := ⟨Vector.ofFn fun i => h.msgBytes.getD i 0⟩

theorem sph_length_pBytes (h : Hint) : h.pBytes.length = 20 := by simp [Hint.pBytes]

theorem sph_length_rootBytes (h : Hint) : h.rootBytes.length = 20 := by simp [Hint.rootBytes]

theorem sph_length_msgBytes (h : Hint) : h.msgBytes.length = 40 := by simp [Hint.msgBytes]

theorem spPk_bytes (h : Hint) : (spPk h).bytes.toList = h.pBytes ++ h.rootBytes := by
  have hl : (h.pBytes ++ h.rootBytes).length = 40 := by simp [sph_length_pBytes, sph_length_rootBytes]
  apply List.ext_getElem (by simp [spPk, Sphincs.PublicKey.ofBytes, hl])
  intro i h1 h2
  simp [spPk, Sphincs.PublicKey.ofBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem spMsg_bytes (h : Hint) : (spMsg h).bytes.toList = h.msgBytes := by
  apply List.ext_getElem (by simp [spMsg, sph_length_msgBytes])
  intro i h1 h2
  simp [spMsg, List.getD_eq_getElem?_getD, h2]

/-- **The claim of the hinted key and message** is `root ‖ P ‖ M`. -/
theorem spClaim_bytes (h : Hint) :
    Node.LeanSphincsClaim.bytes (spPk h, spMsg h) = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
  unfold Node.LeanSphincsClaim.bytes Node.claimBytes
  simp only [spPk_bytes, spMsg_bytes, List.drop_left' (sph_length_pBytes h), List.take_left' (sph_length_pBytes h)]

/-- **The claim's cells** are the hint's (`Hint.claimCells`). -/
theorem spClaim_cells {h : Hint} (ho : h.Ok) :
    Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (spPk h, spMsg h)) = h.claimCells := by
  rw [spClaim_bytes, ← Hint.claimCells_bytes ho]
  exact sph_cellsOfBytes_cellsBytes _ fun c hc => by
    simp only [Hint.claimCells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem spRawTms_eval (i : ℕ) (hi : i < 5) :
    (spRawTms.getD i (kn 0)).eval ρ = (gsig (fun k => ρ (.h k)) (ρ (.rnd 1))).getD i 0 := by
  interval_cases i <;> rfl

/-- **The five words at the pointer are the claim of the hinted key and message.** -/
theorem sp_claim_sound (hs : Cmd.SatList rd ρ sphincsRef) :
    ClaimCellsAt rd (ρ .signer) (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes
      (spPk (spHint ρ), spMsg (spHint ρ)))) := by
  obtain ⟨-, -, hst, -⟩ := sp_prologue hs
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  simp only [spStores, Cmd.satList_unroll] at hst
  rw [spClaim_cells ho, ← hw.gsig_eq ho]
  intro i hi
  have h := hst i (Nat.zero_le _) hi
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  rw [← spRawTms_eval i hi]
  exact h

/-! ## `H_msg`'s row -/

/-- **A fresh even row's output** (`two`): the permutation of its nine message cells' bytes, its
capacity and slots zero. -/
theorem spFreshRow {cells : List E} (hlen : cells.length = 9) {o0 o1 : E}
    (h : KeccakHolds (.mk { two := true } rfl) (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) [o0, o1]) :
    KeccakWrites (.mk { two := true } rfl) (keccakF1600 (xorRate zeroState (cellsBytes cells)))
      [o0, o1] := by
  have hv : (KeccakFlags.mk { two := true } rfl).val = false := rfl
  have hw := ((keccakHolds_noVal hv).mp h).2.2
  have hI : ∀ c : Fin 13, cells13 (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) c =
      cellsOfState zeroState false c + if c.val < 9 then cells.getD c 0 else 0 := by
    intro c
    rw [show cellsOfState zeroState false c = 0 from cellsOfState_zero false c, zero_add]
    by_cases hc : c.val < 9
    · rw [ite_eq_left hc]
      simp only [cells13, List.append_assoc]
      rw [List.getD_append _ _ _ _ (by omega)]
    · rw [ite_eq_right hc]
      simp only [cells13, List.append_assoc]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have : c.val - cells.length < 4 := by omega
      interval_cases hk : c.val - cells.length <;> rfl
  have e := stateOfCells_xor (odd := false) hI
  have hw' : KeccakWrites (.mk { two := true } rfl)
      (keccakF1600 (stateOfCells (cells13 (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0])) false)) [o0, o1] := hw
  rw [e] at hw'
  exact hw'

/-- **`H_msg`'s output**: the two cells of a fresh `two` row over cells whose bytes begin the padded
block of `data` are Keccak-256 of `data`. -/
theorem sp_digest_row {cells : List E} (hlen : cells.length = 9) {o0 o1 : E} {data : List UInt8}
    (hd : data.length < 136) (hblk : (cellsBytes cells).take 136 = padBlock data)
    (h : KeccakHolds (.mk { two := true } rfl) (cells ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) [o0, o1]) :
    (o0, o1) = digestHalves (keccak256 data) := by
  have hw := spFreshRow hlen h
  rw [keccak256_one _ hd, ← hblk, show (136 : ℕ) = rate from rfl, xorRate_take]
  exact Prod.ext (hw.first rfl rfl) (hw.second rfl rfl)

/-! ## The digest's cells -/

/-- The frame's first four bytes, as the number whose `x^32` multiple the guest's constant is. -/
abbrev spFrameF : ℕ := spFrame0 / 2 ^ 32

theorem spFrame0_word : wordN spFrame0 = word (2 ^ 32 * spFrameF) 0 := by decide +kernel

/-- **The frame's bytes**: the first four, then the frame cell's sixteen. -/
theorem spFrame_bytes : leBytes spFrameF 4 ++ cellBytes (wordN spFrame) = Sphincs.messageFrame := by
  decide +kernel

/-- **The digest's padded block**: the cells `dg[0..9]` the hint builds, with `R`'s first sixteen
bytes `d0` and its last four's number `rn`, hold the padded block of `R ‖ P ‖ root ‖ M'`. -/
theorem sp_digest_block {h : Hint} (ho : h.Ok) {rn : ℕ} (hrn : rn < 2 ^ 32) (d0 : E) :
    (cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0]).take 136 =
    padBlock (Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes) := by
  have e8 := digestCells_bytes ho d0 (wordN spFrame) hrn (f := spFrameF) (T := 1) (by decide +kernel)
    (by norm_num)
  have hc : [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1] ++ [word (2 ^ 63) 0] := rfl
  have hD : Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes =
      cellBytes d0 ++ (leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ leBytes spFrameF 4 ++
        cellBytes (wordN spFrame) ++ h.msgBytes) := by
    simp only [Sphincs.messageDigestInput, ← spFrame_bytes, List.append_assoc]
  have htail : leBytes 1 8 ++ cellBytes (word (2 ^ 63) 0) =
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have hl : (Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes
      h.msgBytes).length = 120 := by
    rw [hD]
    simp [sph_length_pBytes, sph_length_rootBytes, sph_length_msgBytes, cellBytes, K.toBytes, wordBytes_eq]
  have hfull : cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes ++
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by
    rw [hc, cellsBytes_append, e8, hD, ← htail]
    simp [cellsBytes, List.append_assoc]
  rw [hfull]
  generalize Sphincs.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes = Dt
    at hl ⊢
  have hr : rate = 136 := rfl
  have hlenL : ((Dt ++
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0]).take 136).length = 136 := by
    simp [hl]
  have hlenR := length_padBlock Dt (by omega)
  refine ext_getD (hlenL.trans (hr ▸ hlenR).symm) fun j hj => ?_
  have hj' : j < 136 := hlenL ▸ hj
  have htl : ∀ k < 16, ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] : List UInt8).getD k 0 =
      if k = 0 then 1 else if k = 15 then 128 else 0 := by decide
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj',
    ← List.getD_eq_getElem?_getD, padBlock_getD _ (by omega) hj']
  by_cases h120 : j < 120
  · rw [getD_append_left' (show j < Dt.length by omega), ite_eq_left (show j < Dt.length by omega)]
  · rw [getD_append_right' (by omega), hl, htl (j - 120) (by omega), ite_eq_right (show ¬ j < 120 by omega)]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **The digest row's reads**: the words `H_msg`'s row reads are the guest's sums over the hint. -/
theorem spDig_ins (ρ : SphName → E) :
    ([ρ (.rnd 0), (spDg1.eval ρ), spDg2.eval ρ, spDg3.eval ρ, (cn spFrame : Tm SphName).eval ρ, spDg5.eval ρ,
        spDg6.eval ρ, spDg7.eval ρ, (kClose : Tm SphName).eval ρ] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0]) =
    [ρ (.rnd 0), gdg1 (fun k => ρ (.h k)) (ρ (.rnd 1)), gdg2 (fun k => ρ (.h k)),
      gdg3 (fun k => ρ (.h k)) (word (2 ^ 32 * spFrameF) 0), wordN spFrame, gdg5 (fun k => ρ (.h k)),
      gdg6 (fun k => ρ (.h k)), gdg7 (fun k => ρ (.h k)) (word 1 0), word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++
        [0, 0, 0, 0] := by
  rw [← spFrame0_word]
  simp only [spDg1, spDg2, spDg3, spDg5, spDg6, spDg7, gdg1, gdg2, gdg3, gdg5, gdg6, gdg7, gq, spQ, spH, sv, Tm.eval]
  simp only [sph_yW_eq, show (word 1 0 : E) = 1 from rfl, mul_one]

/-- **`H_msg`'s digest**: with the claim the hint spells and `R` the signature's, the message digest
reads the index and the FORS leaves `(index, indices)` that the digest cells `d` spell. -/
theorem sp_messageDigest (hs : Cmd.SatList rd ρ sphincsRef) {index : ℕ} {indices : List ℕ}
    (hmd : spMdOf (cellBytes (ρ (.d 0)) ++ cellBytes (ρ (.d 1))) = (index, indices)) :
    Id.run (Sphincs.messageDigest (m := Id) keccakF1600 (spRandBytes ρ) (spHint ρ).pBytes
      (spHint ρ).rootBytes (spHint ρ).msgBytes) = (index, indices) := by
  obtain ⟨-, -, -, hdig⟩ := sp_prologue hs
  obtain ⟨ho, hw, hrn⟩ := sp_hint hs
  have hg := hw.gdg_eq ho hrn (f := spFrameF) (T := 1)
  have hk : KeccakHolds (.mk { two := true } rfl)
      ([ρ (.rnd 0), cellOf (wnum (ρ (.rnd 1)) + 2 ^ 32 * (spHint ρ).p 0) ((spHint ρ).p 1 + 2 ^ 32 * (spHint ρ).p 2),
        cellOf ((spHint ρ).p 3 + 2 ^ 32 * (spHint ρ).p 4) (spHint ρ).l0,
        cellOf (spHint ρ).l1 ((spHint ρ).rt + 2 ^ 32 * spFrameF), wordN spFrame,
        cellOf ((spHint ρ).m 0) ((spHint ρ).m 1), cellOf ((spHint ρ).m 2) ((spHint ρ).m 3),
        cellOf ((spHint ρ).m 4) 1, word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++ [0, 0, 0, 0])
      [ρ (.d 0), ρ (.d 1)] := by
    have h := hdig.2.2
    have e1 : List.map (Tm.eval ρ) ([sv (SphName.rnd 0), spDg1, spDg2, spDg3, cn spFrame, spDg5, spDg6, spDg7,
        kClose] ++ zeroRun ++ [kn 0, kn 0, kn 0, kn 0]) =
        [ρ (.rnd 0), gdg1 (fun k => ρ (.h k)) (ρ (.rnd 1)), gdg2 (fun k => ρ (.h k)),
          gdg3 (fun k => ρ (.h k)) (word (2 ^ 32 * spFrameF) 0), wordN spFrame, gdg5 (fun k => ρ (.h k)),
          gdg6 (fun k => ρ (.h k)), gdg7 (fun k => ρ (.h k)) (word 1 0), word (2 ^ 63) 0] ++ [0, 0, 0, 0] ++
            [0, 0, 0, 0] := by
      rw [← spDig_ins ρ]
      rfl
    rw [e1, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2] at h
    exact h
  have hR : spRandBytes ρ = cellBytes (ρ (.rnd 0)) ++ leBytes (wnum (ρ (.rnd 1))) 4 := by
    unfold spRandBytes
    conv_lhs => rw [hw.r]
    congr 1
    show (K.toBytes (K.ofBits (wnum (ρ (.rnd 1))))).take 4 = _
    rw [toBytes_ofBits (by omega), ← leBytes_append _ 4 4, List.take_left' (by simp)]
  have hlen : (Sphincs.messageDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes (wnum (ρ (.rnd 1))) 4)
      (spHint ρ).pBytes (spHint ρ).rootBytes (spHint ρ).msgBytes).length < 136 := by
    simp [Sphincs.messageDigestInput, sph_length_pBytes, sph_length_rootBytes, sph_length_msgBytes, cellBytes, K.toBytes,
      wordBytes_eq, Sphincs.messageFrame, Sphincs.contextString]
  have hrow := sp_digest_row (by rfl) hlen (sp_digest_block ho hrn (ρ (.rnd 0))) hk
  rw [messageDigest_eq, hR]
  show spMdOf (digestBytes (keccak256 _)) = _
  rw [digestBytes_eq, ← (Prod.ext_iff.mp hrow).1, ← (Prod.ext_iff.mp hrow).2]
  exact hmd

/-! ## The root -/

theorem spDg2_eval (ρ : SphName → E) : spDg2.eval ρ = gdg2 (fun k => ρ (.h k)) := by
  simp only [spDg2, gdg2, gq, spQ, spH, sv, Tm.eval, sph_yW_eq]

theorem spDg3_eval (ρ : SphName → E) :
    spDg3.eval ρ = gdg3 (fun k => ρ (.h k)) (word (2 ^ 32 * spFrameF) 0) := by
  rw [← spFrame0_word]
  simp only [spDg3, gdg3, spH, sv, Tm.eval, sph_yW_eq]

/-- **The root the digest input's cells hold**: the top node's placed write at byte `8` of the cells
`dg[2]`, `dg[3]` reads the root bytes the hint spells. -/
theorem sp_root_cells (hs : Cmd.SatList rd ρ sphincsRef) :
    placedBytes (4 : Fin 8) [spDg2.eval ρ, spDg3.eval ρ] = (spHint ρ).rootBytes := by
  obtain ⟨ho, hw, hrn⟩ := sp_hint hs
  obtain ⟨-, g2, g3, -⟩ := hw.gdg_eq ho hrn (f := spFrameF) (T := 1)
  rw [spDg2_eval, spDg3_eval, g2, g3, placedBytes_cellBytes]
  have e1 : (spHint ρ).p 3 + 2 ^ 32 * (spHint ρ).p 4 < 2 ^ 64 := by
    have := ho.p 3 (by decide); have := ho.p 4 (by decide); omega
  have e2 : (spHint ρ).rt + 2 ^ 32 * spFrameF < 2 ^ 64 := by
    have := ho.rt; simp only [spFrameF, spFrame0]; omega
  simp only [cellsBytes_cons, cellsBytes_nil, cellBytes_cellOf e1 ho.l0, cellBytes_cellOf ho.l1 e2,
    leBytes_pack32 ho.rt, Hint.rootBytes, List.append_nil]
  rw [show 2 * ((4 : Fin 8) : ℕ) = 8 from rfl, List.append_assoc, List.drop_left' (by simp),
    show keccakValueBytes = 20 from rfl,
    show ∀ a b c d : List UInt8, a ++ (b ++ (c ++ d)) = (a ++ b ++ c) ++ d from fun a b c d => by
      simp only [List.append_assoc]]
  exact List.take_left' (by simp)

end
end LeanVM.Guest.B1.Sig
