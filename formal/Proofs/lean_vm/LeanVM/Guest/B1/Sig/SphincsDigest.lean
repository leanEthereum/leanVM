/-
  LeanVM.Guest.B1.Sig.SphincsDigest

  `verify_lean_sphincs`'s claim and `H_msg`: the hinted words are `root ‖ P ‖ M`, the check writes
  them at the pointer, and its digest row hashes `R ‖ P ‖ root ‖ M'`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.SpIndex
public import LeanVM.Guest.B1.Sig.SpPaths
public import LeanVM.Guest.B1.Sig.DigestRow
public import LeanVM.Guest.Value.KeccakChain
public import LeanVM.Guest.B1.Sig.KBlock
import LeanVM.Core.Value.Tower
import LeanVM.Facts.Lanes
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The claim and `H_msg`

The check's hint `h` has thirteen words (`claim_cells`): `P`'s five 32-bit words `h[0..5]`, the
root's last four bytes `h[5]`, its limbs `h[6]` and `h[7]`, the message's five limbs `h[8..13]`.
They are in `K` (`spInK`). The range rows bound `P`'s words, `R`'s last four bytes `rnd[1]`, the
digest's bytes 27 to 30 and the counters below `2^32` (`sp_range_words`); the root's last four bytes are
below `2^32` since the top node writes the root's word (`spRoot`, `root_tail`). `spHint` reads their
numbers (`sp_hint`), and the root's word is the root (`spRoot_eq`).

* The five words at `signer` are the cells of `root ‖ P ‖ M` (`sp_claim_sound`), the claim of the
  key `P ‖ root` and the message the hint spells (`spPk`, `spMsg`).
* `H_msg`'s row (`spDigCmd`) reads `R[0..16]`, the cells `dg[1..8]` the hint builds, the frame's
  cell and `CLOSE`; its two output cells are Keccak-256 of `R ‖ P ‖ root ‖ M'` (`sp_digest_row`),
  so with the windows' index and FORS leaves (`SpDigestBits.spMdOf`) they are the message digest
  of the claim (`sp_messageDigest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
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
  have h := (sp_ref_parts hs).1
  simp only [spPrologue, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hin, hrr⟩, -⟩, hst⟩, hdig⟩, -⟩, -⟩ := h
  exact ⟨hin, hrr, hst, hdig⟩

/-- **The hinted words are in `K`**: the claim's, `R`'s last bytes, the digest's bytes 27 to 30 and the
counters. -/
theorem spInK_facts (h : Cmd.SatList rd ρ spInK) :
    (∀ k < 13, IsInK (ρ (.h k))) ∧ IsInK (ρ (.rnd 1)) ∧ IsInK (ρ (.junk 0)) ∧ ∀ l < 3, IsInK (ρ (.ctr l)) := by
  simp only [spInK, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨h6, ⟨h12, hr⟩, ⟨hj, h0⟩, h1, h2⟩ := h
  refine ⟨fun k hk => ?_, hr, hj, fun l hl => ?_⟩
  · by_cases hk12 : k = 12
    · subst hk12
      exact h12
    · obtain ⟨a, b⟩ := h6 (k / 2) (Nat.zero_le _) (by omega)
      rcases (by omega : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1) with e | e
      · rw [e]; exact a
      · rw [e]; exact b
  · interval_cases l
    exacts [h0, h1, h2]

/-- **The range rows' words** are of numbers below `2^32`: `P`'s five, `R`'s last bytes, the digest's bytes
27 to 30 and the counters. -/
theorem sp_range_words (hs : Cmd.SatList rd ρ sphincsRef) :
    (∀ k < 5, ∃ n < 2 ^ 32, ρ (.h k) = word n 0) ∧ (∃ n < 2 ^ 32, ρ (.rnd 1) = word n 0) ∧
      (∃ n < 2 ^ 32, ρ (.junk 0) = word n 0) ∧ ∀ l < 3, ∃ n < 2 ^ 32, ρ (.ctr l) = word n 0 := by
  obtain ⟨hin, hrr, -, -⟩ := sp_prologue hs
  obtain ⟨hh, hr, hj, hc⟩ := spInK_facts hin
  simp only [spRangeRows, Cmd.satList_cons, Cmd.satList_nil, and_true] at hrr
  have r0 := rangeRow_sat (by decide) hrr.1 (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hh 0 (by omega), hh 1 (by omega), hh 2 (by omega), hh 3 (by omega), hh 4 (by omega), hr⟩)
  have r1 := rangeRow_sat (by decide) hrr.2 (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hj, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega)⟩)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at r0 r1
  obtain ⟨p0, p1, p2, p3, p4, r⟩ := r0
  obtain ⟨j, c0, c1, c2⟩ := r1
  refine ⟨fun k hk => ?_, r, j, fun l hl => ?_⟩
  · interval_cases k
    exacts [p0, p1, p2, p3, p4]
  · interval_cases l
    exacts [c0, c1, c2]

theorem wnum_word32 {x : E} (h : ∃ n < 2 ^ 32, x = word n 0) : x = word (wnum x) 0 ∧ wnum x < 2 ^ 32 := by
  obtain ⟨n, hn, rfl⟩ := h
  rw [wnum_word (by omega)]
  exact ⟨rfl, hn⟩

theorem spRoot_groot (ρ : SphName → E) : spRoot.eval ρ = groot fun k => ρ (.h k) := rfl

/-- **The hint's numbers**: in range, and the hinted words are theirs, as is `R`'s last four
bytes' word. -/
theorem sp_hint (hs : Cmd.SatList rd ρ sphincsRef) :
    (spHint ρ).Ok ∧ (spHint ρ).Words (fun k => ρ (.h k)) (ρ (.rnd 1)) (wnum (ρ (.rnd 1))) ∧
      wnum (ρ (.rnd 1)) < 2 ^ 32 := by
  obtain ⟨hk, -⟩ := spInK_facts (sp_prologue hs).1
  obtain ⟨hp, hr, -⟩ := sp_range_words hs
  have hp := fun k hk => wnum_word32 (hp k hk)
  have hr := wnum_word32 hr
  -- the top node writes the root's word
  have hroot := spRoot_holds ((sp_layers_arms (sp_ref_parts hs).2.2.2.1).2 2 (by omega)).2
  rw [spRoot_groot] at hroot
  have h5 := wnum_word32 (root_tail (hk 5 (by omega)) (hk 6 (by omega)) (hk 7 (by omega)) hroot)
  have wd : ∀ k < 13, ρ (.h k) = word (wnum (ρ (.h k))) 0 := fun k hk' => word_wnum (hk k hk')
  exact ⟨⟨fun i hi => (hp i hi).2, h5.2, wnum_lt _, wnum_lt _, fun i _ => wnum_lt _⟩,
    ⟨fun i hi => wd i (by omega), wd 5 (by omega), wd 6 (by omega), wd 7 (by omega),
      fun i hi => wd (8 + i) (by omega), hr.1⟩, hr.2⟩

/-- **The root's word is the root** the hint spells. -/
theorem spRoot_eq (hs : Cmd.SatList rd ρ sphincsRef) : spRoot.eval ρ = valueWord (spHint ρ).rootBytes := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  rw [spRoot_groot, hw.groot_eq ho]

/-! ## The claim -/

/-- **The key the hint spells**: `P ‖ root`. -/
def spPk (h : Hint) : Sphincs.PublicKey := Sphincs.PublicKey.ofBytes (h.pBytes ++ h.rootBytes)

/-- **The message the hint spells**. -/
def spMsg (h : Hint) : HashSig.Message := ⟨Vector.ofFn fun i => h.msgBytes.getD i 0⟩

theorem spPk_bytes (h : Hint) : (spPk h).bytes.toList = h.pBytes ++ h.rootBytes := by
  have hl : (h.pBytes ++ h.rootBytes).length = 40 := by simp [length_pBytes, length_rootBytes]
  apply List.ext_getElem (by simp [spPk, Sphincs.PublicKey.ofBytes, hl])
  intro i h1 h2
  simp [spPk, Sphincs.PublicKey.ofBytes, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem spMsg_bytes (h : Hint) : (spMsg h).bytes.toList = h.msgBytes := by
  apply List.ext_getElem (by simp [spMsg, length_msgBytes])
  intro i h1 h2
  simp [spMsg, List.getD_eq_getElem?_getD, h2]

/-- **The claim of the hinted key and message** is `root ‖ P ‖ M`. -/
theorem spClaim_bytes (h : Hint) :
    Node.LeanSphincsClaim.bytes (spPk h, spMsg h) = h.rootBytes ++ h.pBytes ++ h.msgBytes := by
  unfold Node.LeanSphincsClaim.bytes Node.claimBytes
  simp only [spPk_bytes, spMsg_bytes, List.drop_left' (length_pBytes h), List.take_left' (length_pBytes h)]

/-- **The claim's cells** are the hint's (`Hint.claimCells`). -/
theorem spClaim_cells {h : Hint} (ho : h.Ok) :
    Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (spPk h, spMsg h)) = h.claimCells := by
  rw [spClaim_bytes, ← Hint.claimCells_bytes ho]
  exact cellsOfBytes_cellsBytes _ fun c hc => by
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

/-- **`H_msg`'s output**: the two cells of a fresh `two` row over cells whose bytes begin the padded
block of `data` are Keccak-256 of `data`. -/
theorem sp_digest_row {cells : List E} (hlen : cells.length = 9) {o0 o1 : E} {data : List UInt8}
    (hd : data.length < 136) (hblk : (cellsBytes cells).take 136 = padBlock data)
    (h : KeccakHolds ⟨.even, .two⟩ (cells ++ [0, 0, 0, 0]) [o0, o1]) :
    (o0, o1) = digestHalves (keccak256 data) := by
  have hw := ((evenRow_iff hlen).mp h).2
  rw [keccak256_one _ hd, ← hblk, show (136 : ℕ) = rate from rfl, xorRate_take]
  exact Prod.ext (hw.first (.inl rfl)) (hw.second (.inl rfl))

/-! ## The digest's cells -/

/-- The frame's first four bytes, as the number whose `x^32` multiple the guest's constant is. -/
abbrev spFrameF : ℕ := spFrame0 / 2 ^ 32

theorem spFrame0_word : wordN spFrame0 = word (2 ^ 32 * spFrameF) 0 := by decide +kernel

/-- **The frame's bytes**: the first four, then the frame cell's sixteen. -/
theorem spFrame_bytes : leBytes spFrameF 4 ++ cellBytes (wordN spFrame) = (HashSig.frame Sphincs.contextString) := by
  decide +kernel

/-- **The digest's padded block**: the cells `dg[0..9]` the hint builds, with `R`'s first sixteen
bytes `d0` and its last four's number `rn`, hold the padded block of `R ‖ P ‖ root ‖ M'`. -/
theorem sp_digest_block {h : Hint} (ho : h.Ok) {rn : ℕ} (hrn : rn < 2 ^ 32) (d0 : E) :
    (cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0]).take 136 =
    padBlock (Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes) := by
  have e8 := digestCells_bytes ho d0 (wordN spFrame) hrn (f := spFrameF) (T := 1) (by decide +kernel)
    (by norm_num)
  have hc : [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1] ++ [word (2 ^ 63) 0] := rfl
  have hD : Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes =
      cellBytes d0 ++ (leBytes rn 4 ++ h.pBytes ++ h.rootBytes ++ leBytes spFrameF 4 ++
        cellBytes (wordN spFrame) ++ h.msgBytes) := by
    simp only [Sphincs.OverPermutation.messageDigestInput, ← spFrame_bytes, List.append_assoc]
  have htail : leBytes 1 8 ++ cellBytes (word (2 ^ 63) 0) =
      [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  have hl : (Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes
      h.msgBytes).length = 120 := by
    rw [hD]
    simp [length_pBytes, length_rootBytes, length_msgBytes, cellBytes, K.toBytes, wordBytes_eq]
  have hfull : cellsBytes [d0, cellOf (rn + 2 ^ 32 * h.p 0) (h.p 1 + 2 ^ 32 * h.p 2),
      cellOf (h.p 3 + 2 ^ 32 * h.p 4) h.l0, cellOf h.l1 (h.rt + 2 ^ 32 * spFrameF), wordN spFrame,
      cellOf (h.m 0) (h.m 1), cellOf (h.m 2) (h.m 3), cellOf (h.m 4) 1, word (2 ^ 63) 0] =
      Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes ++
        [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0] := by
    rw [hc, cellsBytes_append, e8, hD, ← htail]
    simp [cellsBytes, List.append_assoc]
  rw [hfull]
  generalize Sphincs.OverPermutation.messageDigestInput (cellBytes d0 ++ leBytes rn 4) h.pBytes h.rootBytes h.msgBytes = Dt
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
    ([sv (.rnd 0), spDg1, spDg2, spDg3, cn spFrame, spDg5, spDg6, spDg7, kClose] ++ zeroRun).map (Tm.eval ρ) =
    [ρ (.rnd 0), gdg1 (fun k => ρ (.h k)) (ρ (.rnd 1)), gdg2 (fun k => ρ (.h k)),
      gdg3 (fun k => ρ (.h k)) (word (2 ^ 32 * spFrameF) 0), wordN spFrame, gdg5 (fun k => ρ (.h k)),
      gdg6 (fun k => ρ (.h k)), gdg7 (fun k => ρ (.h k)) (word 1 0), word (2 ^ 63) 0] ++ [0, 0, 0, 0] := by
  rw [← spFrame0_word, gdg7, show (word 1 0 : E) = 1 from rfl, mul_one]
  rfl

/-- **`H_msg`'s digest**: with the claim the hint spells and `R` the signature's, the message digest
reads the index and the FORS leaves `(index, indices)` that the digest cells `d` spell. -/
theorem sp_messageDigest (hs : Cmd.SatList rd ρ sphincsRef) {index : ℕ} {indices : List ℕ}
    (hmd : spMdOf (cellBytes (ρ (.d 0)) ++ cellBytes (ρ (.d 1))) = (index, indices)) :
    Id.run (Sphincs.OverPermutation.messageDigest (m := Id) keccakF1600 (spRandBytes ρ) (spHint ρ).pBytes
      (spHint ρ).rootBytes (spHint ρ).msgBytes) = (index, indices) := by
  obtain ⟨-, -, -, hdig⟩ := sp_prologue hs
  obtain ⟨ho, hw, hrn⟩ := sp_hint hs
  have hg := hw.gdg_eq ho hrn (f := spFrameF) (T := 1)
  have hk := hdig.2.2
  rw [spDig_ins, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2] at hk
  have hR : spRandBytes ρ = cellBytes (ρ (.rnd 0)) ++ leBytes (wnum (ρ (.rnd 1))) 4 := by
    unfold spRandBytes
    conv_lhs => rw [hw.r]
    congr 1
    show (K.toBytes (K.ofBits (wnum (ρ (.rnd 1))))).take 4 = _
    rw [toBytes_ofBits (by omega), ← leBytes_append _ 4 4, List.take_left' (by simp)]
  have hlen : (Sphincs.OverPermutation.messageDigestInput (cellBytes (ρ (.rnd 0)) ++ leBytes (wnum (ρ (.rnd 1))) 4)
      (spHint ρ).pBytes (spHint ρ).rootBytes (spHint ρ).msgBytes).length < 136 := by
    simp [Sphincs.OverPermutation.messageDigestInput, length_pBytes, length_rootBytes, length_msgBytes, cellBytes, K.toBytes,
      wordBytes_eq, HashSig.frame, Sphincs.contextString]
  have hrow := sp_digest_row (by rfl) hlen (sp_digest_block ho hrn (ρ (.rnd 0))) hk
  rw [messageDigest_eq, hR]
  show spMdOf (digestBytes (keccak256 _)) = _
  rw [digestBytes_eq, ← (Prod.ext_iff.mp hrow).1, ← (Prod.ext_iff.mp hrow).2]
  exact hmd

end
end LeanVM.Guest.B1.Sig
