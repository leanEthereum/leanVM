/-
  LeanVM.Guest.Value.KeccakChain

  A `KECCAK` atom of the core semantics in a layout of `16`-byte cells as the absorption of a block or a duplex step,
  and its output words as a state's cells or a digest's: the step from `KeccakHolds` to the sponge models.
-/

module

public import LeanVM.Core.Vc
public import LeanVM.Core.Value.KeccakSponge
public import LeanVM.Core.Value.KeccakDuplex
import LeanVM.Core.Value.Tower
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD

/-!
# `KECCAK` atoms as sponge steps

A `KECCAK` atom holds (`KeccakHolds`, `Core.lean`) when its output words are those its output layout writes of
Keccak-f[1600] of its input (`KeccakWrites`), in layout `0` or `1` the state its twelve cells hold
(`KeccakHolds.out_cells`). With its cells a state's plus a block's nine, a block is `absorbBlock` of that state
(`KeccakHolds.out_block`, and back, `KeccakHolds.of_block`), the zero state's for a fresh block over the zero capacity;
with its rate cells a sponge's waiting scalars and its cells `8..11` a state's, the duplex step is the sponge's
`duplex` (`KeccakHolds.out_duplex`). Its output words are the state's twelve cells (`KeccakWrites.cell_all`) or begin
with the digest's two (`KeccakWrites.digest_fst`, `KeccakWrites.digest_snd`).

A chain of them over message cells `P`, block `k` from the middle of cell `17k/2` if it is odd, reads the words
`chainWord`: the cells, but the two halves of each cell an even block shares with the odd one after it (`KeccakChain`).
It absorbs the cells' bytes (`KeccakChain.writes`, `KeccakChain.digest` over padded cells), whatever the prover puts in
the halves: each is read as a word of eight bytes, and they sum to the cell; and those cells' top limbs are zero
(`KeccakChain.tops`). In any layout the relation is `keccakHolds_block` (`Core/Vc.lean`).
-/

namespace LeanVM.Core

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {ins outs : List E} {flags : KeccakFlags} {O : KeccakState} {odd : Bool}

/-- **A block of cells**: its output words are those of Keccak-f[1600] of the state its twelve cells hold. -/
theorem KeccakHolds.out_cells (h : KeccakHolds flags ins outs) (hr : flags.input = cellLayout odd) :
    KeccakWrites flags (keccakF1600 (stateOfCells (cellsOf ins) odd)) outs :=
  ((keccakHolds_cells hr).mp h).2

/-- **A block absorbs its cells into a state**: cells that are those of `S` in the block's layout plus the block's nine
words (the capacity cells `S`'s) write `absorbBlock S` of the block. -/
theorem KeccakHolds.out_block (h : KeccakHolds flags ins outs) (hr : flags.input = cellLayout odd)
    {S : KeccakState} {blk : List E}
    (hI : ∀ c : Fin 12, cellsOf ins c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0) :
    KeccakWrites flags (absorbBlock S (blockBytes odd blk)) outs := by
  have := h.out_cells hr
  rwa [keccak_block hI] at this

/-- **A block that absorbs its cells holds**: `out_block` back. -/
theorem KeccakHolds.of_block (hr : flags.input = cellLayout odd) {S : KeccakState} {blk : List E}
    (hb : ∀ c < 9, (blk.getD c 0).limb 2 = 0)
    (hI : ∀ c : Fin 12, cellsOf ins c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0)
    (hw : KeccakWrites flags (absorbBlock S (blockBytes odd blk)) outs) :
    KeccakHolds flags ins outs := by
  have hI' : ∀ c : Fin 12, cellsOf ins c = stateWord (cellLayout odd) S c +
      if h : c.val < 9 then blockWord odd blk c else 0 := fun c ↦ by rw [hI, stateWord_cells]; rfl
  refine (keccakHolds_words hr).mpr ⟨(heldState_block (blk := fun c ↦ blockWord odd blk c) hI').1.mpr
    (holds_blockWord hb), ?_⟩
  rwa [heldState_cells, keccak_block hI]

/-- **The duplex step is the sponge's `duplex`**: a block in layout `0` whose rate cells
`0..7` are the waiting scalars' rate cells and whose cells `8..11` are those of `S`. -/
theorem KeccakHolds.out_duplex (h : KeccakHolds flags ins outs) (hr : flags.input = 0)
    {S : KeccakState} {pending : List (E × Nat)}
    (hrate : ∀ c : Fin 12, c.val < 8 → cellsOf ins c = rateCell pending c)
    (hcap : ∀ c : Fin 12, 8 ≤ c.val → cellsOf ins c = cellsOfState S false c) :
    KeccakWrites flags (keccakF1600 (Compile.duplexInput ⟨S, pending, none⟩)) outs := by
  have := h.out_cells (odd := false) hr
  rwa [stateOfCells_duplex hrate hcap] at this

/-- The layouts of cells are output layouts too. -/
theorem cellLayout_lt (odd : Bool) : (cellLayout odd).val < 7 := by revert odd; decide

/-- A state written in a layout of cells is its twelve cells. -/
theorem KeccakWrites.cell_all (h : KeccakWrites flags O outs) (hw : flags.output = .asInput (cellLayout odd))
    (c : Fin 12) : outs.getD c.val 0 = cellsOfState O odd c := by
  rw [(keccakWrites_asInput (cellLayout_lt odd) hw).mp h c, stateWord_cells]

/-- The first output word of a digest, or of a state in layout `0`, is the digest's first cell. -/
theorem KeccakWrites.digest_fst (h : KeccakWrites flags O outs) (hw : flags.output = 7 ∨ flags.output = 0) :
    outs.getD 0 0 = (digestHalves (digestOf O)).1 := by
  rw [digestHalves_digestOf]
  rcases hw with hw | hw
  · have := h 0 (by rw [hw]; exact Nat.zero_lt_two)
    rw [hw] at this
    exact this.trans (wordOfBytes_cell O (c := 0) (by decide))
  · exact h.cell_all (odd := false) hw 0

/-- The second output word of a digest, or of a state in layout `0`, is the digest's second cell. -/
theorem KeccakWrites.digest_snd (h : KeccakWrites flags O outs) (hw : flags.output = 7 ∨ flags.output = 0) :
    outs.getD 1 0 = (digestHalves (digestOf O)).2 := by
  rw [digestHalves_digestOf]
  rcases hw with hw | hw
  · have := h 1 (by rw [hw]; exact Nat.one_lt_two)
    rw [hw, keccakWritten_eq_map] at this
    exact this.trans (wordOfBytes_cell O (c := 1) (by decide))
  · exact h.cell_all (odd := false) hw 1

/-! ## A chain over message cells -/

/-- Word `c < 9` of block `k` among `B` over the message cells `P`: the cell `17k/2 + c`, but the halves `L j` and `H j`
of the cell `17j + 8` that blocks `2j` and `2j + 1` share. -/
def chainWord (P : List E) (L H : ℕ → E) (B k c : ℕ) : E :=
  if k % 2 = 1 ∧ c = 0 then H (k / 2)
  else if k % 2 = 0 ∧ c = 8 ∧ k + 1 < B then L (k / 2)
  else P.getD (17 * k / 2 + c) 0

/-- **A block's words are its cells'** (`blockWord`), when the halves are the shared cells' and the last block's half
word, if it is even, holds eight bytes. -/
theorem chainWord_eq {P : List E} {L H : ℕ → E} {B k c : ℕ} (hk : k < B)
    (hs : ∀ j, 2 * j + 1 < B → L j = lowHalf (P.getD (17 * j + 8) 0) ∧ H j = highHalf (P.getD (17 * j + 8) 0))
    (hl : k % 2 = 0 → k + 1 = B → WordHolds 8 (P.getD (17 * k / 2 + 8) 0)) :
    chainWord P L H B k c = blockWord (inLayout k) (P.drop (17 * k / 2)) c := by
  unfold chainWord blockWord
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have hin : inLayout k = false := by simp [inLayout, h]
    simp only [h, hin, zero_ne_one, false_and, ↓reduceIte, true_and, Bool.false_eq_true, not_false_eq_true,
      List.getD_drop]
    by_cases hc : c = 8
    · subst hc
      by_cases hB : k + 1 < B
      · rw [ite_eq_left ⟨rfl, hB⟩, ite_eq_left rfl, (hs _ (by omega)).1,
          show 17 * (k / 2) + 8 = 17 * k / 2 + 8 by omega]
      · rw [ite_eq_right (fun h ↦ hB h.2), ite_eq_left rfl]
        exact (hl h (by omega)).eq_lowHalf
    · rw [ite_eq_right (fun h ↦ hc h.1), ite_eq_right hc]
  · have hin : inLayout k = true := by simp [inLayout, h]
    simp only [h, hin, true_and, one_ne_zero, false_and, ↓reduceIte, not_true_eq_false, List.getD_drop]
    by_cases hc : c = 0
    · rw [ite_eq_left hc, ite_eq_left hc, (hs _ (by omega)).2, show 17 * (k / 2) + 8 = 17 * k / 2 + 0 by omega]
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- Block `k`'s flags among `B`: it reads in the layout of its parity and writes its state in the next block's, the last
block in the output layout `last`. -/
def absorbFlags (last : KeccakOutputLayout) (B k : ℕ) : KeccakFlags :=
  ⟨cellLayout (inLayout k), if k + 1 = B then last else .asInput (cellLayout (inLayout (k + 1)))⟩

/-- The last block's output layout. -/
theorem absorbFlags_last (last : KeccakOutputLayout) {B : ℕ} (hB : 0 < B) :
    (absorbFlags last B (B - 1)).output = last :=
  ite_eq_left (by omega)

/-- **A chain of `B` `KECCAK`s over the cells `P`**, from the state `S0`, reading the words `is` and writing `os`, the
last block in the output layout `last`: block `k` reads its words of `P` (`chainWord`) added to those of the state it
continues, `S0` or the one the block before wrote; the halves of each cell that two blocks share sum to it. -/
structure KeccakChain (P : List E) (L H : ℕ → E) (B : ℕ) (S0 : KeccakState) (last : KeccakOutputLayout)
    (is os : ℕ → List E) : Prop where
  holds : ∀ k < B, KeccakHolds (absorbFlags last B k) (is k) (os k)
  halves : ∀ j, 2 * j + 1 < B → L j + y * H j = P.getD (17 * j + 8) 0
  reads : ∀ k < B, ∀ c : Fin 12, cellsOf (is k) c =
    (if k = 0 then cellsOfState S0 false c else (os (k - 1)).getD c 0) + if c.val < 9 then chainWord P L H B k c else 0

namespace KeccakChain

variable {P : List E} {L H : ℕ → E} {B : ℕ} {S0 : KeccakState} {last : KeccakOutputLayout}
  {is os : ℕ → List E}

/-- The output state of block `k`, which reads the words `is k`. -/
def outState (is : ℕ → List E) (k : ℕ) : KeccakState := keccakF1600 (stateOfCells (cellsOf (is k)) (inLayout k))

theorem writes_outState (h : KeccakChain P L H B S0 last is os) {k : ℕ} (hk : k < B) :
    KeccakWrites (absorbFlags last B k) (outState is k) (os k) := (h.holds k hk).out_cells rfl

/-- Block `k` reads the cells of the state it continues, its words of `P` added to the first nine. -/
theorem reads_state (h : KeccakChain P L H B S0 last is os) {k : ℕ} (hk : k < B) (c : Fin 12) :
    cellsOf (is k) c = cellsOfState (chainPrev S0 (outState is) k) (inLayout k) c +
      if c.val < 9 then chainWord P L H B k c else 0 := by
  rw [h.reads k hk c]
  congr 1
  cases k with
  | zero => rfl
  | succ k => exact (h.writes_outState (by omega)).cell_all (ite_eq_right (by omega)) c

/-- **A block's nine words of `P` are as its layout says**: the `KECCAK` checks their sums with a state's words, which
are. -/
theorem word_holds (h : KeccakChain P L H B S0 last is os) {k : ℕ} (hk : k < B) :
    (cellLayout (inLayout k)).Holds fun c ↦ chainWord P L H B k c :=
  (heldState_block (S := chainPrev S0 (outState is) k) (blk := fun c ↦ chainWord P L H B k c) fun c ↦ by
    rw [h.reads_state hk, stateWord_cells]; rfl).1.mp ((keccakHolds_words rfl).mp (h.holds k hk)).1

/-- Word `8` of an even block holds eight bytes. -/
theorem word8_holds (h : KeccakChain P L H B S0 last is os) {k : ℕ} (hk : k < B) (h2 : k % 2 = 0) :
    WordHolds 8 (chainWord P L H B k 8) := by
  have := h.word_holds hk 8
  rwa [show inLayout k = false by simp [inLayout, h2], show (cellLayout false).size (8 : Fin 9).val = 8 from by decide]
    at this

/-- **The halves of a shared cell are its own**, and its top limb is zero. -/
theorem halves_eq (h : KeccakChain P L H B S0 last is os) {j : ℕ} (hj : 2 * j + 1 < B) :
    L j = lowHalf (P.getD (17 * j + 8) 0) ∧ H j = highHalf (P.getD (17 * j + 8) 0) ∧
      (P.getD (17 * j + 8) 0).limb 2 = 0 := by
  have hL := h.word8_holds (k := 2 * j) (by omega) (by omega)
  have hH := h.word_holds hj 0
  rw [show inLayout (2 * j + 1) = true by simp [inLayout],
    show (cellLayout true).size (0 : Fin 9).val = 8 from by decide] at hH
  simp only [chainWord, show 2 * j % 2 = 0 by omega, zero_ne_one, false_and, ↓reduceIte, true_and, hj,
    show 2 * j / 2 = j by omega] at hL
  simp only [chainWord, show (2 * j + 1) % 2 = 1 by omega, Fin.val_zero, true_and, ↓reduceIte,
    show (2 * j + 1) / 2 = j by omega] at hH
  exact (split_cell hL hH).mp (h.halves j hj)

/-- Each block absorbs its bytes of the cells into the state it continues. -/
theorem outState_eq (h : KeccakChain P L H B S0 last is os) {k : ℕ} (hk : k < B) :
    outState is k =
      absorbBlock (chainPrev S0 (outState is) k) (blockBytes (inLayout k) (P.drop (17 * k / 2))) :=
  keccak_block fun c ↦ by
    rw [h.reads_state hk, chainWord_eq hk (fun j hj ↦ ⟨(h.halves_eq hj).1, (h.halves_eq hj).2.1⟩) fun h2 hB ↦ by
      have := h.word8_holds hk h2
      rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega)] at this]

/-- **A chain absorbs its cells**: block `k` writes of the state after the first `k + 1` blocks of their bytes. -/
theorem writes (h : KeccakChain P L H B S0 last is os) {k : ℕ} (hk : k < B) :
    KeccakWrites (absorbFlags last B k) (absorbChunks (k + 1) S0 (cellsBytes P)) (os k) := by
  have := chain_absorb (fun k hk ↦ h.outState_eq hk) (k + 1) hk
  rw [chainPrev, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at this
  exact this ▸ h.writes_outState hk

/-- **A chain over padded cells is Keccak-256**: after the whole blocks `pre`, the two words its last block writes are
those of the digest of `pre` and the message, the first `len` bytes of the cells `cs`. -/
theorem digest {cs : List E} {len n : ℕ} {pre : List UInt8}
    (h : KeccakChain (padCells cs len) L H B (absorbChunks n zeroState pre) 7 is os) (hB : len / rate + 1 = B)
    (hpre : pre.length = rate * n) (hlen : len ≤ 16 * cs.length) (hz : ∀ j, len ≤ j → (cellsBytes cs).getD j 0 = 0) :
    ((os (B - 1)).getD 0 0, (os (B - 1)).getD 1 0) =
      digestHalves (keccak256 (pre ++ (cellsBytes cs).take len)) := by
  subst hB
  have hw : (absorbFlags 7 (len / rate + 1) (len / rate)).output = 7 := absorbFlags_last 7 (Nat.succ_pos _)
  rw [Nat.add_sub_cancel]
  have hW := h.writes_outState (Nat.lt_succ_self _)
  rw [hW.digest_fst (.inl hw), hW.digest_snd (.inl hw), (final_chain hpre hlen hz fun k hk ↦ h.outState_eq hk).2]

/-- **The cells a chain reads have zero top limbs**: a cell of one block is a word of it, which holds at most sixteen
bytes, and a shared cell is the sum of two halves. -/
theorem tops (h : KeccakChain P L H B S0 last is os) {i : ℕ} (hi : 2 * i < 17 * B) : (P.getD i 0).limb 2 = 0 := by
  have word_top : ∀ k < B, ∀ c < 9, (chainWord P L H B k c).limb 2 = 0 := fun k hk c hc ↦ by
    have hs : ∀ odd : Bool, ∀ c : Fin 9, (cellLayout odd).size c = 8 ∨ (cellLayout odd).size c = 16 := by decide
    have := h.word_holds hk ⟨c, hc⟩
    rcases hs (inLayout k) ⟨c, hc⟩ with e | e <;> rw [e] at this
    · exact (wordHolds_eight_iff.mp this).1
    · exact wordHolds_sixteen_iff.mp this
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 17 ∧ i = 17 * j + r := ⟨i / 17, i % 17, by omega, by omega⟩
  by_cases hs : r = 8 ∧ 2 * j + 1 < B
  · rw [hs.1]
    exact (h.halves_eq hs.2).2.2
  rcases Nat.lt_or_ge 8 r with h8 | h8
  · have := word_top (2 * j + 1) (by omega) (r - 8) (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega),
      show 17 * (2 * j + 1) / 2 + (r - 8) = 17 * j + r by omega] at this
  · have := word_top (2 * j) (by omega) r (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this

end KeccakChain

/-! ## The padded cells -/

/-- An entry of a list with one entry modified. -/
theorem getD_modify' {α : Type} (l : List α) (f : α → α) (j i : ℕ) (d : α) (hi : i < l.length) :
    (l.modify j f).getD i d = if j = i then f (l.getD i d) else l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  split <;> rfl

/-- **Cell `i` of the padded cells**: the cell, plus the padding bytes it holds. -/
theorem padCellsWith_getD (sfx : ℕ) (cells : List E) (len : ℕ) {i : ℕ} (hi : i < padRead len) :
    (padCellsWith sfx cells len).getD i 0 = cells.getD i 0 + (if i = len / 16 then byteCell len sfx else 0) +
      (if i = (rate * (len / rate + 1) - 1) / 16 then byteCell (rate * (len / rate + 1) - 1) 0x80 else 0) := by
  have hlen : i < (cells ++ List.replicate (padRead len - cells.length) 0).length := by
    rw [List.length_append, List.length_replicate]; omega
  have hbase : (cells ++ List.replicate (padRead len - cells.length) 0).getD i 0 = cells.getD i 0 := by
    rcases Nat.lt_or_ge i cells.length with h | h
    · rw [List.getD_append _ _ _ _ h]
    · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
      split <;> rfl
  unfold padCellsWith xorByte
  rw [getD_modify' _ _ _ _ _ (by rwa [List.length_modify]), getD_modify' _ _ _ _ _ hlen, hbase]
  simp only [eq_comm (a := i)]
  split_ifs <;> simp only [add_zero]

end

end LeanVM.Core
