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

/-!
# `KECCAK` atoms as sponge steps

A `KECCAK` atom holds (`KeccakHolds`, `Core.lean`) when its output words are those its write mode writes of
Keccak-f[1600] of its input (`KeccakWrites`), in the even or the odd layout the state its thirteen cells hold
(`KeccakHolds.out_plain`). With its cells a state's plus a block's nine, a block is `absorbBlock` of that state
(`KeccakHolds.out_block`, and back, `KeccakHolds.of_block`), the zero state's for a fresh block over the zero capacity;
with its rate cells a sponge's waiting scalars and its cells `8..12` a state's, the duplex step is the sponge's
`duplex` (`KeccakHolds.out_duplex`). Its output words are the state's thirteen cells (`KeccakWrites.cell_all`) or begin
with the digest's two (`KeccakWrites.first`, `KeccakWrites.second`).

A chain of them over message cells `P`, block `k` from the middle of cell `17k/2` if it is odd, reads the words
`chainWord`: the cells, but the two halves of each cell an even block shares with the odd one after it. It absorbs the
cells' bytes (`chain_writes`), whatever the prover puts in the halves: each is read as a word of eight bytes, and
they sum to the cell; and those cells' top limbs are zero (`chain_tops`). In any layout the relation is `keccakHolds_block` (`Core/Vc.lean`).
-/

namespace LeanVM.Core

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {ins outs : List E} {flags : KeccakFlags} {O : KeccakState} {odd : Bool}

/-- **A block of cells**: its output words are those of Keccak-f[1600] of the state its thirteen cells hold. -/
theorem KeccakHolds.out_plain (h : KeccakHolds flags ins outs) (hr : flags.read = cellLayout odd) :
    KeccakWrites flags (keccakF1600 (stateOfCells (cellsOf ins) odd)) outs :=
  ((keccakHolds_cells hr).mp h).2

/-- **A block absorbs its cells into a state**: cells that are those of `S` in the block's layout plus the block's nine
words (the capacity cells `S`'s) write `absorbBlock S` of the block. -/
theorem KeccakHolds.out_block (h : KeccakHolds flags ins outs) (hr : flags.read = cellLayout odd)
    {S : KeccakState} {blk : List E}
    (hI : ∀ c : Fin 13, cellsOf ins c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0) :
    KeccakWrites flags (absorbBlock S (blockBytes odd blk)) outs := by
  have := h.out_plain hr
  rwa [keccak_block hI] at this

/-- **A block that absorbs its cells holds**: `out_block` back. -/
theorem KeccakHolds.of_block (hr : flags.read = cellLayout odd) {S : KeccakState} {blk : List E}
    (hb : ∀ c < 9, (blk.getD c 0).limb 2 = 0)
    (hI : ∀ c : Fin 13, cellsOf ins c = cellsOfState S odd c + if c.val < 9 then blockWord odd blk c else 0)
    (hw : KeccakWrites flags (absorbBlock S (blockBytes odd blk)) outs) :
    KeccakHolds flags ins outs := by
  have hI' : ∀ c : Fin 13, cellsOf ins c = stateWord (cellLayout odd) S c +
      if h : c.val < 9 then blockWord odd blk c else 0 := fun c ↦ by rw [hI, stateWord_cells]; rfl
  refine (keccakHolds_words hr).mpr ⟨(stateOfWords_block (blk := fun c ↦ blockWord odd blk c) hI').1.mpr
    (holds_blockWord hb), ?_⟩
  rwa [stateOfWords_cells, keccak_block hI]

/-- **The duplex step is the sponge's `duplex`**: a block in the even layout whose rate cells
`0..7` are the waiting scalars' rate cells and whose cells `8..12` are those of `S`. -/
theorem KeccakHolds.out_duplex (h : KeccakHolds flags ins outs) (hr : flags.read = .even)
    {S : KeccakState} {pending : List (E × Nat)}
    (hrate : ∀ c : Fin 13, c.val < 8 → cellsOf ins c = rateCell pending c)
    (hcap : ∀ c : Fin 13, 8 ≤ c.val → cellsOf ins c = cellsOfState S false c) :
    KeccakWrites flags (keccakF1600 (Compile.duplexInput ⟨S, pending, none⟩)) outs := by
  have := h.out_plain (odd := false) hr
  rwa [stateOfCells_duplex hrate hcap] at this

/-- A state written in a layout of cells is its thirteen cells. -/
theorem KeccakWrites.cell_all (h : KeccakWrites flags O outs) (hw : flags.write = .state (cellOutLayout odd))
    (c : Fin 13) : outs.getD c.val 0 = cellsOfState O odd c := by
  rw [(keccakWrites_state hw).mp h c, layout_cellOutLayout, stateWord_cells]

/-- The first output word of a digest, or of a state in the even layout, is the digest's first cell. -/
theorem KeccakWrites.first (h : KeccakWrites flags O outs) (hw : flags.write = .two ∨ flags.write = .state .even) :
    outs.getD 0 0 = (digestHalves (digestOf O)).1 := by
  rw [digestHalves_digestOf]
  rcases hw with hw | hw
  · have := h 0 (by rw [hw]; exact Nat.zero_lt_two)
    rw [hw] at this
    exact this.trans (wordOfBytes_cell O (c := 0) (by decide))
  · exact h.cell_all (odd := false) hw 0

/-- The second output word of a digest, or of a state in the even layout, is the digest's second cell. -/
theorem KeccakWrites.second (h : KeccakWrites flags O outs) (hw : flags.write = .two ∨ flags.write = .state .even) :
    outs.getD 1 0 = (digestHalves (digestOf O)).2 := by
  rw [digestHalves_digestOf]
  rcases hw with hw | hw
  · have := h 1 (by rw [hw]; exact Nat.one_lt_two)
    rw [hw] at this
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
      · rw [ite_eq_left ⟨rfl, hB⟩, ite_eq_left rfl, (hs _ (by omega)).1, show 17 * (k / 2) + 8 = 17 * k / 2 + 8 by omega]
      · rw [ite_eq_right (fun h ↦ hB h.2), ite_eq_left rfl]
        exact (hl h (by omega)).eq_lowHalf
    · rw [ite_eq_right (fun h ↦ hc h.1), ite_eq_right hc]
  · have hin : inLayout k = true := by simp [inLayout, h]
    simp only [h, hin, true_and, one_ne_zero, false_and, ↓reduceIte, not_true_eq_false, List.getD_drop]
    by_cases hc : c = 0
    · rw [ite_eq_left hc, ite_eq_left hc, (hs _ (by omega)).2, show 17 * (k / 2) + 8 = 17 * k / 2 + 0 by omega]
    · rw [ite_eq_right hc, ite_eq_right hc]

/-- **A chain of `KECCAK`s absorbs its message cells**: when block `k < B` reads the words of the state it continues, `S0`
or the state the block before wrote, plus its words of `P`, the halves of each shared cell summing to it, block `k` writes
of the state after the first `k + 1` blocks of the cells' bytes. -/
theorem chain_writes {P : List E} {L H : ℕ → E} {B : ℕ} {S0 : KeccakState} {fl : ℕ → KeccakFlags} {is os : ℕ → List E}
    (hr : ∀ k < B, (fl k).read = cellLayout (inLayout k))
    (hw : ∀ k, k + 1 < B → (fl k).write = .state (cellOutLayout (inLayout (k + 1))))
    (hK : ∀ k < B, KeccakHolds (fl k) (is k) (os k))
    (hs : ∀ j, 2 * j + 1 < B → L j + y * H j = P.getD (17 * j + 8) 0 ∨
      L j = lowHalf (P.getD (17 * j + 8) 0) ∧ H j = highHalf (P.getD (17 * j + 8) 0))
    (hi : ∀ k < B, ∀ c : Fin 13, cellsOf (is k) c =
      (if k = 0 then cellsOfState S0 false c else (os (k - 1)).getD c 0) + if c.val < 9 then chainWord P L H B k c else 0) :
    ∀ k < B, KeccakWrites (fl k) (absorbChunks (k + 1) S0 (cellsBytes P)) (os k) := by
  -- The states the blocks write, whatever they read.
  let O : ℕ → KeccakState := fun k ↦ keccakF1600 (stateOfCells (cellsOf (is k)) (inLayout k))
  have hO : ∀ k < B, KeccakWrites (fl k) (O k) (os k) := fun k hk ↦ (hK k hk).out_plain (hr k hk)
  have hprev : ∀ k < B, ∀ c : Fin 13, cellsOf (is k) c = cellsOfState (chainPrev S0 O k) (inLayout k) c +
      if c.val < 9 then chainWord P L H B k c else 0 := by
    intro k hk c
    rw [hi k hk c]
    congr 1
    cases k with
    | zero => rfl
    | succ k => exact (hO k (by omega)).cell_all (hw k hk) c
  -- So each block's words are as its layout says, a half word eight bytes.
  have hold : ∀ k < B, (cellLayout (inLayout k)).Holds fun c ↦ chainWord P L H B k c := fun k hk ↦
    (stateOfWords_block (S := chainPrev S0 O k) (blk := fun c ↦ chainWord P L H B k c) fun c ↦ by
      rw [hprev k hk, stateWord_cells]; rfl).1.mp ((keccakHolds_words (hr k hk)).mp (hK k hk)).1
  have low : ∀ k < B, k % 2 = 0 → WordHolds 8 (chainWord P L H B k 8) := fun k hk h ↦ by
    have := hold k hk 8
    rwa [show inLayout k = false by simp [inLayout, h], show (cellLayout false).size (8 : Fin 9).val = 8 from by decide]
      at this
  have hs' : ∀ j, 2 * j + 1 < B →
      L j = lowHalf (P.getD (17 * j + 8) 0) ∧ H j = highHalf (P.getD (17 * j + 8) 0) := by
    intro j hj
    rcases hs j hj with h | h
    · have hL := low (2 * j) (by omega) (by omega)
      have hH := hold (2 * j + 1) hj 0
      rw [show inLayout (2 * j + 1) = true by simp [inLayout],
        show (cellLayout true).size (0 : Fin 9).val = 8 from by decide] at hH
      simp only [chainWord, show 2 * j % 2 = 0 by omega, zero_ne_one, false_and, ↓reduceIte, true_and, hj,
        show 2 * j / 2 = j by omega] at hL
      simp only [chainWord, show (2 * j + 1) % 2 = 1 by omega, Fin.val_zero, true_and, ↓reduceIte,
        show (2 * j + 1) / 2 = j by omega] at hH
      exact ⟨((split_cell hL hH).mp h).1, ((split_cell hL hH).mp h).2.1⟩
    · exact h
  have hchain : ∀ k < B, O k = absorbBlock (chainPrev S0 O k) (blockBytes (inLayout k) (P.drop (17 * k / 2))) :=
    fun k hk ↦ keccak_block fun c ↦ by
      rw [hprev k hk, chainWord_eq hk hs' fun h hB ↦ by
        have := low k hk h
        rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega)] at this]
  intro k hk
  have := chain_absorb hchain (k + 1) hk
  rw [chainPrev, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel] at this
  exact this ▸ hO k hk

/-- **A chain's message cells have zero top limbs**: each block's `KECCAK` asks a zero top limb of the words it reads,
the state's plus the message's, and a shared cell is the sum of two halves, each a word of eight bytes. -/
theorem chain_tops {P : List E} {B : ℕ} {L H : ℕ → E} {S0 : KeccakState} {fl : ℕ → KeccakFlags} {is os : ℕ → List E}
    (hr : ∀ k < B, (fl k).read = cellLayout (inLayout k))
    (hw : ∀ k, k + 1 < B → (fl k).write = .state (cellOutLayout (inLayout (k + 1))))
    (hK : ∀ k < B, KeccakHolds (fl k) (is k) (os k))
    (hs : ∀ j, 2 * j + 1 < B → L j + y * H j = P.getD (17 * j + 8) 0)
    (hi : ∀ k < B, ∀ c : Fin 13, cellsOf (is k) c =
      (if k = 0 then cellsOfState S0 false c else (os (k - 1)).getD c 0) + if c.val < 9 then chainWord P L H B k c else 0)
    {i : ℕ} (hiB : 2 * i < 17 * B) : (P.getD i 0).limb 2 = 0 := by
  -- The state's word before a block has zero limbs where the block's word must.
  have hprev : ∀ k < B, ∀ c : Fin 13, ∃ S : KeccakState,
      (if k = 0 then cellsOfState S0 false c else (os (k - 1)).getD c 0) = cellsOfState S (inLayout k) c := by
    intro k hk c
    split
    · subst_vars
      exact ⟨S0, rfl⟩
    · refine ⟨_, ((hK (k - 1) (by omega)).out_plain (hr _ (by omega))).cell_all ?_ c⟩
      rw [hw _ (by omega), show k - 1 + 1 = k by omega]
  have hread : ∀ k < B, (∀ c < 9, (chainWord P L H B k c).limb 2 = 0) ∧
      (k % 2 = 1 → (chainWord P L H B k 0).limb 1 = 0) := by
    intro k hk
    obtain ⟨ht, hl⟩ := ((keccakHolds_cells (hr k hk)).mp (hK k hk)).1
    refine ⟨fun c hc ↦ ?_, fun ho ↦ ?_⟩
    · have := ht ⟨c, by omega⟩
      obtain ⟨S, hS⟩ := hprev k hk ⟨c, by omega⟩
      rw [hi k hk, hS, ite_eq_left hc, limb_add] at this
      rwa [show (cellsOfState S (inLayout k) ⟨c, by omega⟩).limb 2 = 0 from rfl, zero_add] at this
    · have hin : inLayout k = true := by simp [inLayout, ho]
      obtain ⟨S, hS⟩ := hprev k hk 0
      rw [hin] at hl hS
      rw [show halfCell true = 0 from rfl, hi k hk, hS, ite_eq_left (by decide), limb_add] at hl
      rwa [show (cellsOfState S true 0).limb 1 = 0 from rfl, zero_add] at hl
  obtain ⟨j, r, hr17, rfl⟩ : ∃ j r, r < 17 ∧ i = 17 * j + r := ⟨i / 17, i % 17, by omega, by omega⟩
  rcases (by omega : r < 8 ∨ r = 8 ∨ 8 < r) with h8 | rfl | h8
  · have := (hread (2 * j) (by omega)).1 r (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this
  · by_cases hB : 2 * j + 1 < B
    · have hLo := (hread (2 * j) (by omega)).1 8 (by omega)
      have hHi := (hread (2 * j + 1) hB).2 (by omega)
      rw [chainWord, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * j / 2 = j by omega] at hLo
      rw [chainWord, ite_eq_left (by omega), show (2 * j + 1) / 2 = j by omega] at hHi
      rw [← hs j hB, limb_add, hLo, zero_add, mul_comm, Value.eq_ofLimbs (H j), Value.ofLimbs_mul_y,
        Value.ofLimbs_limb2, hHi]
    · have := (hread (2 * j) (by omega)).1 8 (by omega)
      rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this
  · have := (hread (2 * j + 1) (by omega)).1 (r - 8) (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega),
      show 17 * (2 * j + 1) / 2 + (r - 8) = 17 * j + r by omega] at this

end

end LeanVM.Core
