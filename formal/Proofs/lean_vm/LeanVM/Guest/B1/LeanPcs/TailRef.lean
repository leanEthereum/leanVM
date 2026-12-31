/-
  LeanVM.Guest.B1.LeanPcs.TailRef

  `lean_pcs_shake_tail`: its reference function and the state it leaves.
-/

module

public import LeanVM.Guest.B1.LeanPcs.HashChain
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Data.List.GetD

/-!
# The last block of a hash, from its source

After the pairs of whole blocks (`lean_pcs_absorb`), a hash is finished by a tail specialized on
`sel = j + 9 odd`: one whole block if `odd`, then the last block, which reads the message's cells
`0` to `j` of that block, adds the caller's word `pad`, the padding's first bytes, to cell `j` and
the padding's last byte `0x80` to cell `8` (`lean_pcs_last_block`). The two blocks read a half each of the
cell they share, two hinted words. `stailRef j odd` is the tail's reference function: one chain of `KECCAK`s over
`tailCells` (`Digest.ChainR`), which is `STailM` (`stailRef_sem`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- `LEAN_PCS_TAILS`: the tails' specializations, `sel = j + 9 odd` with `j < 9`. -/
abbrev leanPcsTails : ℕ := guest_const% LEAN_PCS_TAILS

/-- The cell of the message's end within the last block, at the tail `sel`. -/
abbrev tailJ (sel : ℕ) : ℕ := sel % 9

/-- Whether the tail `sel` absorbs a whole block before the last. -/
abbrev tailOdd (sel : ℕ) : Bool := decide (9 ≤ sel)

/-! ## The words a tail absorbs -/

/-- Where the last block's first cell is among the cells after the pairs: cell `8` after a whole
block, whose last lane is that cell's low limb. -/
def tailOff (odd : Bool) : ℕ := if odd then 8 else 0

/-- The blocks a tail absorbs: a whole one if `odd`, then the last. -/
def tailBlocks (odd : Bool) : ℕ := if odd then 2 else 1

/-- The padding's last byte, `0x80` at byte `135` of a block: in its cell `8`, the high limb in
the odd layout. -/
def endWord (odd : Bool) : E := if odd then word 0 (2 ^ 63) else word (2 ^ 63) 0

/-- **The cells a tail absorbs**, to the end of its last block: the message's, up to the last block's cell `j`, `pad`
added to that cell, and `endWord` to the last block's cell `8`. -/
def tailCells (cs : List E) (j : ℕ) (odd : Bool) (pad : E) : List E :=
  (List.range (tailOff odd + 9)).map fun i =>
    (if i ≤ tailOff odd + j then cs.getD i 0 else 0) + (if i = tailOff odd + j then pad else 0) +
      (if i = tailOff odd + 8 then endWord odd else 0)

theorem getD_tailCells (cs : List E) (j : ℕ) (odd : Bool) (pad : E) {i : ℕ} (hi : i < tailOff odd + 9) :
    (tailCells cs j odd pad).getD i 0 = (if i ≤ tailOff odd + j then cs.getD i 0 else 0) +
      (if i = tailOff odd + j then pad else 0) + (if i = tailOff odd + 8 then endWord odd else 0) :=
  List.getD_map_range _ hi

theorem getD_tailCells_of_le (cs : List E) (j : ℕ) (odd : Bool) (pad : E) {i : ℕ} (hi : tailOff odd + 9 ≤ i) :
    (tailCells cs j odd pad).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [tailCells] using hi)]
  rfl

/-- **The state a tail leaves** from `S`, over the cells `cells` after the pairs. -/
def tailState (S : KeccakState) (cells : List E) (j : ℕ) (odd : Bool) (pad : E) : KeccakState :=
  absorbChunks (tailBlocks odd) S (cellsBytes (tailCells cells j odd pad))

/-- **What a tail's `KECCAK`s ask of the words they read**: the cells' top limbs are zero, and so is the high half of the
last block's cell `8` where the block ends in its middle. -/
def TailTops (cells : List E) (j : ℕ) (odd : Bool) (pad : E) : Prop :=
  (∀ i, ((tailCells cells j odd pad).getD i 0).limb 2 = 0) ∧
    (odd = false → ((tailCells cells j odd pad).getD 8 0).limb 1 = 0)

/-! ## The reference function -/

/-- The names of a tail. -/
inductive TlName where
  | st | blk | pad
  /-- Cell `i` of the record `st`. -/
  | s (i : ℕ)
  /-- The message's cell `i`. -/
  | m (i : ℕ)
  /-- The halves, low then high, of the cell the whole block shares with the last. -/
  | half (i : ℕ)
  /-- Cell `c` of the state the whole block writes. -/
  | prev (c : ℕ)
  /-- Cell `c` the last block writes. -/
  | out (c : ℕ)
  deriving DecidableEq

instance : Coded TlName where
  code
    | .st => 0
    | .blk => 1
    | .pad => 2
    | .s i => 5 * i + 3
    | .m i => 5 * i + 4
    | .half i => 5 * i + 5
    | .prev c => 5 * c + 6
    | .out c => 5 * c + 7

/-- Word `c < 13` the whole block reads: the record's cell, plus the message's below the ninth, the shared one's low
half. -/
def wholeWord (c : ℕ) : Tm TlName :=
  if c < 8 then .add (.v (.s c)) (.v (.m c))
  else if c = 8 then .add (.v (.s 8)) (.v (.half 0))
  else .v (.s c)

/-- **`lean_pcs_last_block`'s word `c < 13`**: the state's cell, the message's up to cell `j`, `pad` at cell `j`, the
padding's last byte at cell `8`. After a whole block the first word is the shared cell's high half, where `pad` moves
from its cell's high limb to the word's low one. -/
def lastWord (j : ℕ) (odd : Bool) (c : ℕ) : Tm TlName :=
  let v : Tm TlName := if odd then .v (.prev c) else .v (.s c)
  let v := if c ≤ j then .add v (if odd ∧ c = 0 then .v (.half 1) else .v (.m (tailOff odd + c))) else v
  let v := if c = j then .add v (if odd ∧ c = 0 then .mul (.v .pad) (.const (word 1 0 1)) else .v .pad) else v
  if c = 8 then .add v (.const (endWord odd)) else v

/-- **The whole block before the last**: its message cells and the record read, the cell it shares with the last block
split into its halves, one `KECCAK` writing its state in the odd layout. -/
def wholeBlock : List (Cmd TlName) :=
  [.load (.v (.m 8)) (.v .blk) 8,
      .eq (.v (.m 8)) (.add (.v (.half 0)) (.mul (.const (word 0 1)) (.v (.half 1))))] ++
    unroll 0 8 (fun i => [.load (.v (.s i)) (.v .st) i, .load (.v (.m i)) (.v .blk) i]) ++
    unroll 8 13 (fun i => [.load (.v (.s i)) (.v .st) i]) ++
    [.keccak ((List.range 13).map wholeWord) ((List.range 13).map fun c => .v (.prev c))
      (absorbFlags (.state .even) 2 0)]

/-- `lean_pcs_last_block`'s reads after a whole block: the message's cells after the shared one, up to `j`. -/
def oddLoads (j : ℕ) : List (Cmd TlName) := unroll 1 (j + 1) fun i => [.load (.v (.m (8 + i))) (.v .blk) (8 + i)]

/-- The reads of a tail with no whole block: the record, and the message's cells up to `j`. -/
def evenLoads (j : ℕ) : List (Cmd TlName) :=
  unroll 0 9 (fun i => .load (.v (.s i)) (.v .st) i ::
    if i ≤ j then [.load (.v (.m i)) (.v .blk) i] else []) ++
    unroll 9 13 fun i => [.load (.v (.s i)) (.v .st) i]

/-- The last block's `KECCAK`. -/
def lastKeccak (j : ℕ) (odd : Bool) : Cmd TlName :=
  .keccak ((List.range 13).map (lastWord j odd)) ((List.range 13).map fun c => .v (.out c))
    (absorbFlags (.state .even) (tailBlocks odd) (tailBlocks odd - 1))

/-- **`lean_pcs_shake_tail(st, blk, pad, sel)`** at `sel = j + 9 odd`. -/
def stailRef (j : ℕ) (odd : Bool) : Func TlName where
  params := [.st, .blk, .pad]
  body := (if odd then wholeBlock ++ oddLoads j else evenLoads j) ++ [lastKeccak j odd]
  rets := [.v (.out 0), .v (.out 1), .v (.out 2)]

/-! ## The commands at a valuation -/

/-- Thirteen words, one by one. -/
private theorem range13_getD {l : List E} (hl : l.length = 13) : ((List.range 13).map fun c => l.getD c 0) = l :=
  List.ext_getElem (by simp [hl]) fun i _ h => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The words of a run of names. -/
private theorem map_names (ρ : TlName → E) (f : ℕ → TlName) :
    ((List.range 13).map fun c => Tm.v (f c)).map (Tm.eval ρ) = (List.range 13).map fun c => ρ (f c) := by
  simp [Tm.eval]

/-- **A tail's commands**: the record and the message's cells read, the whole block if `odd`, the last block. -/
private theorem stail_body_iff (ρ : TlName → E) {j : ℕ} (hj : j ≤ 8) (odd : Bool) :
    Cmd.SatList rd ρ (stailRef j odd).body ↔
      (∀ i < 13, LoadHolds rd (ρ .st) i (ρ (.s i))) ∧
        (∀ i < tailOff odd + j + 1, LoadHolds rd (ρ .blk) i (ρ (.m i))) ∧
        (odd = true → ρ (.half 0) + y * ρ (.half 1) = ρ (.m 8) ∧
          KeccakWords (((List.range 13).map wholeWord).map (Tm.eval ρ)) ((List.range 13).map fun c => ρ (.prev c))
            (absorbFlags (.state .even) 2 0)) ∧
        KeccakWords (((List.range 13).map (lastWord j odd)).map (Tm.eval ρ)) ((List.range 13).map fun c => ρ (.out c))
          (absorbFlags (.state .even) (tailBlocks odd) (tailBlocks odd - 1)) := by
  cases odd with
  | false =>
    simp only [stailRef, evenLoads, lastKeccak, Bool.false_eq_true, ↓reduceIte, Cmd.satList_append, Cmd.satList_unroll,
      Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, map_names, false_implies, true_and, tailOff]
    refine ⟨fun ⟨⟨h1, h2⟩, hk⟩ => ⟨fun i hi => ?_, fun i hi => ?_, hk⟩,
      fun ⟨h1, h2, hk⟩ => ⟨⟨fun i _ hi => ⟨h1 i (by omega), ?_⟩, fun i _ hi => h1 i hi⟩, hk⟩⟩
    · by_cases h9 : i < 9
      · exact (h1 i (Nat.zero_le _) h9).1
      · exact h2 i (by omega) hi
    · have := (h1 i (Nat.zero_le _) (by omega)).2
      rw [ite_eq_left (by omega)] at this
      exact this.1
    · split
      · exact ⟨h2 i (by omega), trivial⟩
      · trivial
  | true =>
    simp only [stailRef, wholeBlock, oddLoads, lastKeccak, ↓reduceIte, Cmd.satList_append, Cmd.satList_unroll,
      Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, map_names, true_implies, tailOff, Tm.eval, word_y]
    refine ⟨fun ⟨⟨⟨⟨⟨⟨h8, he⟩, h1⟩, h2⟩, hw⟩, h3⟩, hk⟩ => ⟨fun i hi => ?_, fun i hi => ?_, ⟨he.symm, hw⟩, hk⟩,
      fun ⟨h1, h2, ⟨he, hw⟩, hk⟩ => ⟨⟨⟨⟨⟨⟨h2 8 (by omega), he.symm⟩, fun i _ hi => ⟨h1 i (by omega), h2 i (by omega)⟩⟩,
        fun i _ hi => h1 i hi⟩, hw⟩, fun i _ hi => h2 (8 + i) (by omega)⟩, hk⟩⟩
    · by_cases h9 : i < 8
      · exact (h1 i (Nat.zero_le _) h9).1
      · exact h2 i (by omega) hi
    · rcases Nat.lt_trichotomy i 8 with h | rfl | h
      · exact (h1 i (Nat.zero_le _) h).2
      · exact h8
      · have := h3 (i - 8) (by omega) (by omega)
        rwa [show 8 + (i - 8) = i by omega] at this

/-- The word a tail's `pad` adds to the shared cell's high half. -/
def halfPad (j : ℕ) (pad : E) : E := if j = 0 then pad * y⁻¹ else 0

/-- `lastWord`'s value: the state's cell plus the message's word. -/
private theorem lastWord_eval (ρ : TlName → E) (j : ℕ) (odd : Bool) (c : ℕ) :
    (lastWord j odd c).eval ρ = (if odd then ρ (.prev c) else ρ (.s c)) +
      ((if c ≤ j then (if odd ∧ c = 0 then ρ (.half 1) else ρ (.m (tailOff odd + c))) else 0) +
        (if c = j then (if odd ∧ c = 0 then ρ .pad * y⁻¹ else ρ .pad) else 0) +
        (if c = 8 then endWord odd else 0)) := by
  unfold lastWord
  have hv : (if odd = true then Tm.v (TlName.prev c) else .v (.s c)).eval ρ = if odd then ρ (.prev c) else ρ (.s c) := by
    cases odd <;> rfl
  have hm : (if odd = true ∧ c = 0 then Tm.v (TlName.half 1) else .v (.m (tailOff odd + c))).eval ρ =
      if odd ∧ c = 0 then ρ (.half 1) else ρ (.m (tailOff odd + c)) := by split <;> rfl
  have hp : (if odd = true ∧ c = 0 then Tm.mul (.v .pad) (.const (word 1 0 1)) else .v .pad).eval ρ =
      if odd ∧ c = 0 then ρ .pad * y⁻¹ else ρ .pad := by split <;> simp [Tm.eval, word_y_inv]
  by_cases h1 : c ≤ j <;> by_cases h2 : c = j <;> by_cases h3 : c = 8 <;>
    simp only [h1, h2, h3, ↓reduceIte, Tm.eval, hv, hm, hp, add_zero, zero_add, add_assoc] <;>
    simp_all [Tm.eval, add_assoc]

section Chain

variable {ρ : TlName → E} {S : KeccakState} {cells : List E} {j : ℕ}

/-- The whole block reads the first words of a tail's chain. -/
private theorem whole_ins (hj : j ≤ 8) (hs : ∀ i < 13, ρ (.s i) = cellN S false i)
    (hm : ∀ i < 8 + j + 1, ρ (.m i) = cells.getD i 0) (hi : ℕ → E) (ws : ℕ → List E) :
    ((List.range 13).map wholeWord).map (Tm.eval ρ) =
      blockIns (stateCells S) (tailCells cells j true (ρ .pad)) (fun _ => ρ (.half 0)) hi 2 ws 0 := by
  rw [blockIns, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have hc := List.mem_range.mp hc
  rw [prevCell, ite_eq_left rfl, getD_stateCells S hc, ← hs c hc, Function.comp_apply, wholeWord]
  rcases Nat.lt_trichotomy c 8 with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left (by omega), chainWord, ite_eq_right (by omega), ite_eq_right (by omega), Tm.eval,
      Tm.eval, Tm.eval, show 17 * 0 / 2 + c = c by omega, getD_tailCells _ _ _ _ (by simp [tailOff]; omega), hm c (by omega)]
    simp only [tailOff, ↓reduceIte, show c ≤ 8 + j by omega, show ¬ c = 8 + j by omega, show ¬ c = 8 + 8 by omega,
      add_zero]
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    rfl

/-- The last block reads the last words of a tail's chain, the shared cell's high half with `pad` in it. -/
private theorem last_ins (hj : j ≤ 8) {odd : Bool} (hs : ∀ i < 13, ρ (.s i) = cellN S false i)
    (hm : ∀ i < tailOff odd + j + 1, ρ (.m i) = cells.getD i 0) (lo : ℕ → E) {ws : ℕ → List E}
    (hw : odd = true → ws 0 = (List.range 13).map fun c => ρ (.prev c)) :
    ((List.range 13).map (lastWord j odd)).map (Tm.eval ρ) =
      blockIns (stateCells S) (tailCells cells j odd (ρ .pad)) lo (fun _ => ρ (.half 1) + halfPad j (ρ .pad))
        (tailBlocks odd) ws (tailBlocks odd - 1) := by
  rw [blockIns, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  have hc := List.mem_range.mp hc
  rw [Function.comp_apply, lastWord_eval]
  refine congrArg₂ (· + ·) ?_ ?_
  · cases odd with
    | false => rw [prevCell, ite_eq_left (by rfl), getD_stateCells S hc]; exact hs c hc
    | true => rw [prevCell, ite_eq_right (by decide), show tailBlocks true - 1 - 1 = 0 from rfl, hw rfl, List.getD_map_range _ hc]; rfl
  by_cases h9 : c < 9
  swap
  · rw [ite_eq_right h9, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero, add_zero]
  rw [ite_eq_left h9]
  by_cases h0 : odd = true ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [chainWord, ite_eq_left ⟨rfl, rfl⟩, halfPad]
    by_cases hj0 : j = 0
    · simp [hj0]
    · simp [Ne.symm hj0, hj0]
  · have hcw : chainWord (tailCells cells j odd (ρ .pad)) lo (fun _ => ρ (.half 1) + halfPad j (ρ .pad)) (tailBlocks odd)
        (tailBlocks odd - 1) c = (tailCells cells j odd (ρ .pad)).getD (tailOff odd + c) 0 := by
      cases odd with
      | false => simp [chainWord, tailBlocks, tailOff]
      | true =>
        have : c ≠ 0 := fun h => h0 ⟨rfl, h⟩
        simp [chainWord, tailBlocks, tailOff, this]
    rw [hcw, getD_tailCells _ _ _ _ (by omega)]
    simp only [h0, ↓reduceIte, Nat.add_le_add_iff_left, Nat.add_left_cancel_iff]
    by_cases hcj : c ≤ j
    · rw [ite_eq_left hcj, ite_eq_left hcj, hm _ (by omega)]
    · rw [ite_eq_right hcj, ite_eq_right hcj]

/-- The halves sum to the shared cell exactly when they do with `pad` added to both, if the message ends there. -/
private theorem tail_split {pad lo hi : E} : lo + y * (hi + halfPad j pad) = (tailCells cells j true pad).getD 8 0 ↔
    lo + y * hi = cells.getD 8 0 := by
  have hy : y ≠ 0 := by simpa using y_ne_ofK 0
  have hp : y * halfPad j pad = if j = 0 then pad else 0 := by
    unfold halfPad
    split
    · rw [mul_left_comm, mul_inv_cancel₀ hy, mul_one]
    · exact mul_zero y
  have hc : (tailCells cells j true pad).getD 8 0 = cells.getD 8 0 + if j = 0 then pad else 0 := by
    rw [getD_tailCells _ _ _ _ (by decide)]
    simp [tailOff, eq_comm]
  rw [mul_add, ← add_assoc, hp, hc, add_left_inj]

end Chain

/-! ## The tail's meaning -/

/-- **`lean_pcs_shake_tail`'s meaning at `sel = j + 9 odd`**, from a record holding `S`: the cells
after the pairs at `blk`, and the first three cells of the state the tail leaves with `pad`. -/
def STailM (j : ℕ) (odd : Bool) (rd : Reader) (S : KeccakState) (blk pad : E) (rets : List E) :
    Prop :=
  ∃ cells : List E, cells.length = tailOff odd + j + 1 ∧ ReadsAt rd blk cells ∧
    TailTops cells j odd pad ∧
    rets = [cellN (tailState S cells j odd pad) false 0,
        cellN (tailState S cells j odd pad) false 1,
      cellN (tailState S cells j odd pad) false 2]

theorem tailBlocks_pos (odd : Bool) : 0 < tailBlocks odd := by cases odd <;> decide

/-- **What a tail's chain asks of its cells.** -/
theorem tailTops_of_chain {S : KeccakState} {cells : List E} {j : ℕ} {odd : Bool} {pad : E} {out : List E}
    (h : ChainR (stateCells S) (tailCells cells j odd pad) (tailBlocks odd) (.state .even) out) :
    TailTops cells j odd pad := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases hi : i < tailOff odd + 9
    · exact h.tops (InitR.stateCells S) (by cases odd <;> simp [tailBlocks, tailOff] at hi ⊢ <;> omega)
    · rw [getD_tailCells_of_le _ _ _ _ (by omega)]
      exact limb_zero 2
  · rintro rfl
    exact h.half_one (InitR.stateCells S)

/-- **`stailRef`'s relation is `STailM`**, from a record holding `S`. -/
theorem stailRef_sem {j : ℕ} (hj : j ≤ 8) (odd : Bool) {st blk pad : E} {S : KeccakState}
    (hS : RecState rd st S) (rets : List E) :
    (stailRef j odd).Sem rd [st, blk, pad] rets ↔ STailM j odd rd S blk pad rets := by
  have hB := tailBlocks_pos odd
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [stailRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨hs, hm, hwhole, hlast⟩ := (stail_body_iff ρ hj odd).mp hb
    have hs' : ∀ i < 13, ρ (.s i) = cellN S false i := fun i hi => hS.load_eq hi (hs i hi)
    let cells := (List.range (tailOff odd + j + 1)).map fun i => ρ (.m i)
    have hm' : ∀ i < tailOff odd + j + 1, ρ (.m i) = cells.getD i 0 := fun i hi =>
      (List.getD_map_range (fun i => ρ (.m i)) hi).symm
    have hch : ChainR (stateCells S) (tailCells cells j odd (ρ .pad)) (tailBlocks odd) (.state .even)
        ((List.range 13).map fun c => ρ (.out c)) := by
      refine ⟨fun _ => (List.range 13).map fun c => ρ (.prev c), fun _ => ρ (.half 0),
        fun _ => ρ (.half 1) + halfPad j (ρ .pad), fun i hi => ?_, fun k hk => ?_⟩
      · cases odd with
        | false => exact absurd hi (by simp [tailBlocks])
        | true =>
          obtain rfl : i = 0 := by simp only [tailBlocks, ↓reduceIte] at hi; omega
          exact tail_split.mpr ((hwhole rfl).1.trans (hm' 8 (by simp [tailOff]; omega)))
      · by_cases hk' : k + 1 = tailBlocks odd
        · obtain rfl : k = tailBlocks odd - 1 := by omega
          rw [ite_eq_left hk', ← last_ins hj hs' hm' _ fun _ => rfl]
          exact hlast
        · cases odd with
          | false => exact absurd hk (by simp [tailBlocks] at hk' ⊢; omega)
          | true =>
            obtain rfl : k = 0 := by simp only [tailBlocks, ↓reduceIte] at hk hk'; omega
            rw [ite_eq_right hk']
            exact whole_ins hj hs' hm' _ _ ▸ (hwhole rfl).2
    have hout := hch.stateFrom (InitR.stateCells S) hB
    refine ⟨cells, by simp [cells], fun i hi => ?_, tailTops_of_chain hch, ?_⟩
    · have hi' : i < tailOff odd + j + 1 := by simpa [cells] using hi
      rw [← List.getD_eq_getElem _ 0, ← hm' i hi']
      exact hm i hi'
    · have ho : ∀ c < 13, ρ (.out c) = cellN (tailState S cells j odd (ρ .pad)) false c := fun c hc => by
        have := hout ⟨c, hc⟩
        rwa [List.getD_map_range _ hc, ← cellN_fin] at this
      simp only [stailRef, List.map_cons, List.map_nil, Tm.eval, ho 0 (by decide), ho 1 (by decide), ho 2 (by decide)]
  · rintro ⟨cells, hlen, hrd, htop, rfl⟩
    have hch : ChainR (stateCells S) (tailCells cells j odd pad) (tailBlocks odd) (.state .even)
        (stateCells (tailState S cells j odd pad)) := by
      refine ChainR.of_stateFrom (InitR.stateCells S) (fun c hc => ?_) hB fun h2 => ?_
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
        rw [← List.getD_eq_getElem _ 0 hi]
        exact htop.1 i
      · cases odd with
        | false => exact wordHolds_eight (htop.1 8) (htop.2 rfl)
        | true => exact absurd h2 (by decide)
    obtain ⟨ws, lo, hi, hsp, hw⟩ := hch
    let ρ : TlName → E := fun
      | .st => st
      | .blk => blk
      | .pad => pad
      | .s i => cellN S false i
      | .m i => cells.getD i 0
      | .half i => if i = 0 then lo 0 else hi 0 + halfPad j pad
      | .prev c => (ws 0).getD c 0
      | .out c => cellN (tailState S cells j odd pad) false c
    have h2 : ∀ x : E, x + x = 0 := CharTwo.add_self_eq_zero
    have hh : ρ (.half 1) + halfPad j (ρ .pad) = hi 0 := by
      show hi 0 + halfPad j pad + halfPad j pad = hi 0
      rw [add_assoc, h2, add_zero]
    refine ⟨ρ, rfl, (stail_body_iff ρ hj odd).mpr ⟨fun i hi' => hS.load hi', fun i hi' => ?_, ?_, ?_⟩, rfl⟩
    · have := hrd i (by omega)
      rwa [← List.getD_eq_getElem _ 0] at this
    · rintro rfl
      refine ⟨tail_split.mp ((congrArg (lo 0 + y * ·) hh).trans (hsp 0 (by decide))), ?_⟩
      rw [whole_ins hj (fun _ _ => rfl) (fun _ _ => rfl) hi ws, blockIns_congr (lo' := lo) (hi' := hi) (ws' := ws) (by decide)
        (fun i hi' => by obtain rfl : i = 0 := by omega
                         exact ⟨rfl, rfl⟩) fun h => absurd rfl h]
      have h0 := hw 0 (by decide)
      rw [ite_eq_right (by decide)] at h0
      rwa [show ((List.range 13).map fun c => ρ (.prev c)) = ws 0 from range13_getD h0.2.1]
    · have h1 := hw (tailBlocks odd - 1) (by omega)
      rw [ite_eq_left (by omega)] at h1
      have hws : odd = true → ws 0 = (List.range 13).map fun c => ρ (.prev c) := by
        rintro rfl
        have h0 := hw 0 (by decide)
        rw [ite_eq_right (by decide)] at h0
        exact (range13_getD h0.2.1).symm
      rw [last_ins hj (fun _ _ => rfl) (fun _ _ => rfl) lo hws, blockIns_congr (lo' := lo) (hi' := hi) (ws' := ws) (by omega)
        (fun i hi' => by obtain rfl : i = 0 := by cases odd <;> simp only [tailBlocks, ↓reduceIte, Bool.false_eq_true] at hi' <;> omega
                         exact ⟨rfl, hh⟩) fun _ => rfl]
      rwa [show ((List.range 13).map fun c => ρ (.out c)) = stateCells (tailState S cells j odd pad) from
        (List.map_congr_left fun c hc => (getD_stateCells _ (List.mem_range.mp hc)).symm).trans
          (range13_getD (length_stateCells _))]

end
end LeanVM.Guest.B1.LeanPcs
