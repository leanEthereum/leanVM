/-
  LeanVM.Guest.B1.Pcs.TailRef

  `pcs_keccak_tail` and `pcs_shake_tail`: their reference functions and the state they leave.
-/

module

public import LeanVM.Guest.B1.Pcs.HashChain
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The last blocks of a claim's and a statement's hashes, from their source

After the pairs of whole blocks (`pcs_absorb`), a hash is finished by a tail specialized on
`sel = j + 9 odd`: one whole block if `odd`, then the last block, which reads the message's cells
`0` to `j` of that block, adds a word `pad` to cell `j` and the padding's last byte `0x80` to
cell `8` (`pcs_last_block`). The padding's first bytes are the caller's, in `pad`.

* `lastCells cs j odd pad`: the nine words the last block absorbs; `tailState S cells j odd pad`:
  the state a tail leaves from `S` over the cells `cells` after the pairs.
* `ktailRef j odd`: `pcs_keccak_tail`, two hashes that share the whole block, with the pads `pad0`
  and `pad1`; it returns the first's first two cells and the second's first. `stailRef j odd`:
  `pcs_shake_tail`, one hash; it returns its state's first three cells.
* **`ktailRef_sem`**, **`stailRef_sem`**: from a record holding `S`, their relations are `KTailM`
  and `STailM`, on `tailState`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref LeanVM.Guest.Memory
open LeanVM.Guest.B1.Digest LeanVM.Core.Value
open LeanVM.Core.Value.Keccak LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- `PCS_TAILS`: the tails' specializations, `sel = j + 9 odd` with `j < 9`. -/
abbrev pcsTails : ℕ := guest_const% PCS_TAILS

/-- The cell of the message's end within the last block, at the tail `sel`. -/
abbrev tailJ (sel : ℕ) : ℕ := sel % 9

/-- Whether the tail `sel` absorbs a whole block before the last. -/
abbrev tailOdd (sel : ℕ) : Bool := decide (9 ≤ sel)

/-! ## The words a tail absorbs -/

/-- Where the last block's first cell is among the cells after the pairs: cell `8` after a whole
block, whose last lane is that cell's low limb. -/
def tailOff (odd : Bool) : ℕ := if odd then 8 else 0

/-- The padding's last byte, `0x80` at byte `135` of a block: in its cell `8`, the high limb in
the odd layout. -/
def endWord (odd : Bool) : E := if odd then word 0 (2 ^ 63) else word (2 ^ 63) 0

/-- **The nine words the last block absorbs**: the cells `0` to `j` of `cs`, `pad` added to cell
`j`, and `endWord` to cell `8`. -/
def lastCells (cs : List E) (j : ℕ) (odd : Bool) (pad : E) : List E :=
  (List.range 9).map fun i =>
    (if i ≤ j then cs.getD i 0 else 0) + (if i = j then pad else 0) +
      (if i = 8 then endWord odd else 0)

theorem getD_lastCells (cs : List E) (j : ℕ) (odd : Bool) (pad : E) {i : ℕ} (hi : i < 9) :
    (lastCells cs j odd pad).getD i 0 = (if i ≤ j then cs.getD i 0 else 0) +
      (if i = j then pad else 0) + (if i = 8 then endWord odd else 0) :=
  getD_range_map _ hi

/-- The state before the last block: after the whole block of the cells, if `odd`. -/
def preState (S : KeccakState) (cells : List E) : Bool → KeccakState
  | true => absorbBlock S (blockBytes false cells)
  | false => S

/-- **The state a tail leaves** from `S`, over the cells `cells` after the pairs. -/
def tailState (S : KeccakState) (cells : List E) (j : ℕ) (odd : Bool) (pad : E) : KeccakState :=
  absorbBlock (preState S cells odd)
    (blockBytes odd (lastCells (cells.drop (tailOff odd)) j odd pad))

/-- **What a tail's `KECCAK`s ask of the words they read**: zero top limbs. -/
def TailTops (cells : List E) (j : ℕ) (odd : Bool) (pad : E) : Prop :=
  (odd = true → ∀ i < 9, (cells.getD i 0).limb 2 = 0) ∧
    ∀ i < 9, ((lastCells (cells.drop (tailOff odd)) j odd pad).getD i 0).limb 2 = 0

/-! ## The reference functions -/

/-- The names of a tail. -/
inductive TlName where
  | st | blk | pad0 | pad1
  /-- Read `r` of cell `i` of the record `st`. -/
  | s (r i : ℕ)
  /-- Read `r` of the message's cell `i`. -/
  | m (r i : ℕ)
  /-- Cell `c` of the state the whole block writes. -/
  | prev (c : ℕ)
  /-- Cell `c` the last block of hash `r` writes. -/
  | out (r c : ℕ)
  deriving DecidableEq

instance : Coded TlName where
  code
    | .st => 0
    | .blk => 1
    | .pad0 => 2
    | .pad1 => 3
    | .s r i => 8 * (16 * r + i) + 4
    | .m r i => 8 * (32 * r + i) + 5
    | .prev c => 8 * c + 6
    | .out r c => 8 * (16 * r + c) + 7

/-- The whole block's flags: the even layout, its state written in the odd one. -/
def wholeFlags : KeccakFlags := { outOdd := true, state := true }

/-- The last block of a Keccak-256 hash: the digest's first two cells. -/
def kLastFlags (odd : Bool) :
    KeccakFlags := if odd then { odd := true, two := true } else { two := true }

/-- The last block of SHAKE256: its state's thirteen cells, in the even layout. -/
def sLastFlags (odd : Bool) : KeccakFlags :=
  if odd then { odd := true, state := true } else { state := true }

/-- The state cell the last block's cell `i` continues: the whole block's output if `odd`, else
hash `h`'s read of the record. -/
def lastBase (odd : Bool) (h i : ℕ) : Tm TlName := if odd then .v (.prev i) else .v (.s h i)

/-- Hash `h`'s read of the last block's message cell `i`. -/
def lastMsg (odd : Bool) (h i : ℕ) : Tm TlName :=
  .v (.m (if odd then h + 1 else h) (tailOff odd + i))

/-- **`pcs_last_block`'s cell `i`**, hash `h`: the state's cell, the message's up to cell `j`, `pad`
at cell `j`, the padding's last byte at cell `8`. -/
def lastCellT (j : ℕ) (odd : Bool) (pad : Tm TlName) (h i : ℕ) : Tm TlName :=
  let v := lastBase odd h i
  let v := if i ≤ j then .add v (lastMsg odd h i) else v
  let v := if i = j then .add v pad else v
  if i = 8 then .add v (.const (endWord odd)) else v

/-- `pcs_last_block`'s reads, hash `h`: the record's rate cells unless `odd`, and the message's
cells up to `j`. -/
def lastLoads (j : ℕ) (odd : Bool) (h : ℕ) : List (Cmd TlName) :=
  unroll 0 9 fun i =>
    (if odd then [] else [.load (.v (.s h i)) (.v .st) i]) ++
      (if i ≤ j then [.load (lastMsg odd h i) (.v .blk) (tailOff odd + i)] else [])

/-- The capacity cell `9 + k` the last block of hash `h` reads. -/
def capT (odd : Bool) (h k : ℕ) : Tm TlName := if odd then .v (.prev (9 + k)) else .v (.s h (9 + k))

/-- The reads of the record's capacity cells, hash `h`, unless `odd`. -/
def capLoads (odd : Bool) (h : ℕ) : List (Cmd TlName) :=
  if odd then [] else unroll 0 4 fun k => [.load (.v (.s h (9 + k))) (.v .st) (9 + k)]

/-- The two zero value slots. -/
def zeros4 : List (Tm TlName) := List.replicate 4 (.const 0)

/-- The last block's seventeen read cells, hash `h`. -/
def lastIns (j : ℕ) (odd : Bool) (pad : Tm TlName) (h : ℕ) : List (Tm TlName) :=
  (List.range 9).map (lastCellT j odd pad h) ++ (List.range 4).map (capT odd h) ++ zeros4

/-- **The whole block before the last**: the record's cells and the message's first nine read, one
`KECCAK` of their sums writing its state in the odd layout. -/
def wholeBlock : List (Cmd TlName) :=
  unroll 0 9 (fun i => [.load (.v (.s 0 i)) (.v .st) i, .load (.v (.m 0 i)) (.v .blk) i]) ++
    unroll 0 4 (fun k => [.load (.v (.s 0 (9 + k))) (.v .st) (9 + k)]) ++
    [.keccak ((List.range 9).map (fun i => .add (.v (.s 0 i)) (.v (.m 0 i))) ++
        (List.range 4).map (fun k => .v (.s 0 (9 + k))) ++ zeros4)
      ((List.range 13).map fun c => .v (.prev c)) wholeFlags]

/-- **`pcs_keccak_tail(st, blk, pad0, pad1, sel)`** at `sel = j + 9 odd`. -/
def ktailRef (j : ℕ) (odd : Bool) : Func TlName where
  params := [.st, .blk, .pad0, .pad1]
  body := (if odd then wholeBlock else []) ++ lastLoads j odd 0 ++ lastLoads j odd 1 ++
    capLoads odd 0 ++
    [.keccak (lastIns j odd (.v .pad0) 0) [.v (.out 0 0), .v (.out 0 1)] (kLastFlags odd)] ++
    capLoads odd 1 ++
    [.keccak (lastIns j odd (.v .pad1) 1) [.v (.out 1 0), .v (.out 1 1)] (kLastFlags odd)]
  rets := [.v (.out 0 0), .v (.out 0 1), .v (.out 1 0)]

/-- **`pcs_shake_tail(st, blk, pad, sel)`** at `sel = j + 9 odd`. -/
def stailRef (j : ℕ) (odd : Bool) : Func TlName where
  params := [.st, .blk, .pad0]
  body := (if odd then wholeBlock else []) ++ lastLoads j odd 0 ++ capLoads odd 0 ++
    [.keccak (lastIns j odd (.v .pad0) 0) ((List.range 13).map fun c => .v (.out 0 c))
      (sLastFlags odd)]
  rets := [.v (.out 0 0), .v (.out 0 1), .v (.out 0 2)]

/-! ## The commands at a valuation -/

theorem wholeBlock_iff (ρ : TlName → E) :
    Cmd.SatList rd ρ wholeBlock ↔
      (∀ i < 9, LoadHolds rd (ρ .st) i (ρ (.s 0 i)) ∧ LoadHolds rd (ρ .blk) i (ρ (.m 0 i))) ∧
        (∀ k < 4, LoadHolds rd (ρ .st) (9 + k) (ρ (.s 0 (9 + k)))) ∧
        KeccakWords (blockWords (fun i => ρ (.s 0 i) + ρ (.m 0 i)) fun k => ρ (.s 0 (9 + k)))
          ((List.range 13).map fun c => ρ (.prev c)) wholeFlags := by
  simp only [wholeBlock, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true, Cmd.Sat, Tm.eval, Nat.zero_le, true_implies, List.map_append, List.map_map, zeros4,
    List.map_replicate, blockWords, and_assoc]
  rfl

theorem lastLoads_iff (ρ : TlName → E) (j : ℕ) (odd : Bool) (h : ℕ) :
    Cmd.SatList rd ρ (lastLoads j odd h) ↔
      ∀ i < 9, (odd = false → LoadHolds rd (ρ .st) i (ρ (.s h i))) ∧
        (i ≤ j → LoadHolds rd (ρ .blk) (tailOff odd + i)
          (ρ (.m (if odd then h + 1 else h) (tailOff odd + i)))) := by
  simp only [lastLoads, Cmd.satList_unroll, Cmd.satList_append, Nat.zero_le, true_implies]
  refine forall_congr' fun i => forall_congr' fun _ => and_congr ?_ ?_
  · cases odd <;> simp [Cmd.SatList, Cmd.Sat, Tm.eval]
  · by_cases hij : i ≤ j <;> simp [hij, Cmd.SatList, Cmd.Sat, Tm.eval, lastMsg]

theorem capLoads_iff (ρ : TlName → E) (odd : Bool) (h : ℕ) :
    Cmd.SatList rd ρ (capLoads odd h) ↔
      (odd = false → ∀ k < 4, LoadHolds rd (ρ .st) (9 + k) (ρ (.s h (9 + k)))) := by
  cases odd <;>
    simp [capLoads, Cmd.satList_unroll, Cmd.SatList, Cmd.Sat, Tm.eval]

theorem lastCellT_eval (ρ : TlName → E) (j : ℕ) (odd : Bool) (pad : Tm TlName) (h i : ℕ) :
    (lastCellT j odd pad h i).eval ρ = (lastBase odd h i).eval ρ +
      ((if i ≤ j then (lastMsg odd h i).eval ρ else 0) + (if i = j then pad.eval ρ else 0) +
        (if i = 8 then endWord odd else 0)) := by
  unfold lastCellT
  by_cases h3 : i = 8
  · subst h3
    by_cases h2 : 8 = j
    · subst h2
      simp [Tm.eval, add_assoc]
    · by_cases h1 : 8 ≤ j <;> simp [h1, h2, Tm.eval, add_assoc]
  · by_cases h2 : i = j
    · subst h2
      simp [h3, Tm.eval, add_assoc]
    · by_cases h1 : i ≤ j <;> simp [h1, h2, h3, Tm.eval]

theorem lastIns_eval (ρ : TlName → E) (j : ℕ) (odd : Bool) (pad : Tm TlName) (h : ℕ) :
    (lastIns j odd pad h).map (Tm.eval ρ) =
      blockWords (fun i => (lastCellT j odd pad h i).eval ρ) fun k => (capT odd h k).eval ρ := by
  simp only [lastIns, blockWords, zeros4, List.map_append, List.map_map, List.map_replicate]
  rfl

theorem kLastFlags_odd (odd : Bool) : (kLastFlags odd).odd = odd := by cases odd <;> rfl

theorem sLastFlags_odd (odd : Bool) : (sLastFlags odd).odd = odd := by cases odd <;> rfl

/-- **The last block of hash `h`**, its state cells those of `S'` and its message cells `cs`:
`lastCells` has zero top limbs, and the output cells are those of `absorbBlock`. -/
theorem lastBlock_iff {ρ : TlName → E} {j : ℕ} {odd : Bool} {pad : Tm TlName} {h : ℕ}
    {S' : KeccakState} {cs : List E}
    (hbase : ∀ i < 13, (if odd then ρ (.prev i) else ρ (.s h i)) = cellN S' odd i)
    (hmsg : ∀ i ≤ j, ρ (.m (if odd then h + 1 else h) (tailOff odd + i)) = cs.getD i 0)
    (outs : List E) {flags : KeccakFlags} (hv : flags.val = false) (ho : flags.odd = odd) :
    KeccakWords ((lastIns j odd pad h).map (Tm.eval ρ)) outs flags ↔
      outs.length = keccakOutCount flags ∧
        (∀ i < 9, ((lastCells cs j odd (pad.eval ρ)).getD i 0).limb 2 = 0) ∧
        KeccakWrites flags (absorbBlock S' (blockBytes odd (lastCells cs j odd (pad.eval ρ))))
          outs := by
  subst ho
  have hb : ∀ i < 13, (lastBase flags.odd h i).eval ρ = cellN S' flags.odd i := fun i hi => by
    rw [← hbase i hi, lastBase]
    cases flags.odd <;> rfl
  rw [lastIns_eval]
  refine keccakWords_block hv (fun c hc => ?_) (fun k hk => ?_) outs
  · rw [lastCellT_eval, hb c (by omega), getD_lastCells _ _ _ _ hc]
    by_cases hcj : c ≤ j
    · rw [ite_pos' hcj, ite_pos' hcj, lastMsg, Tm.eval, hmsg c hcj]
    · rw [ite_neg' hcj, ite_neg' hcj]
  · rw [← hbase (9 + k) (by omega), capT]
    cases flags.odd <;> rfl

/-- **The whole block**, the record's cells those of `S` and the message's those of `cells`: the
cells have zero top limbs, and the block writes the state after them in the odd layout. -/
theorem wholeKeccak_iff {ρ : TlName → E} {S : KeccakState} {cells : List E}
    (hs : ∀ i < 13, ρ (.s 0 i) = cellN S false i) (hm : ∀ i < 9, ρ (.m 0 i) = cells.getD i 0) :
    KeccakWords (blockWords (fun i => ρ (.s 0 i) + ρ (.m 0 i)) fun k => ρ (.s 0 (9 + k)))
        ((List.range 13).map fun c => ρ (.prev c)) wholeFlags ↔
      (∀ i < 9, (cells.getD i 0).limb 2 = 0) ∧
        ∀ c < 13, ρ (.prev c) = cellN (absorbBlock S (blockBytes false cells)) true c := by
  refine (keccakWords_block (flags := wholeFlags) (S := S) (blk := cells) rfl
    (fun c hc => by rw [hs c (by omega), hm c hc]; rfl) (fun k hk => hs _ (by omega)) _).trans ?_
  rw [keccakWrites_range (flags := wholeFlags) rfl rfl]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨by simp [wholeFlags, keccakOutCount,
    KeccakFlagBits.written], h.1, h.2⟩⟩

/-! ## What the reads and the whole block establish -/

/-- **The reads of `nh` hashes and the whole block**, from a record holding `S`: the cells after
the pairs, the state cells the last blocks continue and their message cells. -/
theorem tail_pre {ρ : TlName → E} {j : ℕ} (hj : j ≤ 8) {odd : Bool} {S : KeccakState}
    (hS : RecState rd (ρ .st) S) {nh : ℕ} (hnh : 0 < nh)
    (hwhole : odd = true → Cmd.SatList rd ρ wholeBlock)
    (hloads : ∀ h < nh, Cmd.SatList rd ρ (lastLoads j odd h))
    (hcaps : ∀ h < nh, Cmd.SatList rd ρ (capLoads odd h)) :
    ∃ cells : List E, cells.length = tailOff odd + j + 1 ∧ ReadsAt rd (ρ .blk) cells ∧
      (odd = true → ∀ i < 9, (cells.getD i 0).limb 2 = 0) ∧
      (∀ h < nh, ∀ i < 13,
        (if odd then ρ (.prev i) else ρ (.s h i)) = cellN (preState S cells odd) odd i) ∧
      ∀ h < nh, ∀ i ≤ j, ρ (.m (if odd then h + 1 else h) (tailOff odd + i)) =
        (cells.drop (tailOff odd)).getD i 0 := by
  -- The word of the message's cell `i`, as the first hash read it.
  let W : ℕ → E := fun i =>
    if odd = true ∧ i < 8 then ρ (.m 0 i) else ρ (.m (if odd then 1 else 0) i)
  have hl0 := (lastLoads_iff ρ j odd 0).mp (hloads 0 hnh)
  have hW : ∀ i < tailOff odd + j + 1, LoadHolds rd (ρ .blk) i (W i) := fun i hi => by
    cases odd with
    | false =>
      have := (hl0 i (by simp [tailOff] at hi; omega)).2 (by simp [tailOff] at hi; omega)
      simpa [W, tailOff] using this
    | true =>
      by_cases h8 : i < 8
      · simpa [W, h8] using (((wholeBlock_iff ρ).mp (hwhole rfl)).1 i (by omega)).2
      · have h8' : 8 + (i - 8) = i := by omega
        have := (hl0 (i - 8) (by simp [tailOff] at hi; omega)).2 (by simp [tailOff] at hi; omega)
        simp only [tailOff, ↓reduceIte, h8'] at this
        simpa [W, h8] using this
  obtain ⟨cells, hcl, hcg⟩ : ∃ cells : List E, cells.length = tailOff odd + j + 1 ∧
      ∀ i < tailOff odd + j + 1, cells.getD i 0 = W i :=
    ⟨(List.range (tailOff odd + j + 1)).map W, by simp, fun i hi => getD_range_map W hi⟩
  have hrd : ReadsAt rd (ρ .blk) cells := fun i hi => by
    rw [← List.getD_eq_getElem _ 0, hcg i (hcl ▸ hi)]
    exact hW i (hcl ▸ hi)
  have hread : ∀ (r i : ℕ), i < tailOff odd + j + 1 → LoadHolds rd (ρ .blk) i (ρ (.m r i)) →
      ρ (.m r i) = cells.getD i 0 := fun r i hi hld => by
    rw [hcg i hi]
    exact loadHolds_unique hld (hW i hi)
  have hwk : odd = true → (∀ i < 9, (cells.getD i 0).limb 2 = 0) ∧
      ∀ c < 13, ρ (.prev c) = cellN (absorbBlock S (blockBytes false cells)) true c := by
    rintro rfl
    have hw := (wholeBlock_iff ρ).mp (hwhole rfl)
    refine (wholeKeccak_iff (fun i hi => ?_)
      (fun i hi => hread 0 i (by simp [tailOff]; omega) (hw.1 i hi).2)).mp hw.2.2
    by_cases h9 : i < 9
    · exact hS.load_eq hi (hw.1 i h9).1
    · have h9' : 9 + (i - 9) = i := by omega
      have := hw.2.1 (i - 9) (by omega)
      rw [h9'] at this
      exact hS.load_eq hi this
  refine ⟨cells, hcl, hrd, fun ho => (hwk ho).1, fun h hh i hi => ?_, fun h hh i hi => ?_⟩
  · cases odd with
    | false =>
      have hl := (lastLoads_iff ρ j false h).mp (hloads h hh)
      have hc := (capLoads_iff ρ false h).mp (hcaps h hh) rfl
      by_cases h9 : i < 9
      · simpa [preState] using hS.load_eq hi ((hl i h9).1 rfl)
      · have h9' : 9 + (i - 9) = i := by omega
        have := hc (i - 9) (by omega)
        rw [h9'] at this
        simpa [preState] using hS.load_eq hi this
    | true => simpa [preState] using (hwk rfl).2 i hi
  · have hl := (lastLoads_iff ρ j odd h).mp (hloads h hh)
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    exact hread _ _ (by omega) ((hl i (by omega)).2 hi)

/-- The honest valuation of a tail's names: the record's cells those of `S`, the message's those
of `cells`, the whole block's output those of `S1` in the odd layout, hash `r`'s those of `T r`. -/
def tlVal (st blk pad0 pad1 : E) (S S1 : KeccakState) (cells : List E) (T : ℕ → KeccakState) :
    TlName → E
  | .st => st
  | .blk => blk
  | .pad0 => pad0
  | .pad1 => pad1
  | .s _ i => cellN S false i
  | .m _ i => cells.getD i 0
  | .prev c => cellN S1 true c
  | .out r c => cellN (T r) false c

/-- **The honest valuation satisfies the reads and the whole block.** -/
theorem tail_pre_of {st blk pad0 pad1 : E} {S : KeccakState} {cells : List E} {j : ℕ} {odd : Bool}
    (T : ℕ → KeccakState) (hS : RecState rd st S) (hl : cells.length = tailOff odd + j + 1)
    (hrd : ReadsAt rd blk cells) (ht : odd = true → ∀ i < 9, (cells.getD i 0).limb 2 = 0) :
    let ρ := tlVal st blk pad0 pad1 S (absorbBlock S (blockBytes false cells)) cells T
    (odd = true → Cmd.SatList rd ρ wholeBlock) ∧ (∀ h, Cmd.SatList rd ρ (lastLoads j odd h)) ∧
      ∀ h, Cmd.SatList rd ρ (capLoads odd h) := by
  intro ρ
  have hld : ∀ i < tailOff odd + j + 1, LoadHolds rd blk i (cells.getD i 0) := fun i hi => by
    have := hrd i (by omega)
    rwa [← List.getD_eq_getElem _ 0] at this
  refine ⟨?_, fun h => (lastLoads_iff ρ j odd h).mpr fun i hi => ⟨fun _ => hS.load (by omega),
    fun hij => hld _ (by omega)⟩, fun h => (capLoads_iff ρ odd h).mpr fun _ k hk =>
        hS.load (by omega)⟩
  rintro rfl
  refine (wholeBlock_iff ρ).mpr ⟨fun i hi => ⟨hS.load (by omega), hld i (by simp [tailOff]; omega)⟩,
    fun k hk => hS.load (by omega), ?_⟩
  exact (wholeKeccak_iff (S := S) (cells := cells) (fun i hi => rfl) (fun i hi => rfl)).mpr
    ⟨ht rfl, fun c hc => rfl⟩

/-! ## The tails' meanings -/

/-- **`pcs_keccak_tail`'s meaning at `sel = j + 9 odd`**, from a record holding `S`: the cells after
the pairs at `blk`, up to the last block's cell `j`, and the first two cells of the state the tail
leaves with `pad0`, then the first of the state it leaves with `pad1`. -/
def KTailM (j : ℕ) (odd : Bool) (rd : Reader) (S : KeccakState) (blk pad0 pad1 : E)
    (rets : List E) : Prop :=
  ∃ cells : List E, cells.length = tailOff odd + j + 1 ∧ ReadsAt rd blk cells ∧
    TailTops cells j odd pad0 ∧ TailTops cells j odd pad1 ∧
    rets = [cellN (tailState S cells j odd pad0) false 0,
        cellN (tailState S cells j odd pad0) false 1,
      cellN (tailState S cells j odd pad1) false 0]

/-- **`pcs_shake_tail`'s meaning at `sel = j + 9 odd`**, from a record holding `S`: the cells after
the pairs at `blk`, and the first three cells of the state the tail leaves with `pad`. -/
def STailM (j : ℕ) (odd : Bool) (rd : Reader) (S : KeccakState) (blk pad : E) (rets : List E) :
    Prop :=
  ∃ cells : List E, cells.length = tailOff odd + j + 1 ∧ ReadsAt rd blk cells ∧
    TailTops cells j odd pad ∧
    rets = [cellN (tailState S cells j odd pad) false 0,
        cellN (tailState S cells j odd pad) false 1,
      cellN (tailState S cells j odd pad) false 2]

theorem kLastFlags_writes (odd : Bool) (O : KeccakState) (y0 y1 : E) :
    KeccakWrites (kLastFlags odd) O [y0, y1] ↔ y0 = cellN O false 0 ∧ y1 = cellN O false 1 := by
  cases odd <;> exact keccakWrites_two rfl rfl

theorem sLastFlags_writes (odd : Bool) (O : KeccakState) (F : ℕ → E) :
    KeccakWrites (sLastFlags odd) O ((List.range 13).map F) ↔ ∀ c < 13, F c = cellN O false c := by
  cases odd <;> exact keccakWrites_range rfl rfl O F

/-- `ktailRef`'s commands at a valuation. -/
private theorem ktail_body_iff (ρ : TlName → E) (j : ℕ) (odd : Bool) :
    Cmd.SatList rd ρ (ktailRef j odd).body ↔
      (odd = true → Cmd.SatList rd ρ wholeBlock) ∧ Cmd.SatList rd ρ (lastLoads j odd 0) ∧
        Cmd.SatList rd ρ (lastLoads j odd 1) ∧ Cmd.SatList rd ρ (capLoads odd 0) ∧
        KeccakWords ((lastIns j odd (.v .pad0) 0).map (Tm.eval ρ)) [ρ (.out 0 0), ρ (.out 0 1)]
          (kLastFlags odd) ∧ Cmd.SatList rd ρ (capLoads odd 1) ∧
        KeccakWords ((lastIns j odd (.v .pad1) 1).map (Tm.eval ρ)) [ρ (.out 1 0), ρ (.out 1 1)]
          (kLastFlags odd) := by
  simp only [ktailRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    List.map_cons, List.map_nil, Tm.eval, and_assoc]
  cases odd <;> simp [Cmd.SatList]

/-- **`ktailRef`'s relation is `KTailM`**, from a record holding `S`. -/
theorem ktailRef_sem {j : ℕ} (hj : j ≤ 8) (odd : Bool) {st blk pad0 pad1 : E} {S : KeccakState}
    (hS : RecState rd st S) (rets : List E) :
    (ktailRef j odd).Sem rd [st, blk, pad0, pad1] rets ↔ KTailM j odd rd S blk pad0 pad1 rets := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [ktailRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    obtain ⟨hwhole, hl0, hl1, hc0, hk0, hc1, hk1⟩ := (ktail_body_iff ρ j odd).mp hb
    obtain ⟨cells, hlen, hrd, htop, hbase, hmsg⟩ := tail_pre hj hS (nh := 2) (by decide) hwhole
      (fun h hh => by obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
                      exacts [hl0, hl1])
      (fun h hh => by obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
                      exacts [hc0, hc1])
    obtain ⟨-, ht0, hw0⟩ := (lastBlock_iff (hbase 0 (by decide)) (hmsg 0 (by decide)) _
      (by cases odd <;> rfl) (kLastFlags_odd odd)).mp hk0
    obtain ⟨-, ht1, hw1⟩ := (lastBlock_iff (hbase 1 (by decide)) (hmsg 1 (by decide)) _
      (by cases odd <;> rfl) (kLastFlags_odd odd)).mp hk1
    rw [kLastFlags_writes] at hw0 hw1
    refine ⟨cells, hlen, hrd, ⟨htop, ht0⟩, ⟨htop, ht1⟩, ?_⟩
    simp only [ktailRef, List.map_cons, List.map_nil, Tm.eval, hw0.1, hw0.2, hw1.1]
    rfl
  · rintro ⟨cells, hlen, hrd, ⟨htop, ht0⟩, ⟨-, ht1⟩, rfl⟩
    let T : ℕ → KeccakState := fun r =>
      if r = 0 then tailState S cells j odd pad0 else tailState S cells j odd pad1
    obtain ⟨hwhole, hloads, hcaps⟩ := tail_pre_of (pad0 := pad0) (pad1 := pad1) T hS hlen hrd htop
    refine ⟨_, rfl,
        (ktail_body_iff _ j odd).mpr ⟨hwhole, hloads 0, hloads 1, hcaps 0, ?_, hcaps 1, ?_⟩, rfl⟩
    · refine (lastBlock_iff (S' := preState S cells odd) (cs := cells.drop (tailOff odd))
        (fun i hi => ?_) (fun i hi => ?_) _ (by cases odd <;> rfl) (kLastFlags_odd odd)).mpr
        ⟨by cases odd <;> rfl, ht0, (kLastFlags_writes ..).mpr ⟨rfl, rfl⟩⟩
      · cases odd <;> rfl
      · simp [tlVal, List.getD_eq_getElem?_getD, List.getElem?_drop]
    · refine (lastBlock_iff (S' := preState S cells odd) (cs := cells.drop (tailOff odd))
        (fun i hi => ?_) (fun i hi => ?_) _ (by cases odd <;> rfl) (kLastFlags_odd odd)).mpr
        ⟨by cases odd <;> rfl, ht1, (kLastFlags_writes ..).mpr ⟨rfl, rfl⟩⟩
      · cases odd <;> rfl
      · simp [tlVal, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `stailRef`'s commands at a valuation. -/
private theorem stail_body_iff (ρ : TlName → E) (j : ℕ) (odd : Bool) :
    Cmd.SatList rd ρ (stailRef j odd).body ↔
      (odd = true → Cmd.SatList rd ρ wholeBlock) ∧ Cmd.SatList rd ρ (lastLoads j odd 0) ∧
        Cmd.SatList rd ρ (capLoads odd 0) ∧
        KeccakWords ((lastIns j odd (.v .pad0) 0).map (Tm.eval ρ))
          ((List.range 13).map fun c => ρ (.out 0 c)) (sLastFlags odd) := by
  simp only [stailRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat,
    List.map_map, and_assoc]
  cases odd <;> simp [Cmd.SatList, Function.comp_def, Tm.eval]

/-- **`stailRef`'s relation is `STailM`**, from a record holding `S`. -/
theorem stailRef_sem {j : ℕ} (hj : j ≤ 8) (odd : Bool) {st blk pad : E} {S : KeccakState}
    (hS : RecState rd st S) (rets : List E) :
    (stailRef j odd).Sem rd [st, blk, pad] rets ↔ STailM j odd rd S blk pad rets := by
  constructor
  · rintro ⟨ρ, hp, hb, rfl⟩
    simp only [stailRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨hwhole, hl0, hc0, hk0⟩ := (stail_body_iff ρ j odd).mp hb
    obtain ⟨cells, hlen, hrd, htop, hbase, hmsg⟩ := tail_pre hj hS (nh := 1) (by decide) hwhole
      (fun h hh => by obtain rfl : h = 0 := by omega
                      exact hl0)
      (fun h hh => by obtain rfl : h = 0 := by omega
                      exact hc0)
    obtain ⟨-, ht0, hw0⟩ := (lastBlock_iff (hbase 0 (by decide)) (hmsg 0 (by decide)) _
      (by cases odd <;> rfl) (sLastFlags_odd odd)).mp hk0
    rw [sLastFlags_writes] at hw0
    refine ⟨cells, hlen, hrd, ⟨htop, ht0⟩, ?_⟩
    simp only [stailRef, List.map_cons, List.map_nil, Tm.eval, hw0 0 (by decide), hw0 1 (by decide),
      hw0 2 (by decide)]
    rfl
  · rintro ⟨cells, hlen, hrd, ⟨htop, ht0⟩, rfl⟩
    obtain ⟨hwhole, hloads, hcaps⟩ := tail_pre_of (pad0 := pad) (pad1 := 0)
      (fun _ => tailState S cells j odd pad) hS hlen hrd htop
    refine ⟨_, rfl, (stail_body_iff _ j odd).mpr ⟨hwhole, hloads 0, hcaps 0, ?_⟩, rfl⟩
    refine (lastBlock_iff (S' := preState S cells odd) (cs := cells.drop (tailOff odd))
      (fun i hi => ?_) (fun i hi => ?_) _ (by cases odd <;> rfl) (sLastFlags_odd odd)).mpr
      ⟨by cases odd <;> simp [sLastFlags, keccakOutCount, KeccakFlagBits.written], ht0,
        (sLastFlags_writes ..).mpr fun c hc => rfl⟩
    · cases odd <;> rfl
    · simp [tlVal, List.getD_eq_getElem?_getD, List.getElem?_drop]

end
end LeanVM.Guest.B1.Pcs
