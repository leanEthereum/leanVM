/-
  LeanVM.Guest.B1.Digest.Chain

  A chain of `KECCAK`s over message cells (what `keccak` and `keccak_cells` emit), as a relation on words, its digest
  and its state.
-/

module

public import LeanVM.Guest.B1.Digest.Basic
public import LeanVM.Guest.B2C.KernelList
public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.Value.KeccakChain
public import LeanVM.Guest.Ref.Keccak
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `KECCAK` chains

The compiler lowers `keccak(...)` and `keccak_cells(...)` to one `KECCAK` per block of `136` bytes: block `k`
reads the thirteen cells of the state it continues in the layout of `k`'s parity, its nine rate
cells added to the message cells from `17k/2` (`blockIns`), the padding bytes `0x01`, `0x80` XORed
in as constants (folded into a constant cell, or one `XOR` with a constant cell). The first block
continues the zero state, or the thirteen cells of a state (`state=`); each later one the thirteen
cells the block before wrote, in its layout. The last block writes the digest's first two cells
(`final`), or the state's thirteen cells in the even layout (`final=0`). `chainFlags` are the
blocks' flags.

* `ChainR`: the chain's relation on words, the states its blocks before the last write
  existential; `HashR`: Keccak-256 of message cells, `keccak_cells(cells, out)`.
* From the state `InitR` names: `ChainR.digest`, the last block's words are the digest of the
  bytes absorbed before and the message's; `ChainR.state`, a chain of whole blocks without padding
  writes the state after them; `HashR.sound`. `ChainR.tops`, `ChainR.cells_tops`,
  `ChainR.pad_tops`, `HashR.tops`: the message words a chain reads have zero top limbs.
* `ChainR.of_writes`, `ChainR.honest_digest`, `ChainR.honest_state`, `HashR.honest`: the honest
  words hold the chain.
* `sponge_hashR`, `sponge_of_hashR`: the reference functions' `sponge` (`LeanVM.Guest.Ref`) is
  `HashR`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

open scoped VDec

@[expose] public section

/-! ## Atom matchers -/

/-- `x` is set to the word `word lo hi`. -/
def isConstAt (x : V) (lo hi : ℕ) : Atom → Bool
  | .const d c => decide (d = x) && eEqb c (word lo hi)
  | _ => false

/-- `x = y + z`. -/
def isAddAt (x y z : V) : Atom → Bool
  | .add d a b => decide (d = x) && decide (a = y) && decide (b = z)
  | _ => false

/-- `x = y`. -/
def isCopyAt (x y : V) : Atom → Bool
  | .copy d s => decide (d = x) && decide (s = y)
  | _ => false

/-- The operands of the first `XOR` into `x`. -/
def addOf (atoms : List Atom) (x : V) : Option (V × V) :=
  atoms.findSome? fun a => match a with
    | .add d p q => if d = x then some (p, q) else none
    | _ => none

variable {rd : Reader} {σ : Val}

theorem any_holds {atoms : List Atom} {p : Atom → Bool} (h : atoms.any p = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : ∃ a, p a = true ∧ a.Holds rd σ := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  exact ⟨a, hp, hat a ha⟩

theorem const_sound {atoms : List Atom} {x : V} {lo hi : ℕ}
    (h : atoms.any (isConstAt x lo hi) = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    σ x = word lo hi := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isConstAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, he⟩ := hp
  rw [← eEqb_sound he]
  exact ha

theorem add_sound {atoms : List Atom} {x y z : V} (h : atoms.any (isAddAt x y z) = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ y + σ z := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isAddAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
  exact ha

theorem copy_sound {atoms : List Atom} {x y : V} (h : atoms.any (isCopyAt x y) = true)
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ y := by
  obtain ⟨a, hp, ha⟩ := any_holds h hat
  cases a <;> simp only [isCopyAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact ha

theorem addOf_sound {atoms : List Atom} {x p q : V} (h : addOf atoms x = some (p, q))
    (hat : ∀ a ∈ atoms, a.Holds rd σ) : σ x = σ p + σ q := by
  obtain ⟨a, ha, hs⟩ := List.exists_of_findSome?_eq_some h
  have := hat a ha
  cases a <;> simp only [reduceCtorEq] at hs
  rename_i d p' q'
  split at hs
  · rename_i hd
    obtain ⟨rfl, rfl⟩ := Option.some.inj hs
    subst hd
    exact this
  · exact absurd hs (by simp)

/-! ## The padding constants -/

/-- Byte `v` at byte `pos` of the message, as the limbs of cell `i` (`byteCell`, zero elsewhere). -/
def byteNat (pos v i : ℕ) : ℕ × ℕ :=
  if pos / 16 = i then
    (if pos % 16 < 8 then (v * 2 ^ (8 * (pos % 16)), 0) else (0, v * 2 ^ (8 * (pos % 16 - 8))))
  else (0, 0)

/-- The padding of a message of `len` bytes in cell `i`: `0x01` at `len`, `0x80` at the last
block's last byte. -/
def padNat (len i : ℕ) : ℕ × ℕ :=
  let a := byteNat len 1 i
  let b := byteNat (rate * (len / rate + 1) - 1) 0x80 i
  (a.1 ^^^ b.1, a.2 ^^^ b.2)

theorem word_xor (a b c d : ℕ) : word (a ^^^ c) (b ^^^ d) = word a b + word c d := by
  simp only [word, K.ofBits_xor, add_limbs, K.ofBits_zero, add_zero]

theorem word_byteNat (pos v i : ℕ) :
    word (byteNat pos v i).1 (byteNat pos v i).2 = if i = pos / 16 then byteCell pos v else 0 := by
  unfold byteNat byteCell
  by_cases h : pos / 16 = i
  · rw [ite_pos' h, ite_pos' h.symm]
    split <;> rfl
  · rw [ite_neg' h, ite_neg' (Ne.symm h), word_zero]

theorem word_padNat (len i : ℕ) :
    word (padNat len i).1 (padNat len i).2 =
      (if i = len / 16 then byteCell len 1 else 0) +
        (if i = (rate * (len / rate + 1) - 1) / 16 then byteCell (rate * (len / rate + 1) - 1) 0x80
          else 0) := by
  rw [padNat, word_xor, word_byteNat, word_byteNat]

theorem getD_modify' {α : Type} (l : List α) (f : α → α) (j i : ℕ) (d : α) (hi : i < l.length) :
    (l.modify j f).getD i d = if j = i then f (l.getD i d) else l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_modify, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  split <;> rfl

/-- Cell `i` of the padded cells: the cell, plus the padding bytes it holds. -/
theorem padCells_getD (cells : List E) (len : ℕ) {i : ℕ} (hi : i < padRead len) :
    (padCells cells len).getD i 0 = cells.getD i 0 + word (padNat len i).1 (padNat len i).2 := by
  rw [word_padNat]
  have hlen : i < (cells ++ List.replicate (padRead len - cells.length) 0).length := by
    rw [List.length_append, List.length_replicate]; omega
  have hbase : (cells ++ List.replicate (padRead len - cells.length) 0).getD i 0 = cells.getD i 0 := by
    rcases Nat.lt_or_ge i cells.length with h | h
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getElem?_replicate,
        ite_pos' (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  unfold padCells padCellsWith xorByte
  rw [getD_modify' _ _ _ _ _ (by rw [List.length_modify]; exact hlen), getD_modify' _ _ _ _ _ hlen,
    hbase]
  by_cases h1 : len / 16 = i <;> by_cases h2 : (rate * (len / rate + 1) - 1) / 16 = i
  · rw [ite_pos' h2, ite_pos' h1, ite_pos' h1.symm, ite_pos' h2.symm, add_assoc]
  · rw [ite_neg' h2, ite_pos' h1, ite_pos' h1.symm, ite_neg' (Ne.symm h2), add_zero]
  · rw [ite_pos' h2, ite_neg' h1, ite_neg' (Ne.symm h1), ite_pos' h2.symm, zero_add]
  · rw [ite_neg' h2, ite_neg' h1, ite_neg' (Ne.symm h1), ite_neg' (Ne.symm h2), add_zero,
      add_zero]

/-! ## The chain on words -/

/-- The flags of block `k` of a chain of `B`: read in `k`'s layout; a block before the last writes
the state's thirteen cells in the next block's layout; the last block of a padded chain (`final`)
the digest's first two cells, or the state's thirteen cells in the even layout into thirteen cells
`out`; the last of a chain without padding the state's thirteen cells in the even layout. -/
def chainFlags (final : Bool) (outCells B k : ℕ) : KeccakFlags :=
  ⟨{ odd := inLayout k, outOdd := !decide (k + 1 = B) && !inLayout k,
     state := !(final && decide (k + 1 = B)) || decide (outCells = 13),
     two := final && decide (k + 1 = B) && !decide (outCells = 13) },
    by by_cases h : k + 1 = B <;> by_cases h13 : outCells = 13 <;> cases final <;>
      simp [KeccakFlagBits.valid, h, h13]⟩

/-- A chain's blocks take no value from the slots. -/
theorem chainFlags_val (final : Bool) (outCells B k : ℕ) : (chainFlags final outCells B k).val = false :=
  rfl

/-- A chain's blocks write no placed value. -/
theorem chainFlags_place (final : Bool) (outCells B k : ℕ) :
    (chainFlags final outCells B k).place = none :=
  rfl

/-- A block before the last writes the next block's layout. -/
theorem chainFlags_outOdd {final : Bool} {outCells B k : ℕ} (hk : k + 1 ≠ B) :
    (chainFlags final outCells B k).outOdd = inLayout (k + 1) := by
  simp [chainFlags, hk, Ref.inLayout_succ]

/-- Cell `c` of the state block `k` continues: of the initial words `init` (no words: the zero
state) for the first, else of the words the block before wrote. -/
def prevCell (init : List E) (ws : ℕ → List E) (k c : ℕ) : E :=
  if k = 0 then init.getD c 0 else (ws (k - 1)).getD c 0

/-- Block `k`'s seventeen read words: the state it continues (`prevCell`), the words of `P` from
`17k / 2` added to its nine rate cells, then the two zero value slots. -/
def blockIns (init P : List E) (ws : ℕ → List E) (k : ℕ) : List E :=
  (List.range 13).map (fun c => prevCell init ws k c + if c < 9 then P.getD (17 * k / 2 + c) 0 else 0) ++
    List.replicate 4 0

theorem length_blockIns (init P : List E) (ws : ℕ → List E) (k : ℕ) :
    (blockIns init P ws k).length = 17 := by
  simp [blockIns]

theorem cells13_blockIns (init P : List E) (ws : ℕ → List E) (k : ℕ) (c : Fin 13) :
    cells13 (blockIns init P ws k) c =
      prevCell init ws k c + if c.val < 9 then (P.drop (17 * k / 2)).getD c 0 else 0 := by
  simp [cells13, blockIns, List.getD_eq_getElem?_getD, List.getElem?_append_left, List.getElem?_drop]

/-- Read word `c < 13` of block `k`. -/
theorem getD_blockIns (init P : List E) (ws : ℕ → List E) (k : ℕ) {c : ℕ} (hc : c < 13) :
    (blockIns init P ws k).getD c 0 = prevCell init ws k c + if c < 9 then P.getD (17 * k / 2 + c) 0 else 0 := by
  simp [blockIns, List.getD_eq_getElem?_getD, List.getElem?_append_left, hc]

/-- A block's value slots read zero. -/
theorem getD_blockIns_slot (init P : List E) (ws : ℕ → List E) (k : ℕ) {c : ℕ} (hc : 13 ≤ c) :
    (blockIns init P ws k).getD c 0 = 0 := by
  rw [blockIns, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hc),
    List.getElem?_replicate]
  split <;> rfl

theorem slots_blockIns (init P : List E) (ws : ℕ → List E) (k : ℕ) (j : Fin 4) :
    (blockIns init P ws k).getD (13 + j) 0 = 0 :=
  getD_blockIns_slot init P ws k (by omega)

/-- Block `k` reads only the words of the block before. -/
theorem blockIns_congr {init P : List E} {ws ws' : ℕ → List E} {k : ℕ}
    (h : k ≠ 0 → ws (k - 1) = ws' (k - 1)) : blockIns init P ws k = blockIns init P ws' k := by
  unfold blockIns prevCell
  by_cases hk : k = 0
  · simp [hk]
  · simp [hk, h hk]

/-- **A chain of `B` `KECCAK`s over the padded words `P`**, continuing the state the words `init`
hold: block `k` reads `blockIns`, the blocks before the last writing some words `ws k`, the last
`out`. -/
def ChainR (init P : List E) (B : ℕ) (final : Bool) (out : List E) : Prop :=
  ∃ ws : ℕ → List E, ∀ k < B, Ref.KeccakWords (blockIns init P ws k)
    (if k + 1 = B then out else ws k) (chainFlags final out.length B k)

/-- **Keccak-256 of the cells `cs`** (`keccak_cells(cs, out)`): the fresh padded chain over them,
`out` its last block's words. -/
def HashR (cs out : List E) : Prop :=
  ChainR [] (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) true out

/-- The words `init` hold the state `S` in the even layout. -/
def InitR (init : List E) (S : KeccakState) : Prop :=
  ∀ c : Fin 13, init.getD c 0 = cellsOfState S false c

/-- No words hold the zero state. -/
theorem InitR.nil : InitR [] zeroState := fun c => by
  rw [cellsOfState_zero]; rfl

theorem getD_ofFn13 (f : Fin 13 → E) (c : Fin 13) : (List.ofFn f).getD c 0 = f c := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [c.isLt]

/-- The thirteen cells of the state `S` in the even layout. -/
def stateCells (S : KeccakState) : List E := List.ofFn (cellsOfState S false)

theorem InitR.stateCells (S : KeccakState) : InitR (stateCells S) S := fun c =>
  getD_ofFn13 _ c

theorem length_stateCells (S : KeccakState) : (stateCells S).length = 13 := by simp [stateCells]

/-- **A block's read words have zero top limbs** when the state it continues and the padded words
do: what a `KECCAK` asks of the cells it reads. -/
theorem tops_blockIns {init P : List E} {ws : ℕ → List E} {k : ℕ}
    (hprev : ∀ c < 13, (prevCell init ws k c).limb 2 = 0) (hP : ∀ i, (P.getD i 0).limb 2 = 0) :
    TopsZero (cellsOf (blockIns init P ws k)) := by
  intro c
  show ((blockIns init P ws k).getD c.val 0).limb 2 = 0
  by_cases hc : c.val < 13
  · rw [getD_blockIns _ _ _ _ hc, limb_add, hprev _ hc, zero_add]
    split
    · exact hP _
    · exact limb_zero 2
  · rw [getD_blockIns_slot _ _ _ _ (by omega)]
    exact limb_zero 2

/-- The states of a chain from `S0` over the padded words `P`: block `k`'s output. -/
def chainOut (S0 : KeccakState) (P : List E) : ℕ → KeccakState
  | 0 => absorbBlock S0 (blockBytes (inLayout 0) P)
  | k + 1 => absorbBlock (chainOut S0 P k) (blockBytes (inLayout (k + 1)) (P.drop (17 * (k + 1) / 2)))

theorem chainOut_eq (S0 : KeccakState) (P : List E) (k : ℕ) :
    chainOut S0 P k = absorbBlock (chainPrev S0 (chainOut S0 P) k)
      (blockBytes (inLayout k) (P.drop (17 * k / 2))) := by
  cases k <;> simp [chainOut, chainPrev]

/-- **Every block writes the chain's state** (`chainOut`) from the state `S0` the initial words
hold: its output words are what `KeccakWrites` gives of it. -/
theorem ChainR.writes {init P : List E} {B : ℕ} {final : Bool} {out : List E} {S0 : KeccakState}
    {ws : ℕ → List E} (h0 : InitR init S0)
    (h : ∀ k < B, Ref.KeccakWords (blockIns init P ws k) (if k + 1 = B then out else ws k)
      (chainFlags final out.length B k)) :
    ∀ k < B, KeccakWrites (chainFlags final out.length B k) (chainOut S0 P k)
      (if k + 1 = B then out else ws k) := by
  intro k
  induction k with
  | zero =>
    intro hk
    obtain ⟨-, -, hK⟩ := h 0 hk
    exact hK.out_block (chainFlags_val ..) (S := S0) (blk := P) fun c => by
      rw [cells13_blockIns, prevCell, ite_eq_left rfl, h0]
      rfl
  | succ k ih =>
    intro hk
    have hp := ih (by omega)
    rw [ite_eq_right (show ¬ k + 1 = B by omega)] at hp
    obtain ⟨-, -, hK⟩ := h (k + 1) hk
    have hall : (chainFlags final out.length B k).state = true := by simp [chainFlags]; omega
    exact hK.out_block (chainFlags_val ..) (S := chainOut S0 P k)
      (blk := P.drop (17 * (k + 1) / 2)) fun c => by
        rw [cells13_blockIns, prevCell, ite_eq_right (Nat.succ_ne_zero k),
          Nat.add_sub_cancel, hp.cell_all rfl hall c, chainFlags_outOdd (by omega)]
        rfl

/-- **A padded chain's digest**: continuing the state after the whole blocks `pre` (`InitR`), the
last block's two words are the first of Keccak-256 of `pre` and the message's `len`
bytes. -/
theorem ChainR.digest {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {len : ℕ}
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    {out : List E} (h : ChainR init (padCells cells len) (len / rate + 1) true out)
    (ho : out.length = 2) :
    out = (digestCells (keccak256 (pre ++ (cellsBytes cells).take len))).take out.length := by
  obtain ⟨ws, hw⟩ := h
  have hW := ChainR.writes h0 hw (len / rate) (by omega)
  rw [ite_eq_left rfl] at hW
  have hfin := final_chain hpre hlen hz
    (O := chainOut (absorbChunks n zeroState pre) (padCells cells len)) fun k _ => chainOut_eq ..
  have hoo : (chainFlags true out.length (len / rate + 1) (len / rate)).outOdd = false := by
    simp [chainFlags]
  have h0' := hW.first rfl hoo
  rw [hfin.2] at h0'
  have h1 := hW.second rfl hoo
  rw [hfin.2] at h1
  match out, ho with
  | [o0, o1], _ => simp_all [digestCells]

/-- **A chain of whole blocks without padding writes the state** after `pre` and its words'
bytes. -/
theorem ChainR.state {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {B : ℕ}
    (hB : 16 * cells.length = rate * B) (hB0 : 0 < B) {out : List E}
    (h : ChainR init cells B false out) :
    InitR out (absorbChunks (n + B) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + B) := by
  obtain ⟨ws, hw⟩ := h
  have hW := ChainR.writes h0 hw (B - 1) (by omega)
  rw [ite_eq_left (by omega)] at hW
  obtain ⟨hwc, hl⟩ := whole_chain hpre hB hB0
    (O := chainOut (absorbChunks n zeroState pre) cells) fun k _ => chainOut_eq ..
  have hall : (chainFlags false out.length B (B - 1)).state = true := by simp [chainFlags]
  have ho : (chainFlags false out.length B (B - 1)).outOdd = false := by
    simp [chainFlags, show B - 1 + 1 = B by omega]
  refine ⟨fun c => ?_, hl⟩
  rw [hW.cell_all rfl hall c, ho, hwc]

/-- **`HashR` is Keccak-256** of its cells' bytes: its two words are the digest's first. -/
theorem HashR.sound {cs out : List E} (h : HashR cs out) (ho : out.length = 2) :
    out = (digestCells (keccak256 (cellsBytes cs))).take out.length := by
  have := ChainR.digest (pre := []) (n := 0) rfl InitR.nil le_rfl (getD_cellsBytes_of_le le_rfl) h ho
  rwa [List.nil_append, List.take_of_length_le (show (cellsBytes cs).length ≤ 16 * cs.length by simp)]
    at this

/-- `HashR` of two words is the digest's two cells. -/
theorem HashR.sound2 {cs : List E} {d0 d1 : E} (h : HashR cs [d0, d1]) :
    [d0, d1] = digestCells (keccak256 (cellsBytes cs)) :=
  (HashR.sound h rfl).trans (List.take_of_length_le (by simp [digestCells]))

/-- **A chain's message words have zero top limbs**: block `k` reads word `17k/2 + c`, `c < 9`, of
`P` added to a state's cell, and its `KECCAK` asks a zero top limb of every cell it reads. -/
theorem ChainR.tops {init P : List E} {B : ℕ} {final : Bool} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (h : ChainR init P B final out) {i : ℕ} (hi : 2 * i < 17 * B) :
    (P.getD i 0).limb 2 = 0 := by
  obtain ⟨ws, hw⟩ := h
  have hW := ChainR.writes h0 hw
  have hblk : ∀ k < B, ∀ c < 9, (P.getD (17 * k / 2 + c) 0).limb 2 = 0 := by
    intro k hk c hc
    obtain ⟨-, -, hK⟩ := hw k hk
    have ht := ((keccakHolds_noVal (chainFlags_val ..)).mp hK).1 ⟨c, by omega⟩
    have hprev : (prevCell init ws k c).limb 2 = 0 := by
      unfold prevCell
      split
      · exact (congrArg (fun x : E => x.limb 2) (h0 ⟨c, by omega⟩)).trans rfl
      · have hp := hW (k - 1) (by omega)
        rw [ite_eq_right (by omega)] at hp
        have hne : k - 1 + 1 ≠ B := by omega
        have hall : (chainFlags final out.length B (k - 1)).state = true := by simp [chainFlags, hne]
        exact (congrArg (fun x : E => x.limb 2) (hp.cell_all rfl hall ⟨c, by omega⟩)).trans rfl
    change ((blockIns init P ws k).getD c 0).limb 2 = 0 at ht
    rw [getD_blockIns _ _ _ _ (by omega), limb_add, hprev, zero_add, ite_pos' hc] at ht
    exact ht
  by_cases hr : i % 17 < 9
  · have := hblk (2 * (i / 17)) (by omega) (i % 17) hr
    rwa [show 17 * (2 * (i / 17)) / 2 + i % 17 = i by omega] at this
  · have := hblk (2 * (i / 17) + 1) (by omega) (i % 17 - 8) (by omega)
    rwa [show 17 * (2 * (i / 17) + 1) / 2 + (i % 17 - 8) = i by omega] at this

/-- **A chain of whole blocks reads cells with zero top limbs** (`ChainR.tops`). -/
theorem ChainR.cells_tops {init cs : List E} {B : ℕ} {final : Bool} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (hB : 16 * cs.length = rate * B) (h : ChainR init cs B final out) :
    ∀ c ∈ cs, c.limb 2 = 0 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hp := h.tops h0 (i := i) (by unfold rate at hB; omega)
  rwa [List.getD_eq_getElem _ _ hi] at hp

/-- **A padded chain over all of its cells' bytes reads cells with zero top limbs**
(`ChainR.tops`; the padding adds words with zero top limbs). -/
theorem ChainR.pad_tops {init cs : List E} {len : ℕ} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (hlen : 16 * cs.length = len)
    (h : ChainR init (padCells cs len) (len / rate + 1) true out) : ∀ c ∈ cs, c.limb 2 = 0 := by
  subst hlen
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hp := h.tops h0 (i := i) (by unfold rate; omega)
  have hw0 : (word (padNat (16 * cs.length) i).1 (padNat (16 * cs.length) i).2).limb 2 = 0 := rfl
  rwa [padCells_getD cs (16 * cs.length) (i := i) (by unfold padRead rate; omega), limb_add, hw0, add_zero,
    List.getD_eq_getElem _ _ hi] at hp

/-- **The hashed cells' top limbs are zero** (`ChainR.pad_tops`). -/
theorem HashR.tops {cs out : List E} (h : HashR cs out) : ∀ c ∈ cs, c.limb 2 = 0 :=
  ChainR.pad_tops InitR.nil rfl h

/-! ## The honest words -/

/-- A state's digest cells are its first two cells in the even layout. -/
theorem digest_cells (S : KeccakState) :
    [(digestHalves (digestOf S)).1, (digestHalves (digestOf S)).2] = (List.ofFn (cellsOfState S false)).take 2 := by
  simp [digestHalves_digestOf, List.ofFn_succ]

/-- **The honest words hold a chain**: from the state `S0` the initial words hold, the blocks
before the last write their states' cells in the next block's layout, the last words its flags
write of its output. -/
theorem ChainR.of_writes {init P : List E} {B : ℕ} {final : Bool} {out : List E}
    {S0 : KeccakState} (h0 : InitR init S0) (hP : ∀ i, (P.getD i 0).limb 2 = 0)
    (hl : out.length = keccakOutCount (chainFlags final out.length B (B - 1)))
    (hw : KeccakWrites (chainFlags final out.length B (B - 1)) (chainOut S0 P (B - 1)) out) :
    ChainR init P B final out := by
  refine ⟨fun k => List.ofFn (cellsOfState (chainOut S0 P k) (inLayout (k + 1))), fun k hk => ?_⟩
  have hprev : ∀ c < 13, (prevCell init (fun k => List.ofFn (cellsOfState (chainOut S0 P k) (inLayout (k + 1))))
      k c).limb 2 = 0 := fun c hc => by
    unfold prevCell
    split
    · exact (congrArg (fun x : E => x.limb 2) (h0 ⟨c, hc⟩)).trans rfl
    · exact (congrArg (fun x : E => x.limb 2) (getD_ofFn13 _ ⟨c, hc⟩)).trans rfl
  refine ⟨length_blockIns .., ?_, KeccakHolds.of_block (chainFlags_val ..) (tops_blockIns hprev hP)
    (slots_blockIns init P _ k)
    (S := chainPrev S0 (chainOut S0 P) k) (blk := P.drop (17 * k / 2)) (fun c => ?_) ?_⟩
  · by_cases he : k + 1 = B
    · rw [ite_eq_left he]
      obtain rfl : k = B - 1 := by omega
      exact hl
    · rw [ite_eq_right he]
      simp [keccakOutCount, KeccakFlagBits.written, chainFlags]; omega
  · rw [cells13_blockIns, prevCell]
    rcases k with _ | k
    · rw [ite_eq_left rfl, h0]; rfl
    · rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, getD_ofFn13]
      simp [chainPrev, chainFlags]
  · rw [show (chainFlags final out.length B k).odd = inLayout k from rfl, ← chainOut_eq]
    split
    · rename_i he
      obtain rfl : k = B - 1 := by omega
      exact hw
    · rename_i he
      unfold KeccakWrites
      rw [chainFlags_place, chainFlags_outOdd he]
      exact fun c _ => getD_ofFn13 _ c

/-- **The honest padded chain**: continuing the state after the whole blocks `pre`, its digest's
first two cells. -/
theorem ChainR.honest_digest {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {len : ℕ}
    (hc : ∀ c ∈ cells, c.limb 2 = 0)
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) {m : ℕ}
    (hm : m = 2) :
    ChainR init (padCells cells len) (len / rate + 1) true
      ((digestCells (keccak256 (pre ++ (cellsBytes cells).take len))).take m) := by
  have hfin := final_chain hpre hlen hz
    (O := chainOut (absorbChunks n zeroState pre) (padCells cells len)) fun k _ => chainOut_eq ..
  have hd : digestCells (keccak256 (pre ++ (cellsBytes cells).take len)) =
      (List.ofFn (cellsOfState (chainOut (absorbChunks n zeroState pre) (padCells cells len) (len / rate)) false)).take 2 := by
    rw [← hfin.2, digestCells, digest_cells]
  have hlm : ((digestCells (keccak256 (pre ++ (cellsBytes cells).take len))).take m).length = m := by
    subst hm; simp [digestCells]
  refine ChainR.of_writes h0 (Ref.limb2_padCells hc len) ?_ ?_
  · rw [hlm]; subst hm; simp [keccakOutCount, KeccakFlagBits.written, chainFlags]
  · simp only [Nat.add_sub_cancel, KeccakWrites, hlm, chainFlags_place]
    rw [hd]
    intro c hc
    have hc2 : c.val < m := by subst hm; simpa [chainFlags, KeccakFlagBits.written] using hc
    rw [List.take_take, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      ← List.getD_eq_getElem?_getD, getD_ofFn13, show (chainFlags true m (len / rate + 1) (len / rate)).outOdd = false by
        simp [chainFlags]]

/-- **The honest chain of whole blocks without padding**: it writes the state after `pre` and its
words' bytes. -/
theorem ChainR.honest_state {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {B : ℕ}
    (hc : ∀ c ∈ cells, c.limb 2 = 0) (hB : 16 * cells.length = rate * B) (hB0 : 0 < B) :
    ChainR init cells B false (stateCells (absorbChunks (n + B) zeroState (pre ++ cellsBytes cells))) := by
  obtain ⟨hwc, -⟩ := whole_chain hpre hB hB0
    (O := chainOut (absorbChunks n zeroState pre) cells) fun k _ => chainOut_eq ..
  have hP : ∀ i, (cells.getD i 0).limb 2 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases hx : cells[i]? with
    | none => exact limb_zero 2
    | some a => exact hc a (List.mem_of_getElem? hx)
  refine ChainR.of_writes h0 hP ?_ ?_
  · simp [length_stateCells, keccakOutCount, KeccakFlagBits.written, chainFlags]
  · have ho : (chainFlags false (stateCells (absorbChunks (n + B) zeroState (pre ++ cellsBytes cells))).length
        B (B - 1)).outOdd = false := by simp [chainFlags, show B - 1 + 1 = B by omega]
    unfold KeccakWrites
    rw [chainFlags_place, ho, hwc]
    exact fun c _ => getD_ofFn13 _ c

/-- **The honest hash**: the digest's first two cells. -/
theorem HashR.honest (cs : List E) (hcs : ∀ c ∈ cs, c.limb 2 = 0) {m : ℕ} (hm : m = 2) :
    HashR cs ((digestCells (keccak256 (cellsBytes cs))).take m) := by
  have := ChainR.honest_digest (pre := []) (n := 0) (cells := cs) (len := 16 * cs.length) rfl InitR.nil hcs
    le_rfl (getD_cellsBytes_of_le le_rfl) hm
  rwa [List.nil_append, List.take_of_length_le (show (cellsBytes cs).length ≤ 16 * cs.length by simp)]
    at this

/-! ## The reference functions' sponge -/

section Ref

open LeanVM.Guest.Ref

variable {X : Type} {rd : Reader}

theorem spongeFlags_eq (B b : ℕ) : spongeFlags B b = chainFlags true 2 B b := by
  by_cases hB : b + 1 = B <;> simp [spongeFlags, chainFlags, hB]

/-- A padded chain's flags at an output of `n` words are its flags at two words, where its last
block writes the `n` words in their mode. -/
theorem chainFlags_two {n B k : ℕ} (h : k + 1 = B → n = keccakOutCount (chainFlags true 2 B k)) :
    chainFlags true n B k = chainFlags true 2 B k := by
  by_cases hk : k + 1 = B
  · rw [h hk]; simp [keccakOutCount, KeccakFlagBits.written, chainFlags, hk]
  · simp [chainFlags, hk]

/-- The sponge's read words, evaluated, are the chain's, its states' words the cells it names. -/
theorem spongeIns_eval (ρ : X → E) (tk : ℕ → Tm X) (P : List (Tm X)) (b : ℕ) :
    (spongeIns tk P b).map (Tm.eval ρ) =
      blockIns [] (P.map (Tm.eval ρ)) (fun j => (spongeState tk j).map (Tm.eval ρ)) b := by
  simp only [spongeIns, blockIns, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun c hc => ?_) rfl
  rw [List.mem_range] at hc
  simp only [Function.comp_apply, prevCell]
  have hm : Tm.eval ρ (if c < 9 then P.getD (17 * b / 2 + c) (.const 0) else .const 0) =
      if c < 9 then (P.map (Tm.eval ρ)).getD (17 * b / 2 + c) 0 else 0 := by
    split
    · exact Ref.eval_getD ρ P _
    · rfl
  by_cases hb : b = 0
  · subst hb
    simp only [↓reduceIte, List.getD_nil, zero_add]
    exact hm
  · simp only [hb, ↓reduceIte, Ref.eval_spongeAdd, hm]
    simp [spongeState, List.getD_eq_getElem?_getD, List.getElem?_range hc]

/-- The sponge's padded cells, evaluated, are the message's `padCells`. -/
theorem sponge_padded (ρ : X → E) (msg : List (Tm X)) :
    (appR msg ((padTail msg.length).map Tm.const)).map (Tm.eval ρ) =
      padCells (msg.map (Tm.eval ρ)) (16 * (msg.map (Tm.eval ρ)).length) := by
  have e := padCells_eq (msg.map (Tm.eval ρ))
  simp only [List.length_map] at e
  simp [appR_eq, e, Function.comp_def, Tm.eval]

theorem blocks_eq (m : ℕ) : blocks m = 16 * m / rate + 1 := rfl

/-- **The sponge's commands are `HashR`** of its message and output words. -/
theorem sponge_hashR {tk : ℕ → Tm X} {msg out : List (Tm X)} {m : ℕ} (hm : msg.length = m)
    {ρ : X → E} (h : Cmd.SatList rd ρ (sponge tk msg m out)) :
    HashR (msg.map (Tm.eval ρ)) (out.map (Tm.eval ρ)) := by
  subst hm
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat] at h
  refine ⟨fun b => (spongeState tk b).map (Tm.eval ρ), fun k hk => ?_⟩
  rw [List.length_map] at hk
  have := h k (Nat.zero_le k) hk
  rw [spongeIns_eval, sponge_padded, spongeFlags_eq, apply_ite (List.map (Tm.eval ρ))] at this
  rw [chainFlags_two fun hk1 ↦ by simpa [hk1, blocks_eq] using this.2.1]
  simpa [blocks_eq] using this

/-- **`HashR` gives the sponge's commands**: for words `f` of its state names chosen from the
hash's, a valuation taking the message and output to the hash's words satisfies them. -/
theorem sponge_of_hashR {tk : ℕ → Tm X} {msg out : List (Tm X)} {m : ℕ} (hm : msg.length = m)
    (ho : out.length = 2) {cs os : List E} (h : HashR cs os) :
    ∃ f : ℕ → E, ∀ ρ : X → E, msg.map (Tm.eval ρ) = cs → out.map (Tm.eval ρ) = os →
      (∀ j, (tk j).eval ρ = f j) → Cmd.SatList rd ρ (sponge tk msg m out) := by
  subst hm
  obtain ⟨ws, hw⟩ := h
  refine ⟨fun j => (ws (j / 13)).getD (j % 13) 0, fun ρ hm hos hf => ?_⟩
  simp only [sponge, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat]
  intro k _ hk
  have hB : blocks msg.length = 16 * cs.length / rate + 1 := by rw [blocks_eq, ← hm, List.length_map]
  rw [hB] at hk
  have hws : ∀ b, b + 1 < 16 * cs.length / rate + 1 → (spongeState tk b).map (Tm.eval ρ) = ws b := by
    intro b hb
    obtain ⟨-, hl13, -⟩ := hw b (by omega)
    rw [ite_eq_right (by omega)] at hl13
    have h13 : (ws b).length = 13 := by rw [hl13]; simp [keccakOutCount, KeccakFlagBits.written, chainFlags]; omega
    refine List.ext_getElem (by simp [spongeState, h13]) fun i h1 h2 => ?_
    have hi : i < 13 := by simpa [spongeState] using h1
    simp only [spongeState, List.getElem_map, List.getElem_range, hf]
    rw [show (13 * b + i) / 13 = b by omega, show (13 * b + i) % 13 = i by omega,
      List.getD_eq_getElem _ _ (by omega)]
  have hins : (spongeIns tk (appR msg ((padTail msg.length).map Tm.const)) k).map (Tm.eval ρ) =
      blockIns [] (padCells cs (16 * cs.length)) ws k := by
    rw [spongeIns_eval, sponge_padded, hm]
    exact blockIns_congr fun hk0 => hws _ (by omega)
  have hout : (if k + 1 = blocks msg.length then out else spongeState tk k).map (Tm.eval ρ) =
      if k + 1 = 16 * cs.length / rate + 1 then os else ws k := by
    rw [hB]
    split
    · exact hos
    · exact hws k (by omega)
  rw [hins, hout, spongeFlags_eq, hB]
  have := hw k hk
  rwa [show os.length = 2 by rw [← hos, List.length_map, ho]] at this

end Ref

end
end LeanVM.Guest.B1.Digest
