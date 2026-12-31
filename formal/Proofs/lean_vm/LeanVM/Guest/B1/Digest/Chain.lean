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
import LeanVM.Core.Value.Tower
import LeanVM.ToMathlib.List
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `KECCAK` chains

The compiler lowers `keccak(...)` and `keccak_cells(...)` to one `KECCAK` per block of `136` bytes: block `k`
reads the thirteen cells of the state it continues in the layout of `k`'s parity, its nine rate
cells added to the message words from cell `17k/2` (`blockIns`): the cells, but the halves of each cell an even block
shares with the odd one after it (`chainWord`), two words the prover chooses, tied to the cell by their sum
`lo + y·hi`. The padding bytes `0x01`, `0x80` are XORed in as constants (folded into a constant cell, or one `XOR` with a
constant cell). The first block continues the zero state, or the thirteen cells of a state (`state=`); each later one the
thirteen cells the block before wrote, in its layout. The last block writes under the mode `last`: the digest's first two
cells (`.two`), or the state's thirteen cells in the even layout (`.state .even`, `final=0`). `Ref.absorbFlags` are the
blocks' flags.

* `ChainR`: the chain's relation on words, the states its blocks before the last write and the halves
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

private theorem limb2_y_mul (x : E) : (y * x).limb 2 = x.limb 1 := by
  conv_lhs => rw [eq_ofLimbs x, mul_comm, ofLimbs_mul_y]
  rfl

/-- Cell `c` of the state block `k` continues: of the initial words `init` (no words: the zero
state) for the first, else of the words the block before wrote. -/
def prevCell (init : List E) (ws : ℕ → List E) (k c : ℕ) : E :=
  if k = 0 then init.getD c 0 else (ws (k - 1)).getD c 0

/-- Block `k`'s thirteen read words among `B`: the state it continues (`prevCell`), its words of `P` (`chainWord`), the
halves of the shared cells `lo` and `hi`, added to its nine rate cells. -/
def blockIns (init P : List E) (lo hi : ℕ → E) (B : ℕ) (ws : ℕ → List E) (k : ℕ) : List E :=
  (List.range 13).map fun c => prevCell init ws k c + if c < 9 then chainWord P lo hi B k c else 0

/-- Read word `c < 13` of block `k`. -/
theorem getD_blockIns (init P : List E) (lo hi : ℕ → E) (B : ℕ) (ws : ℕ → List E) (k : ℕ) {c : ℕ} (hc : c < 13) :
    (blockIns init P lo hi B ws k).getD c 0 =
      prevCell init ws k c + if c < 9 then chainWord P lo hi B k c else 0 := by
  simp [blockIns, List.getD_eq_getElem?_getD, hc]

/-- A block reads the halves of the cells shared below `B` blocks only. -/
theorem chainWord_congr {P : List E} {lo hi lo' hi' : ℕ → E} {B k : ℕ} (hk : k < B)
    (h : ∀ j, 2 * j + 1 < B → lo j = lo' j ∧ hi j = hi' j) (c : ℕ) :
    chainWord P lo hi B k c = chainWord P lo' hi' B k c := by
  unfold chainWord
  split_ifs with h1 h2
  · exact (h _ (by omega)).2
  · exact (h _ (by omega)).1
  · rfl

/-- Block `k` reads only the words of the block before and the halves of the shared cells. -/
theorem blockIns_congr {init P : List E} {lo hi lo' hi' : ℕ → E} {B k : ℕ} {ws ws' : ℕ → List E} (hk : k < B)
    (hh : ∀ j, 2 * j + 1 < B → lo j = lo' j ∧ hi j = hi' j) (h : k ≠ 0 → ws (k - 1) = ws' (k - 1)) :
    blockIns init P lo hi B ws k = blockIns init P lo' hi' B ws' k := by
  refine List.map_congr_left fun c _ => ?_
  rw [chainWord_congr hk hh]
  congr 1
  unfold prevCell
  split
  · rfl
  · rw [h ‹_›]

/-- **A chain of `B` `KECCAK`s over the padded words `P`**, continuing the state the words `init`
hold: block `k` reads `blockIns`, the blocks before the last writing some words `ws k`, the last
`out` under the mode `last`; the halves of each cell two blocks share sum to it. -/
def ChainR (init P : List E) (B : ℕ) (last : KeccakWrite) (out : List E) : Prop :=
  ∃ (ws : ℕ → List E) (lo hi : ℕ → E), (∀ j, 2 * j + 1 < B → lo j + y * hi j = P.getD (17 * j + 8) 0) ∧
    ∀ k < B, Ref.KeccakWords (blockIns init P lo hi B ws k) (if k + 1 = B then out else ws k)
      (Ref.absorbFlags last B k)

/-- **Keccak-256 of the cells `cs`** (`keccak_cells(cs, out)`): the fresh padded chain over them,
`out` its last block's words. -/
def HashR (cs out : List E) : Prop :=
  ChainR [] (padCells cs (16 * cs.length)) (16 * cs.length / rate + 1) .two out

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

/-- The states of a chain from `S0` over the padded words `P`: block `k`'s output. -/
def chainOut (S0 : KeccakState) (P : List E) (k : ℕ) : KeccakState := absorbChunks (k + 1) S0 (cellsBytes P)

theorem chainPrev_chainOut (S0 : KeccakState) (P : List E) (k : ℕ) :
    chainPrev S0 (chainOut S0 P) k = absorbChunks k S0 (cellsBytes P) := by
  cases k <;> rfl

theorem chainOut_eq (S0 : KeccakState) (P : List E) (k : ℕ) :
    chainOut S0 P k = absorbBlock (chainPrev S0 (chainOut S0 P) k)
      (blockBytes (inLayout k) (P.drop (17 * k / 2))) := by
  rw [chainPrev_chainOut, blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]
  rfl

/-- **Every block writes the chain's state** (`chainOut`) from the state `S0` the initial words
hold: its output words are what `KeccakWrites` gives of it. -/
theorem ChainR.writes_all {init P : List E} {B : ℕ} {last : KeccakWrite} {out : List E} {S0 : KeccakState}
    {ws : ℕ → List E} {lo hi : ℕ → E} (h0 : InitR init S0)
    (hs : ∀ j, 2 * j + 1 < B → lo j + y * hi j = P.getD (17 * j + 8) 0)
    (h : ∀ k < B, Ref.KeccakWords (blockIns init P lo hi B ws k) (if k + 1 = B then out else ws k)
      (Ref.absorbFlags last B k)) :
    ∀ k < B, KeccakWrites (Ref.absorbFlags last B k) (chainOut S0 P k) (if k + 1 = B then out else ws k) :=
  chain_writes (fl := Ref.absorbFlags last B) (is := blockIns init P lo hi B ws)
    (os := fun k => if k + 1 = B then out else ws k) (fun _ _ => rfl)
    (fun k hk => by simp only [Ref.absorbFlags, show ¬ k + 1 = B by omega, ↓reduceIte])
    (fun k hk => (h k hk).2.2) (fun j hj => .inl (hs j hj)) fun k hk c => by
      refine (getD_blockIns _ _ _ _ _ _ _ c.isLt).trans (congrArg (· + _) ?_)
      unfold prevCell
      split
      · exact h0 c
      · rw [ite_eq_right (show ¬ k - 1 + 1 = B by omega)]

/-- **A chain's last words** are what its mode writes of the state after its words' bytes. -/
theorem ChainR.writes {init P : List E} {B : ℕ} {last : KeccakWrite} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (hB : 0 < B) (h : ChainR init P B last out) :
    KeccakWrites (Ref.absorbFlags last B (B - 1)) (absorbChunks B S0 (cellsBytes P)) out := by
  obtain ⟨ws, lo, hi, hs, hw⟩ := h
  have := ChainR.writes_all h0 hs hw (B - 1) (by omega)
  rwa [chainOut, show B - 1 + 1 = B by omega, ite_eq_left rfl] at this

/-- The last block's mode. -/
theorem absorbFlags_last (last : KeccakWrite) {B : ℕ} (hB : 0 < B) :
    (Ref.absorbFlags last B (B - 1)).write = last := by
  simp only [Ref.absorbFlags, show B - 1 + 1 = B by omega, ↓reduceIte]

/-- **A padded chain's digest**: continuing the state after the whole blocks `pre` (`InitR`), the
last block's two words are the first of Keccak-256 of `pre` and the message's `len`
bytes. -/
theorem ChainR.digest {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {len : ℕ}
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    {out : List E} (h : ChainR init (padCells cells len) (len / rate + 1) .two out)
    (ho : out.length = 2) :
    out = digestCells (keccak256 (pre ++ (cellsBytes cells).take len)) := by
  have hW := h.writes h0 (Nat.succ_pos _)
  have hf := absorbFlags_last .two (Nat.succ_pos (len / rate))
  have hfin := (final_chain hpre hlen hz
    (O := chainOut (absorbChunks n zeroState pre) (padCells cells len)) fun k _ => chainOut_eq ..).2
  rw [chainOut] at hfin
  have h0' := hW.first (.inl hf)
  have h1 := hW.second (.inl hf)
  rw [hfin] at h0' h1
  match out, ho with
  | [o0, o1], _ => simp_all [digestCells]

/-- **A chain of whole blocks without padding writes the state** after `pre` and its words'
bytes. -/
theorem ChainR.state {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {B : ℕ}
    (hB : 16 * cells.length = rate * B) (hB0 : 0 < B) {out : List E}
    (h : ChainR init cells B (.state .even) out) :
    InitR out (absorbChunks (n + B) zeroState (pre ++ cellsBytes cells)) ∧
      (pre ++ cellsBytes cells).length = rate * (n + B) := by
  have hW := h.writes h0 hB0
  refine ⟨fun c => ?_, by rw [List.length_append, hpre, length_cellsBytes, hB, Nat.mul_add]⟩
  rw [hW.cell_all (odd := false) (absorbFlags_last _ hB0) c, absorbChunks_append _ _ _ _ _ hpre]

/-- **`HashR` is Keccak-256** of its cells' bytes: its two words are the digest's first. -/
theorem HashR.sound {cs out : List E} (h : HashR cs out) (ho : out.length = 2) :
    out = digestCells (keccak256 (cellsBytes cs)) := by
  have := ChainR.digest (pre := []) (n := 0) rfl InitR.nil le_rfl (getD_cellsBytes_of_le le_rfl) h ho
  rwa [List.nil_append, List.take_of_length_le (show (cellsBytes cs).length ≤ 16 * cs.length by simp)]
    at this

/-- `HashR` of two words is the digest's two cells. -/
theorem HashR.sound2 {cs : List E} {d0 d1 : E} (h : HashR cs [d0, d1]) :
    [d0, d1] = digestCells (keccak256 (cellsBytes cs)) :=
  HashR.sound h rfl

/-- **A chain's message words have zero top limbs**: each `KECCAK` asks a zero top limb of every cell it reads, a
state's cell plus a message word, and a shared cell is `lo + y·hi` of two words of eight bytes. -/
theorem ChainR.tops {init P : List E} {B : ℕ} {last : KeccakWrite} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (h : ChainR init P B last out) {i : ℕ} (hi : 2 * i < 17 * B) :
    (P.getD i 0).limb 2 = 0 := by
  obtain ⟨ws, lo, hh, hs, hw⟩ := h
  have hW := ChainR.writes_all h0 hs hw
  have hprev : ∀ k < B, ∀ c : Fin 13, prevCell init ws k c = cellsOfState (chainPrev S0 (chainOut S0 P) k) (inLayout k) c := by
    intro k hk c
    unfold prevCell chainPrev
    split
    · subst_vars
      exact h0 c
    · have hp := hW (k - 1) (by omega)
      rw [ite_eq_right (by omega)] at hp
      exact hp.cell_all (odd := inLayout k) (by
        simp only [Ref.absorbFlags, Nat.sub_add_cancel (Nat.pos_of_ne_zero ‹_›), show ¬ k = B by omega, ↓reduceIte]) c
  -- What each block's reads ask of its words.
  have hread : ∀ k < B, (∀ c < 9, (chainWord P lo hh B k c).limb 2 = 0) ∧
      (inLayout k = true → (chainWord P lo hh B k 0).limb 1 = 0) := by
    intro k hk
    obtain ⟨ht, hl⟩ := ((keccakHolds_cells (odd := inLayout k) rfl).mp (hw k hk).2.2).1
    have hc : ∀ c < 9, (blockIns init P lo hh B ws k).getD c 0 = prevCell init ws k c + chainWord P lo hh B k c :=
      fun c hc => by rw [getD_blockIns _ _ _ _ _ _ _ (by omega), ite_eq_left hc]
    refine ⟨fun c h9 => ?_, fun ho => ?_⟩
    · have := ht ⟨c, by omega⟩
      rw [cellsOf, hc c h9, limb_add, hprev k hk ⟨c, by omega⟩] at this
      rwa [show (cellsOfState _ _ _).limb 2 = 0 from rfl, zero_add] at this
    · rw [ho] at hl
      have : ((blockIns init P lo hh B ws k).getD 0 0).limb 1 = 0 := hl
      rw [hc 0 (by omega), limb_add, show prevCell init ws k 0 = _ from hprev k hk 0, ho] at this
      rwa [show (cellsOfState _ true 0).limb 1 = 0 from rfl, zero_add] at this
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 17 ∧ i = 17 * j + r := ⟨i / 17, i % 17, by omega, by omega⟩
  rcases (by omega : r < 8 ∨ r = 8 ∨ 8 < r) with h8 | rfl | h8
  · have := (hread (2 * j) (by omega)).1 r (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this
  · by_cases hB : 2 * j + 1 < B
    · have hL := (hread (2 * j) (by omega)).1 8 (by omega)
      have hH := (hread (2 * j + 1) hB).2 (by simp [inLayout])
      rw [chainWord, ite_eq_right (by omega), ite_eq_left (by omega), show 2 * j / 2 = j by omega] at hL
      rw [chainWord, ite_eq_left (by omega), show (2 * j + 1) / 2 = j by omega] at hH
      rw [← hs j hB, limb_add, hL, zero_add, limb2_y_mul, hH]
    · have := (hread (2 * j) (by omega)).1 8 (by omega)
      rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega), show 17 * (2 * j) / 2 = 17 * j by omega] at this
  · have := (hread (2 * j + 1) (by omega)).1 (r - 8) (by omega)
    rwa [chainWord, ite_eq_right (by omega), ite_eq_right (by omega),
      show 17 * (2 * j + 1) / 2 + (r - 8) = 17 * j + r by omega] at this

/-- **A chain of whole blocks reads cells with zero top limbs** (`ChainR.tops`). -/
theorem ChainR.cells_tops {init cs : List E} {B : ℕ} {last : KeccakWrite} {out : List E}
    {S0 : KeccakState} (h0 : InitR init S0) (hB : 16 * cs.length = rate * B) (h : ChainR init cs B last out) :
    ∀ c ∈ cs, c.limb 2 = 0 := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hp := h.tops h0 (i := i) (by unfold rate at hB; omega)
  rwa [List.getD_eq_getElem _ _ hi] at hp

/-- **A padded chain over all of its cells' bytes reads cells with zero top limbs**
(`ChainR.tops`; the padding adds words with zero top limbs). -/
theorem ChainR.pad_tops {init cs : List E} {len : ℕ} {out : List E} {S0 : KeccakState}
    (h0 : InitR init S0) (hlen : 16 * cs.length = len)
    (h : ChainR init (padCells cs len) (len / rate + 1) .two out) : ∀ c ∈ cs, c.limb 2 = 0 := by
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
before the last write their states' cells in the next block's layout, the shared cells split into their halves, the last
words what its mode writes of its output. The word `8` of an even last block holds eight bytes. -/
theorem ChainR.of_writes {init P : List E} {B : ℕ} {last : KeccakWrite} {out : List E}
    {S0 : KeccakState} (hB : 0 < B) (h0 : InitR init S0) (hP : ∀ i, (P.getD i 0).limb 2 = 0)
    (h8 : (B - 1) % 2 = 0 → WordHolds 8 (P.getD (17 * (B - 1) / 2 + 8) 0)) (hl : out.length = last.words)
    (hw : KeccakWrites (Ref.absorbFlags last B (B - 1)) (absorbChunks B S0 (cellsBytes P)) out) :
    ChainR init P B last out := by
  let lo j := lowHalf (P.getD (17 * j + 8) 0)
  let hi j := highHalf (P.getD (17 * j + 8) 0)
  refine ⟨fun k => List.ofFn (cellsOfState (chainOut S0 P k) (inLayout (k + 1))), lo, hi, fun j _ =>
    (split_cell (wordHolds_lowHalf _) (wordHolds_highHalf _)).mpr ⟨rfl, rfl, hP _⟩, fun k hk => ⟨by simp [blockIns], ?_, ?_⟩⟩
  · by_cases he : k + 1 = B <;> simp [keccakOutCount, Ref.absorbFlags, he, hl, KeccakWrite.words]
  · refine KeccakHolds.of_block (odd := inLayout k) rfl (S := chainPrev S0 (chainOut S0 P) k)
      (blk := P.drop (17 * k / 2)) (fun c _ => by rw [List.getD_drop]; exact hP _) (fun c => ?_) ?_
    · refine (getD_blockIns _ _ _ _ _ _ _ c.isLt).trans (congrArg₂ (· + ·) ?_ ?_)
      · unfold prevCell chainPrev
        split
        · subst_vars
          exact h0 c
        · rw [getD_ofFn13, Nat.sub_add_cancel (Nat.pos_of_ne_zero ‹_›)]
      · rw [chainWord_eq hk (fun j _ => ⟨rfl, rfl⟩) fun h2 he => by
          rw [show B - 1 = k by omega] at h8
          exact h8 h2]
    · rw [← chainOut_eq]
      by_cases he : k + 1 = B
      · subst he
        rw [ite_eq_left rfl]
        exact hw
      · rw [ite_eq_right he]
        refine (keccakWrites_state (o := cellOutLayout (inLayout (k + 1))) (by
          simp only [Ref.absorbFlags, he, ↓reduceIte])).mpr fun c => ?_
        rw [layout_cellOutLayout, stateWord_cells, getD_ofFn13]

/-- **The honest padded chain**: continuing the state after the whole blocks `pre`, its digest's two cells. -/
theorem ChainR.honest_digest {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {len : ℕ}
    (hc : ∀ c ∈ cells, c.limb 2 = 0)
    (hlen : len ≤ 16 * cells.length) (hz : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (h8 : len / rate % 2 = 0 → WordHolds 8 ((padCells cells len).getD (17 * (len / rate) / 2 + 8) 0)) :
    ChainR init (padCells cells len) (len / rate + 1) .two (digestCells (keccak256 (pre ++ (cellsBytes cells).take len))) := by
  have hfin := (final_chain hpre hlen hz
    (O := chainOut (absorbChunks n zeroState pre) (padCells cells len)) fun k _ => chainOut_eq ..).2
  refine ChainR.of_writes (Nat.succ_pos _) h0 (Ref.limb2_padCells hc len) h8 rfl ?_
  rw [← hfin, digestCells, digestHalves_digestOf]
  exact (keccakWrites_two (absorbFlags_last _ (Nat.succ_pos _))).mpr ⟨rfl, rfl⟩

/-- **The honest chain of whole blocks without padding**: it writes the state after `pre` and its
words' bytes. -/
theorem ChainR.honest_state {init : List E} {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (h0 : InitR init (absorbChunks n zeroState pre)) {cells : List E} {B : ℕ}
    (hc : ∀ c ∈ cells, c.limb 2 = 0) (hB : 16 * cells.length = rate * B) (hB0 : 0 < B) :
    ChainR init cells B (.state .even)
      (stateCells (absorbChunks (n + B) zeroState (pre ++ cellsBytes cells))) := by
  have hP : ∀ i, (cells.getD i 0).limb 2 = 0 := fun i => by
    rw [List.getD_eq_getElem?_getD]
    cases hx : cells[i]? with
    | none => exact limb_zero 2
    | some a => exact hc a (List.mem_of_getElem? hx)
  refine ChainR.of_writes hB0 h0 hP (fun h2 => by unfold rate at hB; omega) (length_stateCells _) ?_
  rw [absorbChunks_append _ _ _ _ _ hpre]
  refine (keccakWrites_state (o := .even) (absorbFlags_last _ hB0)).mpr fun c => ?_
  rw [show KeccakOutLayout.even.layout = cellLayout false from rfl, stateWord_cells]
  exact getD_ofFn13 _ c

/-- **The honest hash**: the digest's two cells. -/
theorem HashR.honest (cs : List E) (hcs : ∀ c ∈ cs, c.limb 2 = 0) :
    HashR cs (digestCells (keccak256 (cellsBytes cs))) := by
  have := ChainR.honest_digest (pre := []) (n := 0) (cells := cs) (len := 16 * cs.length) rfl InitR.nil hcs
    le_rfl (getD_cellsBytes_of_le le_rfl) (Ref.wordHolds_padCells 0x01 cs)
  rwa [List.nil_append, List.take_of_length_le (show (cellsBytes cs).length ≤ 16 * cs.length by simp)]
    at this

/-! ## The reference functions' sponge -/

section Ref

open LeanVM.Guest.Ref

variable {X : Type} {rd : Reader}

/-- **The cells `B` blocks over `P` share are not constants**: their halves are hinted, two names each. -/
def SplitVars (P : List (Tm X)) (B : ℕ) : Prop :=
  ∀ j, 2 * j + 1 < B → ∀ w, P.getD (17 * j + 8) (.const 0) ≠ .const w

/-- Whole blocks' cells are not constants when their terms are not. -/
theorem splitVars_of {P : List (Tm X)} {B : ℕ} (hl : 17 * B ≤ 2 * P.length) (hP : ∀ t ∈ P, ∀ w, t ≠ .const w) :
    SplitVars P B := fun j hj => by
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hP _ (List.getElem_mem _)

/-- A padded message shares only its own cells between blocks. -/
theorem splitVars_pad {msg : List (Tm X)} {m : ℕ} (hm : msg.length = m) (hP : ∀ t ∈ msg, ∀ w, t ≠ .const w) :
    SplitVars (appR msg ((padTail m).map Tm.const)) (blocks m) := fun j hj => by
  have hi : 17 * j + 8 < msg.length := by unfold blocks rate at hj; omega
  rw [appR_eq, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
  exact hP _ (List.getElem_mem _)

/-- A chain's read words, evaluated, are `blockIns` of the words, its states' and halves' words the cells
it names. -/
theorem absorbIns_eval (ρ : X → E) (tk sp : ℕ → Tm X) (st P : List (Tm X)) (B b : ℕ) :
    (absorbIns tk sp st P B b).map (Tm.eval ρ) = blockIns (st.map (Tm.eval ρ)) (P.map (Tm.eval ρ)) (halfLow ρ sp P)
      (halfHigh ρ sp P) B (fun j => (spongeState tk j).map (Tm.eval ρ)) b := by
  refine List.ext_getElem (by simp [absorbIns, blockIns]) fun c h1 h2 => ?_
  have hc : c < 13 := by simpa [blockIns] using h2
  have := cellsOf_absorbIns ρ tk sp st P B b ⟨c, hc⟩
  rw [cellsOf, List.getD_eq_getElem _ _ h1] at this
  rw [← List.getD_eq_getElem _ 0 h2, getD_blockIns _ _ _ _ _ _ _ hc, this, prevCell]
  congr 1
  split
  · exact Ref.eval_getD ρ st c
  · simp [spongeState, List.getD_eq_getElem?_getD, List.getElem?_range hc]

private theorem halves_of_ne {sp : ℕ → Tm X} {t : Tm X} (h : ∀ w, t ≠ .const w) (j : ℕ) :
    halves sp t j = (sp (2 * j), sp (2 * j + 1)) := by
  cases t <;> first | rfl | exact absurd rfl (h _)

variable {st P out : List (Tm X)} {tk sp : ℕ → Tm X} {B : ℕ} {last : KeccakWrite}

/-- **A chain's commands hold its `ChainR`.** -/
theorem absorbCmds_chainR (hv : SplitVars P B) {ρ : X → E}
    (h : Cmd.SatList rd ρ (absorbCmds tk sp st P B out last)) :
    ChainR (st.map (Tm.eval ρ)) (P.map (Tm.eval ρ)) B last (out.map (Tm.eval ρ)) := by
  obtain ⟨hs, hw⟩ := absorbCmds_sat.mp h
  refine ⟨fun b => (spongeState tk b).map (Tm.eval ρ), halfLow ρ sp P, halfHigh ρ sp P, fun j hj => ?_, fun k hk => ?_⟩
  · have := (splitCmds_sat.mp hs j hj).resolve_left fun ⟨w, hc⟩ => hv j hj w hc
    rw [← this, halfLow, halfHigh, halves_of_ne (hv j hj) j]
  · have := hw k hk
    rwa [absorbIns_eval, apply_ite (List.map (Tm.eval ρ))] at this

/-- **A `ChainR` gives a chain's commands**: for words `f` of its state names and `g` of its halves' chosen from
the chain's, a valuation taking the initial cells, the cells and the output to the chain's words
satisfies them. -/
theorem absorbCmds_of_chainR (hv : SplitVars P B) {init Pw os : List E} (h : ChainR init Pw B last os) :
    ∃ f g : ℕ → E, ∀ ρ : X → E, st.map (Tm.eval ρ) = init → P.map (Tm.eval ρ) = Pw →
      out.map (Tm.eval ρ) = os → (∀ j, (tk j).eval ρ = f j) → (∀ j, (sp j).eval ρ = g j) →
        Cmd.SatList rd ρ (absorbCmds tk sp st P B out last) := by
  obtain ⟨ws, lo, hi, hs, hw⟩ := h
  refine ⟨fun j => (ws (j / 13)).getD (j % 13) 0, fun j => if j % 2 = 0 then lo (j / 2) else hi (j / 2),
    fun ρ ht hP hos hf hg => absorbCmds_sat.mpr ⟨splitCmds_sat.mpr fun j hj => .inr ?_, fun k hk => ?_⟩⟩
  · rw [hg, hg, hP]
    beta_reduce
    rw [ite_eq_left (by omega), ite_eq_right (by omega), show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
    exact hs j hj
  · have hhalf : ∀ j, 2 * j + 1 < B → halfLow ρ sp P j = lo j ∧ halfHigh ρ sp P j = hi j := fun j hj => by
      rw [halfLow, halfHigh, halves_of_ne (hv j hj) j, hg, hg]
      beta_reduce
      rw [ite_eq_left (by omega), ite_eq_right (by omega), show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega]
      exact ⟨rfl, rfl⟩
    have hws : ∀ b, b + 1 < B → (spongeState tk b).map (Tm.eval ρ) = ws b := by
      intro b hb
      obtain ⟨-, hl13, -⟩ := hw b (by omega)
      have h13 : (ws b).length = 13 := by
        simpa [show ¬ b + 1 = B by omega, keccakOutCount, absorbFlags, KeccakWrite.words] using hl13
      refine List.ext_getElem (by simp [spongeState, h13]) fun i h1 h2 => ?_
      have hi : i < 13 := by simpa [spongeState] using h1
      simp only [spongeState, List.getElem_map, List.getElem_range, hf]
      rw [show (13 * b + i) / 13 = b by omega, show (13 * b + i) % 13 = i by omega,
        List.getD_eq_getElem _ _ (by omega)]
    have := hw k hk
    rw [absorbIns_eval, ht, hP, blockIns_congr hk hhalf fun hk0 => hws _ (by omega)]
    convert this using 1
    split
    · exact hos
    · exact hws k (by omega)

/-- The sponge's padded cells, evaluated, are the message's `padCells`. -/
theorem sponge_padded (ρ : X → E) (msg : List (Tm X)) :
    (appR msg ((padTail msg.length).map Tm.const)).map (Tm.eval ρ) =
      padCells (msg.map (Tm.eval ρ)) (16 * (msg.map (Tm.eval ρ)).length) := by
  have e := padCells_eq (msg.map (Tm.eval ρ))
  simp only [List.length_map] at e
  simp [appR_eq, e, Function.comp_def, Tm.eval]

theorem blocks_eq (m : ℕ) : blocks m = 16 * m / rate + 1 := rfl

/-- **The sponge's commands are `HashR`** of its message and output words. -/
theorem sponge_hashR {msg : List (Tm X)} {m : ℕ} (hm : msg.length = m) (hc : ∀ t ∈ msg, ∀ w, t ≠ .const w)
    {ρ : X → E} (h : Cmd.SatList rd ρ (sponge tk sp msg m out)) :
    HashR (msg.map (Tm.eval ρ)) (out.map (Tm.eval ρ)) := by
  have := absorbCmds_chainR (splitVars_pad hm hc) h
  subst hm
  rw [sponge_padded] at this
  simpa [HashR, blocks_eq] using this

/-- A chain calls no function. -/
theorem absorbCmds_callsOk {C : CallRel} : Cmd.CallsOk C rd (absorbCmds tk sp st P B out last) ↔ True := by
  refine iff_true_intro ?_
  rw [absorbCmds, appR_eq, Cmd.callsOk_append, splitCmds, Cmd.callsOk_unroll, Cmd.callsOk_unroll]
  refine ⟨fun j _ _ => ?_, fun _ _ _ => ⟨trivial, trivial⟩⟩
  split <;> trivial

/-- **`HashR` gives the sponge's commands**: for words `f` of its state names and `g` of its halves' chosen from the
hash's, a valuation taking the message and output to the hash's words satisfies them. -/
theorem sponge_of_hashR {msg : List (Tm X)} {m : ℕ} (hm : msg.length = m) (hc : ∀ t ∈ msg, ∀ w, t ≠ .const w)
    {cs os : List E} (hcs : cs.length = m) (h : HashR cs os) :
    ∃ f g : ℕ → E, ∀ ρ : X → E, msg.map (Tm.eval ρ) = cs → out.map (Tm.eval ρ) = os →
      (∀ j, (tk j).eval ρ = f j) → (∀ j, (sp j).eval ρ = g j) → Cmd.SatList rd ρ (sponge tk sp msg m out) := by
  have h' : ChainR [] (padCells cs (16 * cs.length)) (blocks m) .two os := by rw [blocks_eq, ← hcs]; exact h
  obtain ⟨f, g, hf⟩ := absorbCmds_of_chainR (rd := rd) (st := []) (tk := tk) (sp := sp) (out := out)
    (splitVars_pad hm hc) h'
  refine ⟨f, g, fun ρ hρ hos hfs hgs => hf ρ rfl ?_ hos hfs hgs⟩
  subst hm
  rw [sponge_padded, hρ]

end Ref

end
end LeanVM.Guest.B1.Digest
