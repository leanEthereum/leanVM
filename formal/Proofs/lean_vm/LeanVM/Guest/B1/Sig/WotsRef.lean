/-
  LeanVM.Guest.B1.Sig.WotsRef

  The reference commands that leanXMSS and leanSPHINCS share, read from the guest's source: an
  addressed hash's row, a chain, a key's stream and the range row.
-/

module

public import LeanVM.Guest.Ref.Lang
public import LeanVM.Guest.B1.Sig.Names
import Mathlib.Tactic.SplitIfs

/-!
# The hashes over values, from their source

Every addressed hash `Th(P, A, x)` of both schemes is one `KECCAK` in input layout `7` (`thRow`):
word `0` is `P`'s first sixteen bytes, word `1` `P`'s last four and the address's first fourteen,
word `2` the address's last eight, words `3` to `5` the hash's values and the padding after them,
word `7` the block's last fourteen bytes, the closing byte. `thValue` and `thNode` are the guest's
`th_value` and `th_node`; an output of one word holds the hash's value, one of two words the value
cut at `cut`.

`wotsChain` is `wots_chain`, either scheme's chain `i` from its digit `d` to its end, `streamHash` is
`stream_hash`, a key's rows over its stream, and `rangeRow` is `range_row`, as commands on named
words (`LeanVM.Guest.Ref.Lang`), over any names.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

variable {X : Type}

/-- Every command of a mapped list holds. -/
theorem satList_map {α : Type} {F : α → Cmd X} {rd : Reader} {ρ : X → E} :
    ∀ {l : List α}, Cmd.SatList rd ρ (l.map F) ↔ ∀ a ∈ l, (F a).Sat rd ρ
  | [] => by simp [Cmd.SatList]
  | a :: l => by
    rw [List.map_cons, Cmd.satList_cons, satList_map]
    simp

/-! ## Constants -/

/-- The word of a number below `2^192`, its limbs (the guest's integer literal, `natWord`). -/
def wordN (n : ℕ) : E := word (n % 2 ^ 64) (n / 2 ^ 64 % 2 ^ 64) (n / 2 ^ 128 % 2 ^ 64)

/-- A constant `K` word. -/
abbrev kn (n : ℕ) : Tm X := .const (word n 0)

/-- A constant word of a number below `2^192`. -/
abbrev cn (n : ℕ) : Tm X := .const (wordN n)

/-- `y`, the tower's generator (`Y_TOWER`), as a term. -/
abbrev yT : Tm X := .const (word 0 1)

/-- `y^2` (`Y_SQ`), as a term. -/
abbrev y2T : Tm X := .const (word 0 0 1)

/-- `g^(n - 1)`, the bound of a range check below `n`. -/
def rangeBound (n : ℕ) : E := ofK (addressOfIndex (n - 1))

/-- The closing byte `0x80` in layout `0`'s word `8` (`CLOSE`). -/
abbrev kClose : Tm X := kn (2 ^ 63)

/-- The closing byte `0x80` in word `7` of input layout `7` (`CLOSE_TH`), byte `13` of it. -/
abbrev kCloseTh : Tm X := cn (2 ^ 111)

/-- The three zero words of the compiler's zero run: words `9` to `11` of a fresh block. -/
def zeroRun : List (Tm X) := [kn 0, kn 0, kn 0]

/-! ## An addressed hash's row -/

/-- The `p` with `firstWordBytes p = s`, `s` one of `2`, `6`, `10`, `14`, `18`. -/
def cutIndex (s : ℕ) : Fin 5 := ⟨(s - 2) / 4 % 5, Nat.mod_lt _ (by decide)⟩

/-- An addressed hash's flags: it reads a first block and writes its value, cut at `cut` when
`cut > 0`. -/
def thFlags (cut : ℕ) : KeccakFlags := ⟨7, if cut = 0 then 8 else .from9 (cutIndex cut)⟩

/-- An addressed hash's row: the header's words `c0`, `t`, `a`, the words `x`, `y`, `z`, a zero word,
the closing byte, then four zero words. -/
def thRow (c0 t a x y z : Tm X) (outs : List (Tm X)) (cut : ℕ) : Cmd X :=
  .keccak ([c0, t, a, x, y, z, kn 0, kCloseTh, kn 0] ++ zeroRun) outs (thFlags cut)

/-- **`th_value(c0, t, a, src, ...)`**: the hash of the value `x`, then the padding. -/
def thValue (c0 t a x : Tm X) (outs : List (Tm X)) (cut : ℕ) : Cmd X :=
  thRow c0 t a x (kn 1) (kn 0) outs cut

/-- **`th_node(c0, t, a, ...)`**: the hash of the values `l` and `r`, then the padding. -/
def thNode (c0 t a l r : Tm X) (outs : List (Tm X)) (cut : ℕ) : Cmd X :=
  thRow c0 t a l r (kn 1) outs cut

/-! ## A chain -/

/-- `adrs_words(w2, w3)`: the address words `w2` and `w3` as word `2` holds them, big endian: `w2`'s
last byte at bit `24`, `BE32(w3)` at bits `32` to `64`. -/
def adrsW (w2 w3 : ℕ) : ℕ :=
  w2 * 2 ^ 24 + w3 / 2 ^ 24 % 256 * 2 ^ 32 + w3 / 2 ^ 16 % 256 * 2 ^ 40 + w3 / 2 ^ 8 % 256 * 2 ^ 48 +
    w3 % 256 * 2 ^ 56

/-- **Window `w`'s part of the address words `(z, i >> z)`** of node `z` of a path (`lx_part`, `sp_top_part`), at the
window's value `b`, of `n` windows `c` bits apart: its bits of `i >> z`, and `z` in the top window's. -/
def windowPart (n c w b z : ℕ) : ℕ := adrsW (if w + 1 = n then z else 0) (b * 2 ^ (c * w) / 2 ^ z)

/-- **A constant plus words**, left to right, as the guest's builder folds it: a zero constant adds nothing. -/
def constPlus (c : ℕ) : List (Tm X) → Tm X
  | [] => cn c
  | t :: ts => ts.foldl .add (if c = 0 then t else .add (cn c) t)

theorem eval_constPlus (ρ : X → E) (c : ℕ) (ts : List (Tm X)) :
    (constPlus c ts).eval ρ = wordN c + (ts.map (Tm.eval ρ)).sum := by
  have hf : ∀ (ts : List (Tm X)) (a : Tm X), (ts.foldl .add a).eval ρ = a.eval ρ + (ts.map (Tm.eval ρ)).sum := by
    intro ts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      intro a
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
      rfl
  cases ts with
  | nil => simp [constPlus, Tm.eval]
  | cons t ts =>
    rw [constPlus, hf, List.map_cons, List.sum_cons, ← add_assoc]
    split_ifs with h
    · rw [h, show wordN 0 = 0 from rfl, zero_add]
    · rfl

/-- **Chain `i` from digit `d` to its end** (`wots_chain`, `steps` steps): step `j` hashes the value
`val (j - d)` under the address words `(i, j)` and writes the next one, `val 0` the hinted start; the
last writes the end into the key's stream `st`. No row at `d = steps`. -/
def wotsChain (c0 tc : Tm X) (val st : ℕ → Tm X) (i d steps : ℕ) : List (Cmd X) :=
  (List.range' d (steps - d)).map fun j =>
    if j + 1 = steps then thValue c0 tc (cn (adrsW i j)) (val (j - d)) (streamCells st i) (streamCut i)
    else thValue c0 tc (cn (adrsW i j)) (val (j - d)) [val (j - d + 1)] 0

/-! ## An encoding's word -/

/-- **The encoding's word after digit (or digit group) `i` at the value `v`**, the words before it `encd`: the first
one's is its constant `c i v`, a later one adds its own to the word before, but for a zero. -/
def encodeTerm (encd : ℕ → X) (c : ℕ → ℕ → ℕ) (i v : ℕ) : Tm X :=
  if i = 0 then cn (c i v) else if v = 0 then .v (encd (i - 1)) else .add (.v (encd (i - 1))) (cn (c i v))

/-! ## A key's stream -/

/-- Block `b ≥ 1` of a stream is read in input layout `2 + streamLayoutIndex b` (`stream_layout`): its word `0` holds
the rest of the value that the block before cut. -/
def streamLayoutIndex (b : ℕ) : Fin 5 := ⟨b % 5, Nat.mod_lt _ (by decide)⟩

/-- `stream_first(b)`: the stream's word that block `b ≥ 1` reads as its word `0`. -/
def streamFirst (b : ℕ) : ℕ := (136 * b - 42) / 20 + b

/-- `block_words`: the words that a block in input layout `2 + p` holds bytes in. -/
def blockWords (p : Fin 5) : ℕ := (136 - firstWordBytes p + 19) / 20 + 1

/-- `stream_holds(n, b, j)`: whether word `j` of block `b ≥ 1` is a word of the stream of `n`
values. -/
def streamHolds (n b j : ℕ) : Bool :=
  j < blockWords (streamLayoutIndex b) && streamFirst b + j < streamWords n

/-- `stream_padding(n, b, j)`: what the padding adds to word `j` of block `b ≥ 1`, zero before the last
block. -/
def streamPadding (n b j : ℕ) : ℕ :=
  let s := firstWordBytes (streamLayoutIndex b)
  let last := blockWords (streamLayoutIndex b) - 1
  if b + 1 = streamBlocks n then
    (if j = ((42 + 20 * n) % 136 - s) / 20 + 1 then 1 else 0)
      + (if j = last then 2 ^ (8 * (136 - 1 - s - 20 * (last - 1)) + 7) else 0)
  else 0

/-- Word `j` of block `b ≥ 1`: the stream's word plus the state's, or, past the stream, the state's
plus the padding, or the state's alone. -/
def streamX (st states : ℕ → Tm X) (n b j : ℕ) : Tm X :=
  if streamHolds n b j then .add (st (streamFirst b + j)) (states (12 * (b - 1) + j))
  else if streamPadding n b j ≠ 0 then .add (states (12 * (b - 1) + j)) (cn (streamPadding n b j))
  else states (12 * (b - 1) + j)

/-- The flags of block `b` of a stream's `B`: the first is read in input layout `7`, each later one in one of
`2` to `6`; each but the last writes its state in the next one's layout, the last its value. -/
def streamFlags (B b : ℕ) : KeccakFlags :=
  ⟨if b = 0 then 7 else .from2 (streamLayoutIndex b),
    if b + 1 = B then 8 else .asInput ⟨2 + streamLayoutIndex (b + 1), by omega⟩⟩

/-- The words that block `b` of a stream's `B` writes: its state, or the last one's value `out`. -/
def streamOuts (states : ℕ → Tm X) (out : Tm X) (B b : ℕ) : List (Tm X) :=
  if b + 1 = B then [out] else (List.range 12).map fun c => states (12 * b + c)

/-- The twelve words that block `b` of a stream reads. -/
def streamIns (c0 t : Tm X) (st states : ℕ → Tm X) (n b : ℕ) : List (Tm X) :=
  if b = 0 then [c0, t, kn 0, st 0, st 1, st 2, st 3, st 4, kn 0] ++ zeroRun
  else (List.range 9).map (streamX st states n b) ++
    (List.range 3).map fun c => states (12 * (b - 1) + 9 + c)

/-- **`stream_hash`'s commands**: a row a block over the `n` values of the stream `st`, the states
between them `states`, the key's hash the word `out`. -/
def streamHash (c0 t : Tm X) (st states : ℕ → Tm X) (out : Tm X) (n : ℕ) : List (Cmd X) :=
  (List.range (streamBlocks n)).map fun b =>
    .keccak (streamIns c0 t st states n b) (streamOuts states out (streamBlocks n) b)
      (streamFlags (streamBlocks n) b)

/-! ## Ranges -/

/-- **`range_row(v0, ..., v5)`**: one `KECCAK` whose reads bound the words `vs`, at most six, its output
`spare` unused: each is read as `y^2 v`, a word of `20` bytes, so a `v` in `K` is below `2^32`. -/
def rangeRow (vs : List (Tm X)) (spare : Tm X) : Cmd X :=
  .keccak ([kn 0] ++ vs.map (Tm.mul y2T) ++ List.replicate (8 - vs.length) (kn 0) ++ zeroRun) [spare]
    ⟨2, 8⟩

end
end LeanVM.Guest.B1.Sig
