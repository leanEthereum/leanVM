/-
  LeanVM.Guest.B1.Sig.WotsRef

  `wots_chain`'s reference commands, shared by leanXMSS and leanSPHINCS, read from the guest's
  source, and the rows every addressed hash of the schemes takes.
-/

module

public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.B1.Sig.Names

/-!
# The hashes over values, from their source

Every addressed hash `Th(P, A, x)` of both schemes is one `KECCAK` row in the even layout with
`val` (`thFlags`): message cells `EP0`, the T cell, the address cell, two zeros, three tail cells,
the closing byte `CLOSE`, a zero capacity, and the value slots `x0`, `x1` (`thIns`), two cells
each. A one-value hash (`th_value`) reads its second slot off the padding run `PAD1 = [0x01, 0]`
(byte 62's padding) and a zero tail; a node (`th_node`) reads its two children and the tail
`NT`, byte 82's padding. Its output's value goes to `placedCells` cells at byte `2 c`
(`place = c`).

`thValue` and `thNode` are the guest's `th_value` and `th_node`, `wotsChain` is
`wots_chain(c0, tc, kp, grid, vals, starts, i, d, steps)` of `guests/lean_ethereum.py`, either
scheme's chain `i` from its digit `d` to its end, as commands on named words
(`LeanVM.Guest.Ref.Lang`), over any names: the cell `c0` (`EP0`), the T cell `tc`, the key pair's
cell `kp`, the slot cells `slot u` (the hinted start, `starts[2 i..2 i + 2]`, at `u = 0, 1`, then
each step's fresh slot), the key's first two values `vals` and its grid `grid`. No row at
`d = steps`, where the first two chains copy their start into `vals`; else step `j` hashes the
address cell `kp + chainAddr i j` and the slot the step before wrote (the start at the first), the
last writing the end (`chainEnd`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

variable {X : Type}

/-- The word of a number below `2^128`, its limbs. -/
def wordN (n : ℕ) : E := word (n % 2 ^ 64) (n / 2 ^ 64)

/-- A constant `K` word. -/
abbrev kn (n : ℕ) : Tm X := .const (word n 0)

/-- A constant word of a number below `2^128`. -/
abbrev cn (n : ℕ) : Tm X := .const (wordN n)

/-- Lane `16`'s closing byte `0x80` in the even layout's cell `8` (`CLOSE`). -/
abbrev kClose : Tm X := kn (2 ^ 63)

/-- The four zero cells of the compiler's zero run (`Z`). -/
def zeroRun : List (Tm X) := [kn 0, kn 0, kn 0, kn 0]

/-- The padding run as an `x1` slot, byte 62's `0x01` (`PAD1`). -/
def pad1 : List (Tm X) := [kn 1, kn 0]

/-- A node's tail cells 4 to 7 (`node_tail_run`): the padding `PAD_NODE` at cell 5's byte 2, byte
82. -/
def ntTail : List (Tm X) := [kn 0, kn (2 ^ 16), kn 0, kn 0]

/-- The flags of an addressed hash: even layout, `val`, the cells at byte `2 c`. -/
def thFlags (c : Fin 8) : KeccakFlags := .mk { val := true, place := some c } rfl

/-- An addressed hash's seventeen read words: `EP0`, the T cell, the address cell, a zero cell, the
tail run, `CLOSE`, the zero capacity, the slots `x0` and `x1`. -/
def thIns (c0 t a : Tm X) (tail x0 x1 : List (Tm X)) : List (Tm X) :=
  [c0, t, a, kn 0] ++ tail ++ [kClose] ++ zeroRun ++ x0 ++ x1

/-- The placed write at byte `p`, even: the flags' `c = p / 2`. -/
def placeAt (p : ℕ) : Fin 8 := ⟨p / 2 % 8, Nat.mod_lt _ (by decide)⟩

/-- `adrs_words(w2, w3)`: the address words `w2` and `w3` where cell 2 holds them, one constant: `w2`'s
last byte at bit `40`, `BE32(w3)` at bits `48` to `80`. -/
def adrsW (w2 w3 : ℕ) : ℕ :=
  w2 * 2 ^ 40 + (w3 / 2 ^ 24 % 256 * 2 ^ 48 + w3 / 2 ^ 16 % 256 * 2 ^ 56 + w3 / 2 ^ 8 % 256 * 2 ^ 64 +
    w3 % 256 * 2 ^ 72)

/-- `adrs_words(0, v)`'s number: `BE32(v)` at bits `48` to `80`. -/
def beW3 (v : ℕ) : ℕ := adrsW 0 v

/-- **`th_value(c0, t, a, src, out, ...)`**: the hash of the value in the slot `x`, written at byte
`p` of the cells `outs`. -/
def thValue (c0 t a : Tm X) (x outs : List (Tm X)) (p : ℕ) : Cmd X :=
  .keccak (thIns c0 t a zeroRun x pad1) outs (thFlags (placeAt p))

/-- **`th_node(c0, t, a, node_tail, ...)`**: the hash of the two values in the slots `xl` and `xr`
(left, right), written at byte `p` of the cells `outs`. -/
def thNode (c0 t a : Tm X) (xl xr outs : List (Tm X)) (p : ℕ) : Cmd X :=
  .keccak (thIns c0 t a ntTail xl xr) outs (thFlags (placeAt p))

/-- A chain's end, either scheme's (`chain_end`), the end of value `i` of the key's input: the
first two chains' in the slot `vals[2 i..2 i + 2]`, the others in the grid at their place
(`gridPlace`). -/
def chainEndCells (vals grid : ℕ → Tm X) (i : ℕ) : List (Tm X) :=
  if i / 2 = 0 then [vals (2 * i), vals (2 * i + 1)]
  else (List.range (placedCells (gridPlace i))).map fun k => grid ((42 + 20 * i) / 16 - gridStart + k)

/-- The byte a chain's end is written at: `0` in `vals`, else `(42 + 20 i) mod 16`. -/
def chainEndAt (i : ℕ) : ℕ := if i / 2 = 0 then 0 else (42 + 20 * i) % 16

/-- `step_words`' cell `j` (`ja[j]`): the key pair's last bytes `kp` plus the step's word `w3 = j`
(`kp` alone at `0`). -/
def stepWord (kp : Tm X) (j : ℕ) : Tm X := if j = 0 then kp else .add kp (cn (adrsW 0 j))

/-- A chain step's address cell: `ja[j]`, plus the chain's word `w2 = i` but for chain `0`. -/
def chainStepAddr (kp : Tm X) (i j : ℕ) : Tm X :=
  if i = 0 then stepWord kp j else .add (stepWord kp j) (cn (adrsW i 0))

/-- **Chain `i` from digit `d` to its end** (`wots_chain`, `steps` steps): the copy of the start
into `vals` at a top digit of the first two chains, else the rows of steps `d` to `steps - 1`, step
`j` reading the slot `slot (2 (j - d))`, `slot (2 (j - d) + 1)` under the address cell
`chainStepAddr kp i j` (`ja[j]` plus `w2 = i`) and writing the next one, the last writing the end
(`chainEndCells`). -/
def wotsChain (c0 tc kp : Tm X) (slot vals grid : ℕ → Tm X) (i d steps : ℕ) : List (Cmd X) :=
  if d = steps then
    (if i / 2 = 0 then [.eq (vals (2 * i)) (slot 0), .eq (vals (2 * i + 1)) (slot 1)] else [])
  else
    (List.range' d (steps - d)).map fun j =>
      let u := 2 * (j - d)
      let a : Tm X := chainStepAddr kp i j
      if j + 1 = steps then
        thValue c0 tc a [slot u, slot (u + 1)] (chainEndCells vals grid i) (chainEndAt i)
      else thValue c0 tc a [slot u, slot (u + 1)] [slot (u + 2), slot (u + 3)] 0

/-- `y`, the tower's generator (`Y_TOWER`), as a term. -/
abbrev yT : Tm X := .const (word 0 1)

/-- **`range_row(a, ka, b, kb, c2)`**: one `KECCAK` row whose reads bound values, its output `outs`
unused: the slots `(a0, a1)` and `(b0, b1)` read in place, whose second cells `a1`, `b1` are then
in `K` below `2^32`, and message cell `2` is `c2`, whose high limb is then below `2^16`. -/
def rangeRow (a0 a1 b0 b1 c2 : Tm X) (outs : List (Tm X)) : Cmd X :=
  .keccak ([kn 0, kn 0, c2, kn 0, kn 0, kn 0, kn 0, kn 0, kn 0] ++ zeroRun ++ [a0, a1, b0, b1]) outs
    (thFlags 0)

end
end LeanVM.Guest.B1.Sig
