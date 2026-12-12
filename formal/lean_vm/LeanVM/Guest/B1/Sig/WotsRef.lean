/-
  LeanVM.Guest.B1.Sig.WotsRef

  `wots_chain`'s reference commands, shared by leanXMSS and leanSPHINCS, read from the guest's
  source, and the rows every addressed hash of the schemes takes.
-/

module

public import LeanVM.Guest.Ref.Link

/-!
# `wots_chain`, from its source

Every addressed hash `Th(P, A, x)` of both schemes is one `KECCAK` row in the even layout with
`val` (`thFlags`): message cells `EP0`, the T cell, the address word (lane 4), zeros, the tail run,
the closing byte `CLOSE`, a zero capacity, and the value slots `x0`, `x1` (`thIns`). A one-value
hash reads its second slot off the padding run `PAD1 = [0x01, 0]` (byte 58's padding) and a zero
tail; a node reads its two children and the tail run `NT`, byte 76's padding. Its output's value
goes to two cells at byte `2 c` (`place = c`).

`wotsChain` is `wots_chain(c0, tc, stream, starts, i, d, steps)` of `guests/lean_ethereum.py`,
either scheme's chain `i` from its digit `d` to its end, as commands on named words
(`LeanVM.Guest.Ref.Lang`), over any names: the cell `c0` (`EP0`), the T cell `tc`, the slot cells
`slot u` (the hinted start, `starts[2 i..2 i + 2]`, at `u = 0, 1`, then each step's fresh slot)
and the key's grid `stream`.
No row at `d = steps`; else step `j` hashes the address word `(i, j)` (`chainAddr`) and the slot
the step before wrote (the start at the first), the last writing the end into the grid's cells
`m`, `m + 1` at byte `(8 + 2 i) mod 16`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

variable {X : Type}

/-- The word of a number below `2^128`, its limbs. -/
def wordN (n : ℕ) : E := word (n % 2 ^ 64) (n / 2 ^ 64)

/-- A constant `K` word. -/
abbrev kn (n : ℕ) : Tm X := .const (word n 0)

/-- Lane `16`'s closing byte `0x80` in the even layout's cell `8` (`CLOSE`). -/
abbrev kClose : Tm X := kn (2 ^ 63)

/-- The four zero cells of the compiler's zero run (`Z`). -/
def zeroRun : List (Tm X) := [kn 0, kn 0, kn 0, kn 0]

/-- The padding run as an `x1` slot, byte 58's `0x01` (`PAD1`). -/
def pad1 : List (Tm X) := [kn 1, kn 0]

/-- The flags of an addressed hash: even layout, `val`, the two cells at byte `2 c`. -/
def thFlags (c : Fin 8) : KeccakFlags := .mk { val := true, outTwo := true, place := some c } rfl

/-- An addressed hash's seventeen read words: `EP0`, the T cell, the address word, a zero cell, the
tail run, `CLOSE`, the zero capacity, the slots `x0` and `x1`. -/
def thIns (c0 t a : Tm X) (tail x0 x1 : List (Tm X)) : List (Tm X) :=
  [c0, t, a, kn 0] ++ tail ++ [kClose] ++ zeroRun ++ x0 ++ x1

/-- A chain step's address word: chain `i`, step `j` (`i x^24 + j x^56`). -/
def chainAddr (i j : ℕ) : ℕ := i * 2 ^ 24 + j * 2 ^ 56

/-- **Chain `i` from digit `d` to its end** (`wots_chain`, `steps` steps): the rows of steps `d` to
`steps - 1`, step `j` reading the slot `slot (2 (j - d))`, `slot (2 (j - d) + 1)` and writing the
next one, the last writing the grid's cells `m`, `m + 1` at byte `(8 + 2 i) mod 16`. -/
def wotsChain (c0 tc : Tm X) (slot : ℕ → Tm X) (stream : ℕ → Tm X) (i d steps : ℕ) :
    List (Cmd X) :=
  let m := (8 + 18 * i) / 16
  (List.range' d (steps - d)).map fun j =>
    let u := 2 * (j - d)
    let ins := thIns c0 tc (kn (chainAddr i j)) zeroRun [slot u, slot (u + 1)] pad1
    if j + 1 = steps then
      .keccak ins [stream m, stream (m + 1)] (thFlags ⟨(4 + i) % 8, Nat.mod_lt _ (by decide)⟩)
    else .keccak ins [slot (u + 2), slot (u + 3)] (thFlags 0)

end
end LeanVM.Guest.B1.Sig
