/-
  LeanVM.Guest.B1.Sig.WotsRef

  `wots_chain`'s reference commands, shared by leanXMSS and leanSPHINCS, read from the guest's
  source.
-/

module

public import LeanVM.Guest.Ref.Link

/-!
# `wots_chain`, from its source

`wotsChain` is `wots_chain(c, k, his0, stream, i, d, steps)` of `guests/lean_ethereum.py`, either
scheme's chain `i` from its digit `d` to its end, as commands on named words
(`LeanVM.Guest.Ref.Lang`), over any names: the QP cells `c0`, `c1`, the leaf's address cell `cell`,
the step slots `slot u` (the `vals` run the inlined call allocates) and the packed stream's cells
`stream m`. No row at `d = steps`; else step `j` hashes `(CHAIN, leaf, i, j)` and the value, the
first step (`start`) the hinted start, each later one (`chain`) the slot the step before wrote, the
last writing the end into the stream (`sw`). A `KeccakFree` hint writes no cell, so `free_skip` is no
command. A row with no `cap=` reads the shared zero run (`capZero`).

A signature's value the guest takes as a `KeccakFree` hint is in no cell: it is the hinted value of
one `KECCAK` row, and soundness holds for every value with which that row's command holds
(`CmdFits`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref

@[expose] public section

variable {X : Type}

/-- The word of a number below `2^128`, its limbs. -/
def wordN (n : ℕ) : E := word (n % 2 ^ 64) (n / 2 ^ 64)

/-- A constant `K` word. -/
abbrev kn (n : ℕ) : Tm X := .const (word n 0)

/-- The last cell of a block in the odd layout: lane `16`'s closing `0x80` (`PAD_LAST`). -/
abbrev kTop : Tm X := .const (word 0 (2 ^ 63))

/-- The four capacity cells of a fresh row: the shared zero run. -/
def capZero : List (Tm X) := [kn 0, kn 0, kn 0, kn 0]

/-- A chain step's immediate: chain `i`, step `j` (`i x^24 + j x^56`). -/
def chainImm (i j : ℕ) : ℕ := i * 2 ^ 24 + j * 2 ^ 56

/-- A chain step's message cells: `QP0`, `QP1`, the leaf's cell, the value's lanes `a`, `b` (zero
and the `0x01` under `start`, the slot before under `chain`), then zeros and lane `16`'s `0x80`. -/
def chainIns (c0 c1 cell a b : Tm X) : List (Tm X) :=
  [c0, c1, cell, a, b, kn 0, kn 0, kn 0, kTop] ++ capZero

/-- **Chain `i` from digit `d` to its end** (`wots_chain`, `steps` steps): the rows of steps `d` to
`steps - 1`, step `j` writing the slot `slot (2 (j - d))`, `slot (2 (j - d) + 1)` (`trunc`), the last
the stream's cells `m`, `m + 1` at byte `2 (i mod 8)` (`sw`). -/
def wotsChain (c0 c1 cell : Tm X) (slot : ℕ → Tm X) (stream : ℕ → Tm X) (i d steps : ℕ) :
    List (Cmd X) :=
  let m := (48 + 18 * i) / 16 - 3
  let sw : Option (Fin 8) := some ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  (List.range' d (steps - d)).map fun j =>
    let u := 2 * (j - d)
    let ins := if j = d then chainIns c0 c1 cell (kn 0) (kn 65536)
      else chainIns c0 c1 cell (slot (u - 2)) (slot (u - 1))
    let outs := if j + 1 = steps then [stream m, stream (m + 1)] else [slot u, slot (u + 1)]
    let flags : KeccakFlagBits :=
      { odd := true, w0 := true, w1 := true, kp := true, start := j == d, chain := j != d,
        trunc := j + 1 != steps, sw := if j + 1 = steps then sw else none }
    .keccak ins outs (chainImm i j) (.ofBits flags)

/-- **The hinted value `v` fits the command `c`**: `c` is a `KECCAK` that holds with the hinted value
`v` at its words (`KeccakHolds`). A decoder takes `v` from the step its instruction ran at
(`Execution.keccakFreeAt`), where the step's check is this relation. -/
def CmdFits (ρ : X → E) (c : Cmd X) (v : Vector UInt8 18) : Prop :=
  match c with
  | .keccak ins outs imm flags => Core.KeccakHolds flags (ins.map (Tm.eval ρ)) (outs.map (Tm.eval ρ)) imm v
  | _ => False

end
end LeanVM.Guest.B1.Sig
