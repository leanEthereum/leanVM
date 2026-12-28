/-
  LeanVM.Guest.B1.Sig.Names

  The names of the signature checks' reference functions: `verify_lean_xmss`, `verify_lean_sphincs`
  and `sp_layer`, each a variable of the guest's.
-/

module

public import LeanVM.Guest.Ref.Lang
import LeanVM.Protocol.KeccakHash

/-!
# The signature checks' names

A reference function (`XmssRef`, `SphincsRef`, `SpLayerRef`) names the words of a guest function's
variables. The hinted ones carry the signature (`XmssSig`, `SphincsSig`): its randomizer, its
chain starts (`start k`, chain `i`'s at `k = 2 i, 2 i + 1`, hinted in one run), its
siblings, its FORS secrets, its counters, and the key grids whose cells hold the chain ends a
digit at its top leaves unwalked.

A run of cells `buf[k]` is the name `buf k`; a value is the two cells of its slot.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest

@[expose] public section

/-! ## leanXMSS -/

/-- The names of `verify_lean_xmss(signer)`. -/
inductive XName where
  /-- `signer`, the claim's pointer. -/
  | signer
  /-- `h[i]`, the claim's hint (`lx_claim`, `CLAIM_HINT` words). -/
  | h (i : ℕ)
  /-- `rnd[j]` (`lx_rand`): `R`'s first sixteen bytes, then its last four in `K`. -/
  | rnd (j : ℕ)
  /-- `edge[j]` (`lx_stream_edge`): the last stream cell's low limb and its high limb's low bytes. -/
  | edge (j : ℕ)
  /-- `spare[j]`, the outputs of the `range_row`s: row `r`'s cells `2 r`, `2 r + 1`. -/
  | spare (j : ℕ)
  /-- `his[w]`, the index above window `w` (`lx_index`). -/
  | his (w : ℕ)
  /-- `windows[w]`, window `w`'s bits in the exponent (`lx_windows`). -/
  | win (w : ℕ)
  /-- `windows[w]`'s range check: its complement (`j = 0`) and the two words it reads. -/
  | rcw (w j : ℕ)
  /-- `digest[j]`. -/
  | dig (j : ℕ)
  /-- `groups[g]`, digit group `g` in the exponent (`lx_digits`). -/
  | grp (g : ℕ)
  /-- `groups[g]`'s range check. -/
  | rc (g j : ℕ)
  /-- `starts[k]`, every chain's hinted start (`wots_chain`): chain `i`'s at `k = 2 i, 2 i + 1`. -/
  | start (k : ℕ)
  /-- Slot cell `u` of chain `i` in arm `v` of its group's dispatch, `u ≥ 2`: each step's fresh
  slot. -/
  | cv (i v u : ℕ)
  /-- `vals[k]`, the key's first two values' slots. -/
  | vals (k : ℕ)
  /-- `grid[k]`, the one-time key's stream from cell `GRID_AT` (`lx_stream` for `1 ≤ k < LX_LAST - GRID_AT`, `grid[0]` zero). -/
  | st (k : ℕ)
  /-- `digit_product` and the encoding's cell after group `g`. -/
  | prod (g : ℕ)
  | encd (g : ℕ)
  /-- `states[j]`, the key's blocks' states. -/
  | state (j : ℕ)
  /-- `cur[k]`, the path's slots (`cur[0..2]` the leaf). -/
  | cur (k : ℕ)
  /-- `sib[k]`, the path's siblings (`lx_sibs`). -/
  | sib (k : ℕ)
  /-- `q[k]`, the windows' parts of the address words below them (`lx_q`). -/
  | q (k : ℕ)
  /-- A temporary of the reference function, numbered by its writer. -/
  | tmp (k : ℕ)
  deriving DecidableEq

/-! ## Values -/

/-- The value a slot's two cells hold: their first `20` bytes. -/
def slotValue (a b : E) : List UInt8 := placedBytes 0 [a, b]

/-- The key's stream cell `GRID_AT = GRID0 - 1 = 4`, the grid's first: cell `0` of the grid is zero, the hinted
cells start at `GRID0 = 5`. -/
def gridStart : ℕ := 4

/-- The place of value `i` of a key's input past its `42`-byte prefix, byte `42 + 20 i`, in the
cells of the grid, which starts at stream byte `16 * gridStart`: the cell it starts in, the even
byte of that cell, and the placed write's `c`. -/
def gridPlace (i : ℕ) : Fin 8 := ⟨(42 + 20 * i) % 16 / 2, by omega⟩

/-- The value at position `i` of a key's input past its `42`-byte prefix, in its grid `st`: grid
cell `k` is stream cell `k + 5`, so the value lies at byte `(42 + 20 i) mod 16` of the grid cells
from `(42 + 20 i) / 16 - 5`, `placedCells` of them. -/
def gridValue (st : ℕ → E) (i : ℕ) : List UInt8 :=
  placedBytes (gridPlace i)
    ((List.range (placedCells (gridPlace i))).map fun k => st ((42 + 20 * i) / 16 - gridStart + k))

/-- A placed value has `20` bytes. -/
theorem length_placedBytes (c : Fin 8) (cs : List E) (h : placedCells c ≤ cs.length) :
    (placedBytes c cs).length = 20 := by
  have hc : 2 * c.val + 20 ≤ 16 * cs.length := by
    have := c.isLt
    simp only [placedCells, placedCellsAt, keccakValueBytes] at h
    omega
  simp only [placedBytes, List.length_take, List.length_drop, keccakValueBytes]
  have : (cs.flatMap fun x => K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length = 16 * cs.length := by
    simpa [LeanVM.Core.Value.Keccak.cellsBytes, LeanVM.Core.Value.Keccak.cellBytes] using
      LeanVM.Core.Value.Keccak.length_cellsBytes cs
  omega

@[simp] theorem length_slotValue (a b : E) : (slotValue a b).length = 20 :=
  length_placedBytes 0 [a, b] (by simp [placedCells, placedCellsAt, keccakValueBytes])

theorem length_gridValue (st : ℕ → E) (i : ℕ) : (gridValue st i).length = 20 :=
  length_placedBytes _ _ (by simp)

end
end LeanVM.Guest.B1.Sig
