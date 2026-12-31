/-
  LeanVM.Guest.B1.LeanPcs.LeafT

  The bodies of `lean_pcs_leaf0` and `lean_pcs_leaf1` as templates, their hash over the counts of cells and
  blocks.
-/

module

public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf1»

/-!
# The templates of `lean_pcs_leaf0` and `lean_pcs_leaf1`

`leafHashT m B` hints a row's `m` cells, the values from `2`, and hashes them, `keccak_cells cells st (pad :=
LEAN_PCS_PAD) (out_odd := true)` (`LeanVM/Guest/Program/`): `B` chained `KECCAK`s, the halves of the cells two
blocks share hinted before (`halvesT`), SHAKE256's padding added in the last block as constants, the last state
written in the odd layout, where its first three cells are the digest. A leaf's body (`leanPcsLeaf0T`,
`leanPcsLeaf1T`) hashes its row's cells, stores the row's fold at the query's cell `qFold` and returns the address
of the last state.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value

@[expose] public section

/-! ## The hash -/

/-- The values of the sum of word `c` of block `k` start after this many of the block's: one for each word before it, and
one more for the padding's first byte, in the cell `m`; the words past it, but the last, have none. -/
def lfOff (m k c : ℕ) : ℕ := if 17 * k / 2 + c ≤ m then c else m - 17 * k / 2 + 2

/-- The values of block `k ≥ 1`'s sums. -/
def lfSums (m B k : ℕ) : ℕ := if k + 1 = B then m - 17 * k / 2 + 4 else 9

/-- Cell `c` of the state block `k` of `B` writes, the hash's first value `kL`. -/
def lfOut (m B kL k c : ℕ) : ℕ := if k = 0 then kL + c else oqBs kL k + lfSums m B k + c

/-- The value of word `c < 9` of block `k ≥ 1`: the state's cell plus the message's, or the state's cell where the padded
message is zero. -/
def lfIn (m B kL k c : ℕ) : ℕ :=
  if 17 * k / 2 + c < m then oqBs kL k + c
  else if 17 * k / 2 + c = m ∨ c = 8 then oqBs kL k + lfOff m k c + 1
  else lfOut m B kL (k - 1) c

/-- The sum of word `c < 9` of block `k ≥ 1`: the state's cell plus the row's word (`halfWord`, the halves from `h`), or
the padding's first byte or last. -/
def lfSumT (m B h kL k c : ℕ) : List Stmt :=
  let t := oqBs kL k + lfOff m k c
  if 17 * k / 2 + c < m then
    [.atom (.add (.n t) (.n (lfOut m B kL (k - 1) c)) (.n (halfWord B (2 + ·) h k c)))]
  else if 17 * k / 2 + c = m ∨ c = 8 then
    [.atom (.const (.n t) (if 17 * k / 2 + c = m then word 31 0 else word 0 (2 ^ 63))),
      .atom (.add (.n (t + 1)) (.n (lfOut m B kL (k - 1) c)) (.n t))]
  else []

/-- The words block `k` reads: the row's over the zero capacity (the padding run's zeros, from `pr + 1`) for the first,
else its sums and the capacity of the state before. -/
def lfIns (m B h pr kL k : ℕ) : List V :=
  if k = 0 then (List.range 9).map (fun c ↦ V.n (halfWord B (2 + ·) h 0 c)) ++
    (List.range 4).map fun c ↦ V.n (pr + 1 + c)
  else (List.range 9).map (fun c ↦ V.n (lfIn m B kL k c)) ++
    (List.range 4).map fun c ↦ V.n (lfOut m B kL (k - 1) (9 + c))

/-- Block `k`'s `KECCAK`: read in its layout, its state written in the next block's, the last block's in the odd one. -/
def lfKeccak (m B h pr kL k : ℕ) : Atom :=
  .keccak (lfIns m B h pr kL k) ((List.range 13).map fun c ↦ V.n (lfOut m B kL k c))
    (Ref.absorbFlags (.state .odd) B k)

/-- Block `k` of a leaf's hash. -/
def lfBlockT (m B h pr kL k : ℕ) : List Stmt :=
  (if k = 0 then [] else ((List.range 9).map (lfSumT m B h kL k)).flatten) ⧺ [.atom (lfKeccak m B h pr kL k)]

/-- **A row's `m` cells hinted from the value `2` and hashed in `B` blocks**: the halves of the shared cells after them,
the zero/padding run at `pr`, the blocks' values from `kL`. -/
def leafHashT (m B pr kL : ℕ) : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_rows" (.stack ((List.range m).map fun j ↦ .n (2 + j)))))] ⧺
    halvesT (B / 2) (2 + ·) (2 + m) ⧺ oqPadT pr ⧺ ((List.range B).map (lfBlockT m B (2 + m) pr kL)).flatten

/-! ## `lean_pcs_leaf0` -/

/-- The functions' parameters: `eqw, query`. -/
def leanPcsLeafParams : List V := [.n 0, .n 1]

/-- **The end of a leaf's body**: the address, the value `P`, of the run of thirteen cells from
the value `O`, and its copy, which the body returns. -/
def leafEnd (P O : ℕ) : List Stmt :=
  [.atom (.frameAddr (.n P) ((List.range 13).map fun c ↦ .n (O + c))),
    .atom (.copy (.n (P + 1)) (.n P))]

/-- `lean_pcs_leaf0`'s hash: the row's `32` cells, in four blocks. -/
def leanPcsLeaf0H : List Stmt :=
  leafHashT 32 4 (val% «lean_pcs_leaf0» "pad_run") (val% «lean_pcs_leaf0» "sponge")

/-- `lean_pcs_leaf0`'s weights: the level's `24` words, loaded through `eqw`. -/
def pl0Load : List Stmt := l0LoadT (.n 0) (val% «lean_pcs_leaf0» "weights") eqw0

/-- `lean_pcs_leaf0`'s fold of the row's cells by the weights. -/
def pl0Fold : List Stmt := l0FoldT 0 (val% «lean_pcs_leaf0» "weights") 2 (val% «lean_pcs_leaf0» "dot")

/-- `lean_pcs_leaf0`'s run: its hash, the weights loaded, and the fold, stored at the query's fold
cell. -/
def leanPcsLeaf0R : List Stmt :=
  leanPcsLeaf0H ⧺ pl0Load ⧺ pl0Fold ⧺ [.atom (.load (.n (val% «lean_pcs_leaf0» "fold")) (.n 1) qFold)]

/-- `lean_pcs_leaf0`'s atoms. -/
def leanPcsLeaf0A : List Stmt :=
  leanPcsLeaf0R ⧺ leafEnd (val% «lean_pcs_leaf0» "node") (val% «lean_pcs_leaf0» "digest")

/-- **`lean_pcs_leaf0`'s body.** -/
def leanPcsLeaf0T : List Stmt := leanPcsLeaf0A ⧺ [.ret [.n (val% «lean_pcs_leaf0» "node" + 1)]]

/-! ## `lean_pcs_leaf1` -/

/-- A later level's row: `32` lanes of `E`, `48` cells. -/
def pl1Oq : Oq := ⟨0, 5, 0⟩

/-- `lean_pcs_leaf1`'s hash: the row's `48` cells, in six blocks. -/
def leanPcsLeaf1H : List Stmt :=
  leafHashT 48 6 (val% «lean_pcs_leaf1» "pad_run") (val% «lean_pcs_leaf1» "sponge")

/-- `lean_pcs_leaf1`'s lanes, rebuilt from the row's cells. -/
def pl1Splits : List Stmt := oqSplitsT pl1Oq 2 (val% «lean_pcs_leaf1» "lanes")

/-- `lean_pcs_leaf1`'s dot product of the lanes with the eq table at `eqw`. -/
def pl1Dot : List Stmt :=
  dotT (.n 0) (val% «lean_pcs_leaf1» "dot") (oqLane (val% «lean_pcs_leaf1» "lanes")) 32

/-- `lean_pcs_leaf1`'s run: its hash, the lanes, and their dot product with the eq table, stored at
the query's fold cell. -/
def leanPcsLeaf1R : List Stmt :=
  leanPcsLeaf1H ⧺ pl1Splits ⧺ pl1Dot ⧺ [.atom (.load (.n (val% «lean_pcs_leaf1» "fold")) (.n 1) qFold)]

/-- `lean_pcs_leaf1`'s atoms. -/
def leanPcsLeaf1A : List Stmt :=
  leanPcsLeaf1R ⧺ leafEnd (val% «lean_pcs_leaf1» "node") (val% «lean_pcs_leaf1» "digest")

/-- **`lean_pcs_leaf1`'s body.** -/
def leanPcsLeaf1T : List Stmt := leanPcsLeaf1A ⧺ [.ret [.n (val% «lean_pcs_leaf1» "node" + 1)]]

/-- `lean_pcs_leaf0` and `lean_pcs_leaf1`: `lean_pcs_leaf0` at place `0`. -/
def leanPcsLeafNames : List FnId := [fn_idx% «lean_pcs_leaf0», fn_idx% «lean_pcs_leaf1»]

/-- The body of the leaf function at place `i`. -/
def leanPcsLeafT (i : ℕ) : List Stmt := if i = 0 then leanPcsLeaf0T else leanPcsLeaf1T

end
end LeanVM.Guest.B1.LeanPcs
