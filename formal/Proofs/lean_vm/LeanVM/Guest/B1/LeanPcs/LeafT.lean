/-
  LeanVM.Guest.B1.LeanPcs.LeafT

  The bodies of `lean_pcs_leaf0` and `lean_pcs_leaf1` as templates, and `sponge_blocks`' expansion over its
  count of blocks.
-/

module

public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf0»
import LeanVM.Guest.Data.ValNames.«lean_pcs_leaf1»

/-!
# The templates of `lean_pcs_leaf0` and `lean_pcs_leaf1`

`sponge_blocks(msg, blocks, last = 1)` (`LeanVM/Guest/Program/`, inline) is `B` chained `KECCAK`s
over message cells that hold SHAKE256's padding as data (`spongeT`): block `0` reads the first nine
cells over the zero capacity; a later block `k` (`spSumsT`) adds the nine cells from `17k / 2` to
the state the block before wrote, the tail's four cells first, then reads the sums and that state's
capacity. Every block writes the thirteen cells of its state, in the next block's layout, the last
in the odd one, where its first three cells are the digest.

`lean_pcs_leaf0(eqw, query)` (`leanPcsLeaf0T`): its hash (`leanPcsLeaf0H`: the row's `32` cells hinted, the
padding's two cells, the zero/padding run, the sponge's four blocks), the level's weights loaded
through `eqw` (`pl0Load`), the fold of the cells by them (`pl0Fold`), stored at the query's cell
`qFold` (`leanPcsLeaf0R`, a leaf run), and the address of the last state, copied and returned
(`leafEnd`).

`lean_pcs_leaf1(eqw, query)` (`leanPcsLeaf1T`): its hash (`leanPcsLeaf1H`: the row's `48` cells hinted, the
padding's three cells, the run, the sponge's six blocks), the lanes rebuilt three cells for every
two (`pl1Splits`), their dot product with the eq table (`pl1Dot`), the store (`leanPcsLeaf1R`) and the
address likewise.

A value's number is its name's (`val%`): the parameters are the values `0` and `1`, and the hinted
cells start at the value `2`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value

@[expose] public section

/-! ## The sponge -/

/-- The first value of block `k` of a sponge from `kL`: block `0` writes thirteen values, a later
block nine sums and thirteen. -/
def spBs (kL k : ℕ) : ℕ := if k = 0 then kL else kL + 13 + (k - 1) * 22

/-- Cell `c` of the state block `k` writes. -/
def spOut (kL k c : ℕ) : ℕ := if k = 0 then kL + c else spBs kL k + 9 + c

/-- The place of a later block's cell among its nine sums: the tail's cells `4` to `7` first, then
cells `0` to `3`, then cell `8`. Its own inverse. -/
def spPerm (c : ℕ) : ℕ := if c < 4 then 4 + c else if c < 8 then c - 4 else 8

/-- The layout block `k` of `B` writes its state in: the next block's, the last block the odd
one. -/
def spOutOdd (B k : ℕ) : Bool := if k + 1 = B then true else Keccak.inLayout (k + 1)

/-- Block `k`'s flags: read in its layout, the state's thirteen cells written. -/
def spFlags (B k : ℕ) : KeccakFlags :=
  ⟨{ odd := Keccak.inLayout k, state := true, outOdd := spOutOdd B k }, by
    simp [KeccakFlagBits.valid]⟩

/-- Block `k`'s input cell `c < 9`: the message's cell at `pk c`, or the sum of the state's and
the message's. -/
def spInV (pk : ℕ → ℕ) (kL k c : ℕ) : V :=
  if k = 0 then .n (pk c) else .n (spBs kL k + spPerm c)

/-- Block `k`'s capacity cell `c < 4`: the padding run's zeros, or the state the block before
wrote. -/
def spCapV (pr kL k c : ℕ) : V :=
  if k = 0 then .n (pr + 1 + c) else .n (spOut kL (k - 1) (9 + c))

/-- The cells block `k` reads. -/
def spIns (pk : ℕ → ℕ) (pr kL k : ℕ) : List V :=
  (List.range 9).map (spInV pk kL k) ++ (List.range 4).map (spCapV pr kL k) ++ oqZeroSlots pr

/-- The cells block `k` writes. -/
def spOuts (kL k : ℕ) : List V := (List.range 13).map fun c ↦ V.n (spOut kL k c)

/-- Block `k`'s `KECCAK`. -/
def spKeccak (pk : ℕ → ℕ) (pr kL B k : ℕ) : Atom :=
  .keccak (spIns pk pr kL k) (spOuts kL k) (spFlags B k)

/-- A later block's sums: value `i` is the state's cell `spPerm i` plus the message's. -/
def spSumsT (pk : ℕ → ℕ) (kL k : ℕ) : List Stmt :=
  if k = 0 then []
  else (List.range 9).map fun i ↦ Stmt.atom (.add (.n (spBs kL k + i))
    (.n (spOut kL (k - 1) (spPerm i))) (.n (pk (17 * k / 2 + spPerm i))))

/-- Block `k` of a sponge of `B` blocks over the message cells at `pk`. -/
def spBlockT (pk : ℕ → ℕ) (pr kL B k : ℕ) : List Stmt :=
  spSumsT pk kL k ⧺ [.atom (spKeccak pk pr kL B k)]

/-- **`sponge_blocks`' expansion**: `B` blocks over the message cells at `pk`, from the value `kL`,
the zero/padding run at `pr`. -/
def spongeT (pk : ℕ → ℕ) (pr kL B : ℕ) : List Stmt :=
  ((List.range B).map (spBlockT pk pr kL B)).flatten

/-! ## `lean_pcs_leaf0` -/

/-- The functions' parameters: `eqw, query`. -/
def leanPcsLeafParams : List V := [.n 0, .n 1]

/-- `lean_pcs_leaf0`'s message cells: the row's `32` hinted cells, then the padding's two. -/
def pl0Pk (c : ℕ) : ℕ := 2 + c

/-- **The end of a leaf's body**: the address, the value `P`, of the run of thirteen cells from
the value `O`, and its copy, which the body returns. -/
def leafEnd (P O : ℕ) : List Stmt :=
  [.atom (.frameAddr (.n P) ((List.range 13).map fun c ↦ .n (O + c))),
    .atom (.copy (.n (P + 1)) (.n P))]

/-- `lean_pcs_leaf0`'s hash: the row's cells hinted, the padding and the sponge. -/
def leanPcsLeaf0H : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_rows" (.stack ((List.range 32).map fun j ↦ .n (2 + j))))),
      .atom (.const (.n (val% «lean_pcs_leaf0» "pad_lo")) (word 31 0)),
      .atom (.const (.n (val% «lean_pcs_leaf0» "pad_lo" + 1)) (word 0 (2 ^ 63)))] ⧺
    oqPadT (val% «lean_pcs_leaf0» "pad_run") ⧺
    spongeT pl0Pk (val% «lean_pcs_leaf0» "pad_run") (val% «lean_pcs_leaf0» "sponge") 4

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

/-- `lean_pcs_leaf1`'s message cells: the row's `48` hinted cells, then the padding's three. -/
def pl1Pk (c : ℕ) : ℕ := 2 + c

/-- `lean_pcs_leaf1`'s hash: the row's cells hinted, the padding and the sponge. -/
def leanPcsLeaf1H : List Stmt :=
  [.atom (.hint (.witness "lean_pcs_rows" (.stack ((List.range 48).map fun j ↦ .n (2 + j))))),
      .atom (.const (.n (val% «lean_pcs_leaf1» "pad_lo")) (word 31 0)),
      .atom (.const (.n (val% «lean_pcs_leaf1» "pad_lo" + 1)) (word 0 0)),
      .atom (.const (.n (val% «lean_pcs_leaf1» "pad_lo" + 2)) (word 0 (2 ^ 63)))] ⧺
    oqPadT (val% «lean_pcs_leaf1» "pad_run") ⧺
    spongeT pl1Pk (val% «lean_pcs_leaf1» "pad_run") (val% «lean_pcs_leaf1» "sponge") 6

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
