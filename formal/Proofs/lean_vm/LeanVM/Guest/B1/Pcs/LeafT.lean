/-
  LeanVM.Guest.B1.Pcs.LeafT

  The bodies of `pcs_leaf0` and `pcs_leaf1` as templates, and `sponge_blocks`' expansion over its
  count of blocks.
-/

module

public import LeanVM.Guest.B1.Opening.Level0T
public import LeanVM.Guest.Data.NameStrings

/-!
# The templates of `pcs_leaf0` and `pcs_leaf1`

`sponge_blocks(msg, blocks, last = 1)` (`guests/lean_ethereum.py`, inline) is `B` chained `KECCAK`s
over message cells that hold SHAKE256's padding as data (`spongeT`): block `0` reads the first nine
cells over the zero capacity; a later block `k` (`spSumsT`) adds the nine cells from `17k / 2` to the
state the block before wrote, the tail's four cells first, then reads the sums and that state's
capacity. Every block writes the thirteen cells of its state, in the next block's layout, the last
in the odd one, where its first three cells are the digest.

`pcs_leaf0(eqw, query)` (`pcsLeaf0T`): the row's `64` words hinted and packed two a cell
(`l0PackT`), the padding's two cells, the zero/padding run, the sponge's four blocks, the fold as
the row's dot product with the eq table (`l0DotT`), stored at the query's cell `qFold`, and the
address of the last state, copied and returned.

`pcs_leaf1(eqw, query)` (`pcsLeaf1T`): the row's `48` cells hinted, the padding's three cells, the
run, the sponge's six blocks, the lanes rebuilt three cells for every two (`oqSplitsT`), their dot
product with the eq table (`dotT`), the store and the address likewise.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value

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

/-! ## `pcs_leaf0` -/

/-- The functions' parameters: `eqw, query`. -/
def pcsLeafParams : List V := [.n 0, .n 1]

/-- The row's packs: cell `i` of the leaf is the words `2i`, `2i + 1`, at the value `68 + 3i`. -/
def pl0PacksT : List Stmt :=
  ((List.range 32).map fun i ↦ l0PackT (2 + 2 * i) (2 + 2 * i + 1) (66 + 3 * i)).flatten

/-- `pcs_leaf0`'s message cells: the row's `32` packed cells, then the padding's two. -/
def pl0Pk (c : ℕ) : ℕ := if c < 32 then 68 + 3 * c else 130 + c

/-- `pcs_leaf0`'s atoms. -/
def pcsLeaf0A : List Stmt :=
  [.atom (.hint (.witness "pcs_rows" (.stack ((List.range 64).map fun j ↦ .n (2 + j)))))] ⧺
    pl0PacksT ⧺
    [.atom (.const (.n 162) (word 31 0)), .atom (.const (.n 163) (word 0 (2 ^ 63)))] ⧺
    oqPadT 164 ⧺ spongeT pl0Pk 164 169 4 ⧺ l0DotT 0 248 (.n 0) 2 ⧺
    [.atom (.load (.n 438) (.n 1) qFold),
      .atom (.frameAddr (.n 439) ((List.range 13).map fun c ↦ .n (235 + c))),
      .atom (.copy (.n 440) (.n 439))]

/-- **`pcs_leaf0`'s body.** -/
def pcsLeaf0T : List Stmt := pcsLeaf0A ⧺ [.ret [.n 440]]

/-! ## `pcs_leaf1` -/

/-- A later level's row: `32` lanes of `E`, `48` cells. -/
def pl1Oq : Oq := ⟨0, 5, 0⟩

/-- `pcs_leaf1`'s message cells: the row's `48` hinted cells, then the padding's three. -/
def pl1Pk (c : ℕ) : ℕ := 2 + c

/-- `pcs_leaf1`'s atoms. -/
def pcsLeaf1A : List Stmt :=
  [.atom (.hint (.witness "pcs_rows" (.stack ((List.range 48).map fun j ↦ .n (2 + j))))),
      .atom (.const (.n 50) (word 31 0)), .atom (.const (.n 51) (word 0 0)),
      .atom (.const (.n 52) (word 0 (2 ^ 63)))] ⧺
    oqPadT 53 ⧺ spongeT pl1Pk 53 58 6 ⧺ oqSplitsT pl1Oq 2 181 ⧺
    dotT (.n 0) 341 (oqLane 181) 32 ⧺
    [.atom (.load (.n 435) (.n 1) qFold),
      .atom (.frameAddr (.n 436) ((List.range 13).map fun c ↦ .n (168 + c))),
      .atom (.copy (.n 437) (.n 436))]

/-- **`pcs_leaf1`'s body.** -/
def pcsLeaf1T : List Stmt := pcsLeaf1A ⧺ [.ret [.n 437]]

/-- `pcs_leaf0` and `pcs_leaf1`: `pcs_leaf0` at place `0`. -/
def pcsLeafNames : List FnId := [fn_idx% «pcs_leaf0», fn_idx% «pcs_leaf1»]

/-- The body of the leaf function at place `i`. -/
def pcsLeafT (i : ℕ) : List Stmt := if i = 0 then pcsLeaf0T else pcsLeaf1T

end
end LeanVM.Guest.B1.Pcs
