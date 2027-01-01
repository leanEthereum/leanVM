/-
  LeanVM.Guest.B1.Da.Interface

  The interface of B1's LeanDA functions: what `da_verify` and its helpers compute, and the
  statements that their core IR computes it.
-/

module

public import LeanVM.Guest.B1.Digest.Interface
public import LeanVM.Guest.B1.LeanPcs.NodeCells
public import Security.GuestSoundness
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.Data.NameStrings

/-!
# LeanDA: meanings

For each function of the guest (`LeanVM/Guest/Program/`, G
below) its meaning on its argument and return words, and `…_sound_Spec`: its core
IR relation (`coreProgram.Rel`) gives the meaning. A `…_Spec` is a definition (a `Prop`); its
proof is the theorem `…_holds` of the family's modules. The functions building the dual codeword
(`da_vector` and its callees) have their meanings in `VectorDefs`.

| function | meaning |
| --- | --- |
| `da_verify` | on the count table (`CountWords`), `Da.MatrixWitness.Opens` (`Security/GuestSoundness.lean`): a matrix of `1..LeanDa.maxRows` codewords committed to the returned root (`LeanDa.commitCells` of the matrix, `LeanDa.commitCodewords` level by level), orthogonal to the dual codeword of the returned challenge |
| `da_padding` | `n_blob = g^r`, `1 ≤ r ≤ LeanDa.maxRows`, and `g^(LeanDa.maxRows - r)` padding rows |
| `da_verify_cell` | one cell's digest (`LeanDa.listCellDigestWithHash`), as `digestCells1`, and its dot product with the column's weights |
| `da_levels__L{n}_L{k}` | the Merkle root over `n = 2^k` leaves (`LeanDa.treeRootWithHash`), each node three cells (`digestCells1`) |

The trees: a node is a SHAKE256-320 digest (`LeanPcs.Digest320`), held as three cells in layout
`1` (leanPCS's `digestCells1`); an internal node is the digest of its children's 80 bytes (`nodeOf`);
`nodeRoot k leaves` is the root over `2^k` leaves, level by level as `da_levels` builds it
(`LeanDa.treeLevelWithHash`).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-! ## Shared vocabulary -/

-- leanPCS's node and its three cells, in layout `1` `(0, d0) (d1, d2) (d3, d4)`.
export LeanPcs (digestCells1 nodeOf nodeOf_eq)

/-- One level of a tree. -/
def nodeLevel (nodes : List LeanPcs.Digest320) : List LeanPcs.Digest320 :=
  (List.range (nodes.length / 2)).map fun i ↦
    nodeOf (nodes.getD (2 * i) default) (nodes.getD (2 * i + 1) default)

/-- The root over `2^k` leaves, `k` levels up. -/
def nodeRoot : ℕ → List LeanPcs.Digest320 → LeanPcs.Digest320
  | 0, nodes => nodes.headD default
  | k + 1, nodes => nodeRoot k (nodeLevel nodes)

/-- The cells of a list of nodes, three a node. -/
def treeCells (nodes : List LeanPcs.Digest320) : List E := nodes.flatMap digestCells1

/-- `da_verify_cell`'s returns: its symbols' digest, three cells in layout `1`, then their dot
product with the weights. -/
def cellRets (syms ws : List E) : List E :=
  digestCells1 (LeanDa.shakeOver keccakF1600 (cellsBytes syms)) ++
    [((List.range LeanDa.cellSymbols).map fun e ↦ ws.getD e 0 * syms.getD e 0).sum]

/-! ## `da_verify` -/

/-- **The count table** at `bb`: `bb[g^v] = v` for every count `v ≤ LeanDa.maxRows`, the words
`da_verify` reads its count's off (`main`'s window table `tabs`). -/
def CountWords (rd : Reader) (bb : E) : Prop := ∀ v ≤ LeanDa.maxRows, LoadHolds rd bb v (word v 0)

/-! ## `da_padding` -/

/-- **`da_padding(n_blob_g)`**: `n_blob = g^r` for `1 ≤ r ≤ LeanDa.maxRows`, and the function
returns `g^(LeanDa.maxRows - r)`, the padding rows' count. -/
def MeaningDaPadding (_rd : Reader) : List E → List E → Prop
  | [nb], rets => ∃ r, 1 ≤ r ∧ r ≤ LeanDa.maxRows ∧ nb = gen ^ r ∧ rets = [gen ^ (LeanDa.maxRows - r)]
  | _, _ => False

/-- `da_padding`'s core IR gives its meaning, on a memory image. -/
def da_padding_sound_Spec : Prop :=
  ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd fn_idx% «da_padding» args rets → MeaningDaPadding rd args rets

/-! ## `da_levels` -/

/-- The name of `da_levels`' specialization at `2^k` leaves, `da_levels__L{2^k}_L{k}`, for `k` up to
a row's own tree (`DlDepth`). -/
def daLevelsName (k : ℕ) : FnId :=
  [0, 0, 0, 0, 0, fn_idx% «da_levels__L32_L5», 0, fn_idx% «da_levels__L128_L7»].getD k 0

/-- **The depths `da_levels` is specialized at**: the tree over the matrix's blob roots,
`k = DA_LOG_MAX_ROWS`, and a row's own tree over its cells, `k = DA_BLOCK_BITS`. -/
def DlDepth (k : ℕ) : Prop := k = guest_const% DA_LOG_MAX_ROWS ∨ k = guest_const% DA_BLOCK_BITS

instance (k : ℕ) : Decidable (DlDepth k) := inferInstanceAs (Decidable (_ ∨ _))

/-- **The specification's row cap is the guest's**: `LeanDa.maxRows` is `DA_MAX_ROWS`. -/
theorem maxRows_eq : LeanDa.maxRows = guest_const% DA_MAX_ROWS := by decide

/-- **`da_levels(tree, 2^k, k)`**: where the cells at `tree` are `2^k` leaves (three cells each),
the function returns the root's cells (`nodeRoot`). The function does not check the leaves' layout:
on other cells nothing is claimed. -/
def MeaningDaLevels (k : ℕ) (rd : Reader) : List E → List E → Prop
  | [tree], rets => ∀ leaves : List LeanPcs.Digest320, leaves.length = 2 ^ k →
      ReadsAt rd tree (treeCells leaves) → rets = digestCells1 (nodeRoot k leaves)
  | _, _ => False

/-- `da_levels`' specializations (`DlDepth`) compute their meanings. -/
def da_levels_sound_Spec : Prop :=
  ∀ k, DlDepth k → ∀ (rd : Reader) (args rets : List E),
    coreProgram.Rel rd (daLevelsName k) args rets → MeaningDaLevels k rd args rets

/-! ## The functions, found -/

theorem find_da_verify :
    coreProgram.find? fn_idx% «da_verify» = some fn% «da_verify» :=
  find% «da_verify»

theorem find_da_padding :
    coreProgram.find? fn_idx% «da_padding» = some fn% «da_padding» :=
  find% «da_padding»

theorem find_da_verify_cell :
    coreProgram.find? fn_idx% «da_verify_cell» = some fn% «da_verify_cell» :=
  find% «da_verify_cell»

theorem find_da_vector :
    coreProgram.find? fn_idx% «da_vector» = some fn% «da_vector» :=
  find% «da_vector»

theorem find_da_column_offsets :
    coreProgram.find? fn_idx% «da_column_offsets» = some fn% «da_column_offsets» :=
  find% «da_column_offsets»

theorem find_da_expand_L6_L7 :
    coreProgram.find? fn_idx% «da_expand__L6_L7» = some fn% «da_expand__L6_L7» :=
  find% «da_expand__L6_L7»

theorem find_da_factors_L13_L7_L0 :
    coreProgram.find? fn_idx% «da_factors__L13_L7_L0» = some fn% «da_factors__L13_L7_L0» :=
  find% «da_factors__L13_L7_L0»

theorem find_da_expand_L13_L7 :
    coreProgram.find? fn_idx% «da_expand__L13_L7» = some fn% «da_expand__L13_L7» :=
  find% «da_expand__L13_L7»

theorem find_da_factors_L6_L7_L128 :
    coreProgram.find? fn_idx% «da_factors__L6_L7_L128» = some fn% «da_factors__L6_L7_L128» :=
  find% «da_factors__L6_L7_L128»

end
end LeanVM.Guest.B1.Da
