module

public import ProverAsm.Model.Whir.Recursive.Basic
import Mathlib.Tactic.Ring

/-!
# A deeper level's commitment, as the Rust encodes it

`ligero_commit_ext(poly, log_msg_cols, log_num_interleaved, log_inv_rate)`
(`crates/prover/pcs/src/whir.rs`): the `E` polynomial `poly`, `2^log_num_interleaved` lanes of
`2^log_msg_cols` entries, row-major (entry `v` of lane `j` at `j + 2^log_num_interleaved·v`), is
read as its `K` words (`words`, three per element, limb `0` first), a row-major message of
`row_words = 3·2^log_num_interleaved` columns. The interleaved encode
(`AdditiveNttF64::encode_interleaved_with`, with `standard(log_msg_cols + log_inv_rate)`'s
twiddles) encodes each column, and the Merkle builder (`MerkleBuilder::new(block_len, row_words,
row_words, row_words)`) hashes one leaf per row of the codeword, its `row_words` words, as the
encode finishes each block of rows.

The encode and the builder are callees with the specification's meanings: a column's codeword is
`ntt` of the column (the NTT model, `ProverAsm.Model.Ntt`), and the builder's tree is `buildTreeM`
of the rows (the Merkle model, `ProverAsm.Model.Merkle`), which the commit move's word stands for.
Whether the encode keeps the codeword before its deep layers (`REBUILD_OVER_STORE`) decides what
it stores, not the rows.

`ligeroCommitExt_eq` proves the rows the specification's `levelWordFast`.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Recursive

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile

/-- `words(poly)`, word `i`: limb `i mod 3` of element `⌊i / 3⌋`. -/
def wordAt (poly : Array E) (i : Nat) : K :=
  (poly.getD (i / 3) 0).limb ⟨i % 3, Nat.mod_lt _ (by decide)⟩

/-- The interleaved encode's codewords: column `c < row_words` of the row-major message, its
entry `v` the word `c + row_words·v`, encoded on `2^(log_msg_cols + log_inv_rate)` positions. -/
def ligeroCodes (poly : Array E) (logMsgCols logNumInterleaved logInvRate : Nat) :
    Array (Array K) :=
  let rowWords := 3 * 2 ^ logNumInterleaved
  let tws := nttTwiddles (logMsgCols + logInvRate) logMsgCols
  Array.ofFn (n := rowWords) fun c ↦
    ntt tws logMsgCols logInvRate
      (Array.ofFn (n := 2 ^ logMsgCols) fun v ↦ wordAt poly (c.val + rowWords * v.val))

/-- Row `p` of the codeword: its `row_words` columns' entries at `p`, the leaf it is hashed
from. -/
def ligeroRow (rowWords : Nat) (codes : Array (Array K)) (p : Nat) : List K :=
  (List.range rowWords).map fun c ↦ (codes.getD c #[]).getD p 0

/-- **`ligero_commit_ext`'s committed rows**: the codewords computed once, then the rows read
from them (`macro_inline`, so that the codewords are evaluated before the closure is formed). -/
@[macro_inline] def ligeroCommitExt (poly : Array E) (logMsgCols logNumInterleaved logInvRate : Nat) :
    Word :=
  ligeroRow (3 * 2 ^ logNumInterleaved) (ligeroCodes poly logMsgCols logNumInterleaved logInvRate)

/-! ## The rows are the specification's -/

theorem ligeroCodes_eq (poly : Array E) (κ k R : Nat) :
    ligeroCodes poly κ k R = levelCodes κ k R poly := by
  unfold ligeroCodes levelCodes
  dsimp only
  congr 1
  funext jl
  congr 2
  funext v
  unfold wordAt
  have h1 : (jl.val + 3 * 2 ^ k * v.val) / 3 = jl.val / 3 + 2 ^ k * v.val := by
    rw [Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide)]
  have h2 : (jl.val + 3 * 2 ^ k * v.val) % 3 = jl.val % 3 := by
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  simp only [h1, h2]

/-- `row_words = 3·2^k` columns read in order are the `2^k` lanes' three limbs. -/
theorem map_range_three (h : Nat → K) :
    ∀ n, (List.range (3 * n)).map h = (List.range n).flatMap fun j ↦ [h (3 * j), h (3 * j + 1), h (3 * j + 2)]
  | 0 => rfl
  | n + 1 => by
    rw [show 3 * (n + 1) = 3 * n + 3 by ring, List.range_add, List.map_append, map_range_three h n]
    simp [List.range_succ, List.flatMap_append]

/-- **`ligero_commit_ext` commits the specification's word**: its rows are `levelWordFast`'s. -/
theorem ligeroCommitExt_eq (poly : Array E) (κ k R : Nat) :
    ligeroCommitExt poly κ k R = levelWordFast κ k R poly := by
  funext p
  simp only [ligeroCommitExt, levelWordFast, ligeroRow, ligeroCodes_eq, levelWordFast.levelWordOf]
  exact map_range_three (fun c ↦ ((levelCodes κ k R poly).getD c #[]).getD p 0) (2 ^ k)

end ProverAsm.Model.Whir.Recursive

end
