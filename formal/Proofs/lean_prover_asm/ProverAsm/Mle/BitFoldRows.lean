module

public import ProverAsm.Mle.BitFold
import Mathlib.Tactic.Ring

/-!
# `BitFold::fold_block_pair`

Rust-shaped models of `fold_row_lookup` and `portable::Imp::fold_block_pair`
(`crates/prover/primitives/src/bit_fold.rs`), the row-major fold of the pinned tier, over the byte
tables of `bitFoldNew`.

A row of `A` bytes folds to the sum of the weights of its set bits, bit `s` of the row being bit
`s % 8` of byte `s / 8` (`foldRowLookup_eq`); read through the byte tables it is the sum of the
specification's `byteSums` entries at the row's bytes (`foldRowLookup_byteSums`), as `wordDot` reads
them. `fold_block_pair` folds each row of two runs of bytes, the second weighed by its own weights,
and zeroes the slots past the rows (`foldBlockPair_eq`).
-/

namespace ProverAsm.Mle

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr Finset

@[expose] public section

/-- The sum of the weights `w s`, `s < n`, of the set bits `s` of a row of bytes: bit `s` is bit
`s % 8` of byte `s / 8`. -/
def bitDot (w : Nat → E) (row : Nat → UInt8) (n : Nat) : E :=
  ∑ s ∈ range n, if (row (s / 8)).toNat.testBit (s % 8) then w s else 0

/-- `BLOCK`: rows folded per call. -/
def block : Nat := 64

/-- `fold_row_lookup(tables, row)` on a row of `chunks` bytes:
`row.iter().zip(tables).map(|(&v, sums)| sums[usize::from(v)]).sum()`. -/
def foldRowLookup (tables : Nat → Buf E) (row : Nat → UInt8) (chunks : Nat) : E :=
  forRange chunks (fun j acc ↦ acc + tables j (row j).toNat) 0

/-- `portable::Imp::fold_block_pair(self, tail, head_rows, tail_rows, out)` on `n` rows of `a` and
`b` bytes: slot `p < n` is the head row's fold plus the tail row's, then `out[n..].fill(ZERO)`. -/
def foldBlockPair (self tail : BitFoldM) (a b n : Nat) (headRows tailRows : Nat → Nat → UInt8)
    (out : Buf E) : Buf E :=
  let out := forRange n (fun p out ↦ Function.update out p
    (foldRowLookup self.tables (headRows p) a + foldRowLookup tail.tables (tailRows p) b)) out
  writeRange out n (block - n) fun _ ↦ 0

/-- **The byte tables' fold of a row is the specification's `byteSums` read at its bytes.** -/
theorem foldRowLookup_byteSums (weights : Array E) (row : Nat → UInt8) (chunks : Nat) :
    foldRowLookup (bitFoldNew weights).tables row chunks =
      ∑ j ∈ range chunks, (byteSums fun t ↦ weights.getD (8 * j + t) 0).getD (row j).toNat 0 := by
  rw [foldRowLookup, forRange_add_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [bitFoldNew, lookupTables]
  exact lookupTable_eq _ (row j).toNat_lt

/-- **A row folds to the sum of the weights of its set bits.** -/
theorem foldRowLookup_eq (weights : Array E) (row : Nat → UInt8) (chunks : Nat) :
    foldRowLookup (bitFoldNew weights).tables row chunks =
      bitDot (fun s ↦ weights.getD s 0) row (8 * chunks) := by
  rw [foldRowLookup_byteSums, bitDot, Nat.mul_comm, sum_range_mul_blocks]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [byteSums_getD _ (row j).toNat_lt, subsetSum]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  rw [mem_range] at ho
  have hdiv : (j * 8 + o) / 8 = j := by omega
  have hmod : (j * 8 + o) % 8 = o := by omega
  rw [hdiv, hmod, Nat.mul_comm 8 j]

/-- **`fold_block_pair` folds each row**: with `n ≤ BLOCK` rows, slot `p < n` is the head row's
sum of weights plus the tail row's, and the slots `n ≤ p < BLOCK` are zero. -/
theorem foldBlockPair_eq (headW tailW : Array E) (a b n : Nat) (hn : n ≤ block)
    (headRows tailRows : Nat → Nat → UInt8) (out : Buf E) (p : Nat) (hp : p < block) :
    foldBlockPair (bitFoldNew headW) (bitFoldNew tailW) a b n headRows tailRows out p =
      if p < n then
        bitDot (fun s ↦ headW.getD s 0) (headRows p) (8 * a) +
          bitDot (fun s ↦ tailW.getD s 0) (tailRows p) (8 * b)
      else 0 := by
  simp only [foldBlockPair]
  by_cases h : p < n
  · rw [writeRange_of_not_mem _ _ _ _ (Or.inl h), ite_eq_left h, ← foldRowLookup_eq,
      ← foldRowLookup_eq]
    have hv := forRange_value (fun p out ↦ Function.update out p
      (foldRowLookup (bitFoldNew headW).tables (headRows p) a +
        foldRowLookup (bitFoldNew tailW).tables (tailRows p) b)) 0 1 (fun _ ↦ 1)
      (fun p _ ↦ foldRowLookup (bitFoldNew headW).tables (headRows p) a +
        foldRowLookup (bitFoldNew tailW).tables (tailRows p) b) (fun _ ↦ le_rfl)
      (fun j bf x hx ↦ Function.update_of_ne (by omega) _ _)
      (fun j bf o ho ↦ by
        obtain rfl : o = 0 := by omega
        simp)
      out n p 0 h Nat.one_pos
    simpa using hv
  · rw [ite_eq_right h]
    have h' : p = n + (p - n) := by omega
    rw [h', writeRange_of_lt _ _ _ _ (by omega)]

end

end ProverAsm.Mle
