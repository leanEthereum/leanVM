/-
  LeanVM.Guest.B1.Sig.PlacedZeroK.LPass

  `main_loop4`'s analysis' pass over its chunks: each chunk's facts and the returned facts, written out at
  elaboration (`kernel_val`), and the claims `L0` and `L1` check of them.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs
import LeanVM.Guest.KernelVal

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Core

@[expose] public section

/-- The facts after chunk `0`; each `lA (i + 1)` is chunk `i`'s from `lA i` (`passStep`). -/
kernel_val lA1 : ℕ := passStep rawSSmK [] 0 (lCs.getD 0 [])
kernel_val lA2 : ℕ := passStep rawSSmK [] lA1 (lCs.getD 1 [])
kernel_val lA3 : ℕ := passStep rawSSmK [] lA2 (lCs.getD 2 [])
kernel_val lA4 : ℕ := passStep rawSSmK [] lA3 (lCs.getD 3 [])
kernel_val lA5 : ℕ := passStep rawSSmK [] lA4 (lCs.getD 4 [])
kernel_val lA6 : ℕ := passStep rawSSmK [] lA5 (lCs.getD 5 [])
kernel_val lA7 : ℕ := passStep rawSSmK [] lA6 (lCs.getD 6 [])
kernel_val lA8 : ℕ := passStep rawSSmK [] lA7 (lCs.getD 7 [])
kernel_val lA9 : ℕ := passStep rawSSmK [] lA8 (lCs.getD 8 [])
kernel_val lA10 : ℕ := passStep rawSSmK [] lA9 (lCs.getD 9 [])
kernel_val lA11 : ℕ := passStep rawSSmK [] lA10 (lCs.getD 10 [])
kernel_val lA12 : ℕ := passStep rawSSmK [] lA11 (lCs.getD 11 [])
kernel_val lA13 : ℕ := passStep rawSSmK [] lA12 (lCs.getD 12 [])
kernel_val lA14 : ℕ := passStep rawSSmK [] lA13 (lCs.getD 13 [])
kernel_val lA15 : ℕ := passStep rawSSmK [] lA14 (lCs.getD 14 [])
kernel_val lA16 : ℕ := passStep rawSSmK [] lA15 (lCs.getD 15 [])
kernel_val lA17 : ℕ := passStep rawSSmK [] lA16 (lCs.getD 16 [])
kernel_val lA18 : ℕ := passStep rawSSmK [] lA17 (lCs.getD 17 [])

/-- **The facts the pass returns.** -/
kernel_val lP : ℕ := (anL rawSSmK [] lA18 lLast).2.getD 0

/-- The facts before chunk `i`. -/
noncomputable def lS (i : ℕ) : ℕ :=
  [0, lA1, lA2, lA3, lA4, lA5, lA6, lA7, lA8, lA9, lA10, lA11, lA12, lA13, lA14, lA15, lA16, lA17, lA18].getD i 0

/-- **Chunk `i`'s claims**: the pass's step from `lS i` falls through to `lS (i + 1)` (`passStep`, not `0`), and
the check's from `lP` passes (`ChunkOk`). -/
def lChunk (i : ℕ) : Prop :=
  lS (i + 1) ≠ 0 ∧ passStep rawSSmK [] (lS i) (lCs.getD i []) = lS (i + 1) ∧
    ChunkOk rawSSmK rawSRp [] lP lNF [] lOk lCs i

noncomputable instance (i : ℕ) : Decidable (lChunk i) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end

end LeanVM.Guest.B1.Sig.PlacedZero
