import ProverAsm.Model.Whir.Induce.Sparse
import Fast.FieldCopy
import Fast.Copy

/-!
# The induction on concrete inputs

The dense induction (`induce_basis`) and the sparse one (`transpose_forward_ntt_sparse_ext`)
against the specification's `queryTableA`, with repeated queries: the sparse one with small
windows and strips, so that both passes and the plan run, with the Rust's `WINDOW_LOG` and `STRIP`
on a domain of `2^13` positions, and through the dispatch. The checks run on the copies of the
specification and of the model compiled with the fields' fast forms.
-/

fast_copy_modules_complete Spec.Prover ProverAsm.Model.Ntt ProverAsm.Model.Whir.Induce

namespace ProverAsm.Model.Whir.Induce.Check

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

def eOf (a : Nat) : E := E.ofLimbs (K.ofBits (a * 0x9e3779b97f4a7c15)) (K.ofBits (a * 31 + 7)) (K.ofBits (a ^^^ 0x5555))

/-- `n` queries below `2^d`, with repeats. -/
def queries (n d : Nat) : List Nat := (List.range n).map fun i ↦ (i * 2654435761 + i * i * 97) % 2 ^ d % (2 ^ d - 3)

def weights (n : Nat) : List E := (List.range n).map fun i ↦ eOf (i + 3)

def dense (m R n : Nat) : Bool :=
  (induceBasis m (evalSkAtVks m) (queries n (m + R)) (weights n)).toList ==
    (queryTableA m (queries n (m + R)) (weights n)).toList

def sparse (windowLog stripLog chunk1 chunk2 m R n : Nat) : Bool :=
  (transposeForwardNttSparseExtWith windowLog stripLog chunk1 chunk2 (AdditiveNtt.standard (m + R))
      (queries n (m + R)) (weights n) (m + R) R).toList ==
    (queryTableA m (queries n (m + R)) (weights n)).toList

#guard dense 0 2 3 && dense 1 1 5 && dense 5 2 11 && dense 6 1 17

#guard sparse 10 4 1 1 5 2 11 && sparse 2 1 3 1 5 2 11 && sparse 2 1 1 3 5 2 40 &&
  sparse 1 0 2 2 4 3 9 && sparse 0 0 1 1 3 1 6

-- The production dispatch at `m = 12`, `R = 1`: the sparse path, with both passes.
#guard
  let qs := queries 40 13
  let ws := weights 40
  induceUseNttHeuristic 12 1 40 &&
    (induceBasisAuto 7 2 12 1 qs ws).toList == (queryTableA 12 qs ws).toList

end ProverAsm.Model.Whir.Induce.Check
