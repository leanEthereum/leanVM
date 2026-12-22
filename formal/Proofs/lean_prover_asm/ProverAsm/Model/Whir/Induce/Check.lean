import ProverAsm.Model.Whir.Induce.Sparse
import ProverAsm.Model.Whir.Induce.Lanes
import ProverAsm.Fast

/-!
# The induction on concrete inputs

The dense induction (`induce_basis`) and the sparse one (`transpose_forward_ntt_sparse_ext`)
against the specification's `queryTableA`, with repeated queries: the sparse one with small
windows and strips, so that both passes and the plan run, with the Rust's `WINDOW_LOG` and `STRIP`
on a domain of `2^13` positions, and through the dispatch; and level 0's lane rounds
(`LaneRounds.rounds`) against `foldRoundsA` on the tables they stand for, run against one stream of
challenges: the same scalars on the wire and the same tables at the end, with an odd number of
lanes so that rows of `P` go without a partner. The checks run on the copies of the
specification and of the model compiled with the fields' fast forms.
-/

fast_copy_modules_complete ProverAsm.Model.Whir.Induce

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

/-- The production dispatch at `m = 12`, `R = 1`: the sparse path, with both passes (the heuristic
needs `m ≥ 12` and more than `8 * 2^R` queries). -/
def dispatch : Bool :=
  let qs := queries 17 13
  let ws := weights 17
  induceUseNttHeuristic 12 1 17 &&
    (induceBasisAuto 7 2 12 1 qs ws).toList == (queryTableA 12 qs ws).toList

-- One guard, not three: each `#guard` evaluates the specification's `hatTable` again behind
-- `queryTableA` (about 46 G instructions), and the cost is shared within a guard.
#guard
  dense 0 2 3 && dense 1 1 5 && dense 5 2 11 && dense 6 1 17 &&
  sparse 10 4 1 1 5 2 11 && sparse 2 1 3 1 5 2 11 && sparse 2 1 1 3 5 2 40 &&
    sparse 1 0 2 2 4 3 9 && sparse 0 0 1 1 3 1 6 && dispatch

end ProverAsm.Model.Whir.Induce.Check

namespace ProverAsm.Model.Whir.Induce.LanesCheck

open LeanVM.Parameters LeanVM.Prover

def eOf (a : Nat) : E := E.ofLimbs (K.ofBits (a * 0x9e3779b97f4a7c15 + 1)) (K.ofBits (a * 31 + 7)) (K.ofBits (a ^^^ 0x5555))

/-- A script run against the challenges `chal 0, chal 1, …`: the scalars sent and the result. -/
def runS {α : Type} (chal : Nat → E) : Nat → Nat → Script α → List E × Option α
  | 0, _, _ => ([], none)
  | _ + 1, _, .ret a => ([], some a)
  | f + 1, i, .send x k => let r := runS chal f i k; (x :: r.1, r.2)
  | f + 1, i, .sample k => runS chal f (i + 1) (k (chal i))
  | _ + 1, _, _ => ([], none)

/-- `k0` lane bits, `lv` bits a lane, `nT` terms, `nL` lanes of data. -/
def check (k0 lv nT nL : Nat) : Bool :=
  let kern := fun t x ↦ eOf (t * 1000 + x + 17)
  let a : Array E := Array.ofFn (n := 2 ^ k0 * nT) fun i ↦ eOf (i.val + 5000)
  let stack : Array K := Array.ofFn (n := nL * 2 ^ lv) fun i ↦ K.ofBits (i.val * 0x2545f4914f6cdd1d + 3)
  let P : Array E := Array.ofFn (n := nL * nT) fun i ↦
    (List.range (2 ^ lv)).foldl (fun s x ↦ s + ofK (stack.getD (i.val / nT * 2 ^ lv + x) 0) * kern (i.val % nT) x) 0
  let lift := fun (a' : Array E) ↦ Array.ofFn (n := 2 ^ lv) fun x ↦
    (List.range nT).foldl (fun s t ↦ s + a'.getD t 0 * kern t x.val) 0
  let w : Array E := Array.ofFn (n := 2 ^ (k0 + lv)) fun i ↦
    (List.range nT).foldl (fun s t ↦ s + a.getD (i.val % 2 ^ k0 * nT + t) 0 * kern t (i.val / 2 ^ k0)) 0
  let p : Array E := Array.ofFn (n := 2 ^ (k0 + lv)) fun i ↦
    if i.val % 2 ^ k0 < nL then ofK (stack.getD (i.val % 2 ^ k0 * 2 ^ lv + i.val / 2 ^ k0) 0) else 0
  let chal := fun i ↦ eOf (i * 7 + 99)
  let spec := runS chal 100 0 (foldRoundsA k0 w p)
  let model := runS chal 100 0 (LaneRounds.rounds lift k0 (LaneRounds.new stack (2 ^ lv) nT a P))
  spec.1 == model.1 && (spec.2.map fun r ↦ (r.1.toList, r.2.toList)) == (model.2.map fun r ↦ (r.1.toList, r.2.toList))

#guard check 3 2 3 5 && check 3 2 2 8 && check 2 3 4 1 && check 4 1 1 3

end ProverAsm.Model.Whir.Induce.LanesCheck
