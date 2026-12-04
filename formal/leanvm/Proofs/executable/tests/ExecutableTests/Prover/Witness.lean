import Executable.Statement.Prover.Bus
import Executable.Statement.Prover.Prove
import Executable.Statement.Prover.Table
import Executable.Statement.Prover.Columns
import Executable.Prover.Witness

-- tests/LeanVMTests/Prover/Bus.lean
section

namespace LeanVMTests.Prover.Bus

open LeanVM.Parameters LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Prover Iop.Prover
  Pcs.Prover Common.Parameters

/-- Run a verifier program against a prover script, the `i`-th challenge `eOfNat (7·i + 3)`: the
program's result, or `none` when it fails or the two disagree on the move. -/
def play {α β : Type} : ℕ → VerifierProgram α → Script β → ℕ → Option α
  | 0, _, _, _ => none
  | _ + 1, .ret a, _, _ => some a
  | _ + 1, .fail, _, _ => none
  | n + 1, .read k, .send x k', i => play n (k x) k' i
  | n + 1, .sample k, .sample k', i =>
    play n (k (eOfNat (7 * i + 3))) (k' (eOfNat (7 * i + 3))) (i + 1)
  | _ + 1, _, _, _ => none

/-- Leaves from words. -/
def leaves (l : List ℕ) : Array E := (l.map eOfNat).toArray

/-- The GKR on three trees of depth `D` (the second the first reversed), checked by the
verifier. -/
def gkrOk (D : ℕ) (a c : List ℕ) : Bool :=
  let L₀ := leaves a
  let L₁ := leaves a.reverse
  let L₂ := leaves c
  match play 10000 (verifyGkrGrandProducts D)
      (gkrA D (treeLayers D L₀) (treeLayers D L₁) (treeLayers D L₂)) 0 with
  | some (_, point, values) =>
    point.length == D &&
      values == [mleA L₀ point, mleA L₁ point, mleA L₂ point]
  | none => false

#guard gkrOk 1 [3, 5] [7, 9]
#guard gkrOk 2 [3, 5, 6, 11] [7, 9, 2, 4]
#guard gkrOk 3 [3, 5, 6, 11, 13, 17, 19, 23] [7, 9, 2, 4, 8, 10, 12, 14]
#guard gkrOk 4 ((List.range 16).map (· + 2)) ((List.range 16).map (· * 3 + 1))

-- A wrong shared root is caught.
#guard (play 10000 (verifyGkrGrandProducts 2)
    (gkrA 2 (treeLayers 2 (leaves [3, 5, 6, 11])) (treeLayers 2 (leaves [3, 5, 6, 12]))
      (treeLayers 2 (leaves [7, 9, 2, 4]))) 0).isNone

-- The array tables are the verifier's lists.
#guard (eqTable [eOfNat 3, eOfNat 5, eOfNat 9]).toList == eqKernel [eOfNat 3, eOfNat 5, eOfNat 9]
#guard mleA (leaves [3, 5, 6, 11, 13, 17, 19, 23]) [eOfNat 4, eOfNat 6, eOfNat 8] ==
  multilinearEval ([3, 5, 6, 11, 13, 17, 19, 23].map eOfNat) [eOfNat 4, eOfNat 6, eOfNat 8]
#guard (powsA gen 5).toList == (List.range 5).map (Iop.gpow ·)

end LeanVMTests.Prover.Bus

end

-- tests/LeanVMTests/Prover/Table.lean
section

/-!
# Tests: the executable table sumcheck on a toy instance

Six tables of log-heights `2, 1, 0, 3, 2, 1` (so three rounds), pseudo-random columns, a bus point
and degree-two forms. The round messages are consistent (each round's values at `0` and `1` sum to
the previous round's value at its challenge), the first round's sum is the summand summed over the
cube, the last round's value at its challenge is the terminal value the verifier computes from the
final evaluations, and the evaluations sent are the `153` columns'.
-/

namespace LeanVMTests.Prover.Table

open LeanVM.Parameters LeanVM.Protocol.Verifier Iop LeanVM.Prover Common.Parameters

/-- The tables' log-heights. -/
def logs : List ℕ := [2, 1, 0, 3, 2, 1]

/-- The table holding global column `c`. -/
def tableOf (c : ℕ) : ℕ :=
  ((List.range 6).filter fun t ↦ globalColumnBases.getD t 0 ≤ c).getLast?.getD 0

/-- A pseudo-random element of `E`. -/
def el (n : ℕ) : E :=
  E.ofLimbs (K.ofBits (n * 2654435761 + 1)) (K.ofBits (n * 40503 + 5))

/-- Every global column, `2^τ_t` pseudo-random cells. -/
def cols : Array (Array K) := Array.ofFn (n := 158) fun c ↦
  Array.ofFn (n := 2 ^ logs.getD (tableOf c.val) 0) fun j ↦
    K.ofBits (c.val * 1000003 + j.val * 7919 + 17)

/-- A form of degree two in the first three columns. -/
def form (k : ℕ) : Form :=
  ⟨[([0], el (k + 1)), ([0, 1], el (k + 2)), ([], el (k + 3)), ([2, 2], el (k + 4))]⟩

/-- A bus result: its point and forms (its claims, bytecode point and totals unused). -/
def bus : BusResult :=
  ⟨[], [], [el 10, el 11, el 12, el 13], (List.range 6).map fun t ↦ [form t, form (t + 7), form (t + 13)],
    [0, 0, 0]⟩

def xi : E := el 99

def chal (k : ℕ) : E := el (200 + k)

def terms : Array (List (List ℕ × E)) := tableTermsOf xi bus

def F0 : Array (Array (Array E)) := tableInit cols

def sigma : Array E := tableSigmas bus.point logs terms F0

def st0 : TableState := ⟨F0, Array.replicate 6 1, logs.foldl max 0⟩

def round (st : TableState) : List E := tableRound bus.point logs terms sigma st

/-- The states after `0, 1, 2, 3` challenges. -/
def states : List TableState := (List.range 3).scanl (fun st k ↦ tableFold bus.point logs st (chal k)) st0

def st (k : ℕ) : TableState := states.getD k st0

/-- Row `y` of table `t` as the forms read it. -/
def rowOf (t y : ℕ) : ℕ → E := fun i ↦ ((F0.getD t #[]).getD i #[]).getD y 0

/-- The summand at the cube point `x`: every table's weight times its polynomial at its row. -/
def summandAt (x : ℕ) : E :=
  let b : List E := (List.range 3).map fun i ↦ if x.testBit i then 1 else 0
  ((List.range 6).map fun t ↦ (tableWeights logs bus.point b).getD t 0 *
    (Form.mk (terms.getD t [])).evaluate (rowOf t (x % 2 ^ logs.getD t 0))).sum

/-- The terminal value at the point, from the final evaluations. -/
def terminal : E :=
  let pt := ((List.range 3).map chal).reverse
  ((List.range 6).map fun t ↦ (tableWeights logs bus.point pt).getD t 0 *
    (Form.mk (terms.getD t [])).evaluate ((finalEvals ((st 3).cols.getD t #[])).getD · 0)).sum

#guard logs.foldl max 0 == 3
#guard polyEval (round (st 0)) 0 + polyEval (round (st 0)) 1 ==
  ((List.range 8).map summandAt).sum
#guard polyEval (round (st 1)) 0 + polyEval (round (st 1)) 1 == polyEval (round (st 0)) (chal 0)
#guard polyEval (round (st 2)) 0 + polyEval (round (st 2)) 1 == polyEval (round (st 1)) (chal 1)
#guard polyEval (round (st 2)) (chal 2) == terminal
#guard (tableEvals (st 3)).length == 153
#guard (st 3).free == 0

end LeanVMTests.Prover.Table

end

-- tests/ExecutableTests/Prover/Witness.lean
section

/-!
# Tests: the executable witness on a toy run

A program of two slots, `SET [g^2] = 5` then the last slot, run one step from the initial state on
a memory of `2^16` words holding `5` at word `2`: `checkTrace` accepts it (and rejects the same
memory run for two steps), its counts are one `SET_CONSTANT`, and `witness?` builds its sizes, its
columns (word `2` read once: its finalize count is `g`) and its stack of `2^μ` cells.
-/

namespace LeanVMTests.Prover.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Common.Parameters

/-- `SET [g^2] = 5`, then the last slot. -/
def toyProg : LeanIsaProgram :=
  ⟨1, by decide, fun i ↦ if i.val = 0 then .setConstant (addressOfIndex 2) (E.ofLimbs (K.ofBits 5) 0)
    else .setConstant (addressOfIndex 3) 0⟩

/-- The zero public input. -/
def toyInput : PublicInput := ⟨fun _ ↦ 0⟩

/-- `2^16` words, `5` at word `2`. -/
def toyImage : MemoryImage 16 := fun i ↦ if i.val = 2 then E.ofLimbs (K.ofBits 5) 0 else 0

/-- The run of one step. -/
def toyTrace : Execution toyProg := ⟨16, toyImage, 1⟩

/-- The same memory, two steps: not a valid execution. -/
def toyTrace2 : Execution toyProg := ⟨16, toyImage, 2⟩

#guard checkTrace toyProg toyInput toyTrace
#guard !checkTrace toyProg toyInput toyTrace2
#guard (runSteps (LeanVM.Extraction.powIndex 16) (LeanVM.Extraction.powIndex 1) toyProg
  toyTrace).map (fun st ↦ opCount st .setConstant) == some 1
#guard
  match witness? toyProg toyInput toyTrace with
  | some W => W.rows == [0, 0, 1, 0, 0, 0] && W.layout.logMemory == 16 &&
      W.stack.size == 2 ^ W.layout.stackLog &&
      W.cols.size == 158 && (W.cols.getD 2 #[]).getD 2 0 == g &&
      (W.cols.getD 2 #[]).getD 3 0 == 1
  | none => false

/-- info: 'LeanVM.Prover.witness?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Prover.witness?_spec

/-- info: 'LeanVM.Prover.childFor_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Prover.childFor_trace

/-- info: 'LeanVM.Prover.checkTrace_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Prover.checkTrace_iff

/-- info: 'LeanVM.Prover.isSome_witness?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Prover.isSome_witness?_iff

end LeanVMTests.Prover.Witness

end
