import LeanVM.Protocol.PublicInput
import LeanVMTests.Protocol.Toy
import LeanVM.Protocol.ToArkLib.Refinement
import LeanVM.Protocol.ToArkLib.Typed.PassThrough
import LeanVM.Protocol.Stack
import LeanVMTests.Protocol.Stacking
import LeanVM.Protocol.ToArkLib.Sumcheck
import LeanVM.Protocol.ToArkLib.Oracles
import LeanVM.Protocol.Field
import LeanVM.Protocol.Spine.Slots
import LeanVM.Protocol.RingFields
import LeanVM.Protocol.TableSumcheck
import CompPoly.Multivariate.MvPolyEquiv.Eval
import CompPoly.Multivariate.Operations
import Mathlib.Algebra.MvPolynomial.CommRing

-- tests/LeanVMTests/Protocol/PublicInput.lean
section

/-!
# Public-input phase tests

Every guard changes one thing.

* **The point.** `linePoint` is `(r, 0)` on two variables, and the extension there is the line
  through cells 0 and 1, not through cells 2 and 3.
* **The check**, on the toy, whose one public line is column 2 with cells `(statement, 0)`: it
  accepts the line's value and rejects a wrong value, a missing value and an extra value.
* **A wrong stack.** On `badLine`, whose cell 1 differs from the statement's, a prover that sends
  its column's true evaluation is rejected by the check, except at the one bad challenge
  `r = 0`; and the pooled claim is false of that stack, except at that challenge. A wrong
  statement behaves the same way, with bad challenge `r = 1`.
* **Which values are sent.** With no value sent, the shape of the leanISA instance and of the
  deployed verifiers (leanVM `127510d14c98ade4e8a97646c44fa7f1ff5e752d`), the message is empty
  and the line is still pooled, at the value the verifier computes. On three lines shaped like
  the memory limbs, two values sent and a third line with cells `(0, 0)`, a stack with a nonzero
  top cell passes the check and fails the third claim, and the pool without the third claim
  accepts it.
* **Two sent lines.** The check per limb rejects a wrong stack's true values, a message that is
  not the expected values, and a message of another length.
* **The pool reads the message.** A wrong value that passes no check is what the pool would
  carry; at the expected values the pool from the message is the pool of the lines' claims; a
  message without one value per sent line is rejected before any check.
* **The phase** fills its slot: two rounds, a challenge then a message, its verdict a function of
  the path alone, and its two halves typecheck against the spine's seams at the slot's errors.
* **The check is load-bearing.** On a statement outside the table seam, a prover that sends its
  stack's true values is accepted with a pool inside the public seam by the verifier without
  the check, by the verifier that checks the first value only, by the verifier that pools an
  unsent line's claim at zero, and by the one that pools it at the constant zero where the line
  is not zero; so none of them has a round-by-round knowledge error below one, whatever extractor
  it is given. The verifier whose check swaps the two cells, and the one with an extra check on
  the message's length, reject the honest prover: neither is complete. The bound `1/|E|` is attained at one challenge.

The toy's table seam carries three received claims, one per column of its table; the fixtures
give them true values at a cube point. A plain file, so `#guard` evaluates the compiled
definitions. Values of `E` written with numerals are named as definitions before a guard uses
them.
-/

namespace LeanVMTests.Protocol.PublicInput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.PublicInput LeanVMTests.Protocol.Toy
  CompPoly OracleComp

/-- A column claim is decided by evaluating the column's extension. Spelled with
`inferInstanceAs` on the unfolded equation: the instance `by unfold ColumnClaim.Holds;
infer_instance` elaborates but does not terminate under `#guard`. -/
instance {I : M3Instance} (q : Column I.μ) (c : ColumnClaim I) : Decidable (c.Holds q) :=
  inferInstanceAs (Decidable (CMlPolynomialEval.eval₂Mle (I.column q c.col).values
    (algebraMap K E) c.point = c.value))

/-- What a prover that answers truthfully sends: the extensions of its own columns at
`(r, 0, …, 0)`, for the lines whose value is sent. -/
def trueValues (I : M3Instance) (q : Column I.μ) (input : I.Stmt) (r : E) : List E :=
  ((I.publicLines input).toList.filter (·.sent)).map fun l ↦
    CMlPolynomialEval.eval₂Mle (I.column q l.col).values (algebraMap K E) (linePoint l.pos r)

/-- A truthful prover's message has one value per sent line. -/
theorem trueValues_length (I : M3Instance) (q : Column I.μ) (input : I.Stmt) (r : E) :
    (trueValues I q input r).length = sentCount I (I.publicLines input) :=
  List.length_map ..

/-- Three received claims on the three columns of an instance's first table, at the cube point
`x`, with the given values: what the table seam carries into the phase. -/
def received (I : M3Instance) (h : I.tableClaims = 3) (h0 : 0 < I.ntab)
    (hw : 3 ≤ I.width ⟨0, h0⟩) (hτ : I.τ ⟨0, h0⟩ = 1) (x : Fin 2) (v : Fin 3 → K) :
    Vector (ColumnClaim I) I.tableClaims :=
  Vector.cast h.symm (Vector.ofFn fun i ↦
    ⟨⟨⟨0, h0⟩, ⟨i.val, by omega⟩⟩, Vector.cast hτ.symm (boolVec x), ofK (v i)⟩)

/-! ## The point -/

/-- The table `[1, 2, 3, 4]` on two variables. -/
def table : CMlPolynomialEval K 2 := #v[1, K.ofBits 2, K.ofBits 3, K.ofBits 4]

/-- The point `(y, 0)`. -/
def onLine : List E := [y, 0]

/-- The point `(y, 1)`: second coordinate `1`. -/
def offLine : Vector E 2 := #v[y, ofK 1]

#guard (linePoint (n := 2) (by decide) y).toList = onLine
-- On the line: `(1 - y)·1 + y·2`, the line through cells 0 and 1.
#guard CMlPolynomialEval.eval₂Mle table (algebraMap K E) (linePoint (n := 2) (by decide) y) =
  (1 - y) * ofK 1 + y * ofK (K.ofBits 2)
-- Off the line the second coordinate selects cells 2 and 3.
#guard CMlPolynomialEval.eval₂Mle table (algebraMap K E) offLine =
  (1 - y) * ofK (K.ofBits 3) + y * ofK (K.ofBits 4)
#guard CMlPolynomialEval.eval₂Mle table (algebraMap K E) offLine ≠
  (1 - y) * ofK 1 + y * ofK (K.ofBits 2)

/-! ## The check -/

/-- A second sampled challenge, `y² + 1`. -/
def r₂ : E := y * y + 1

/-- The toy's statement `1` with the three columns' cells 0 received. -/
def stmt1 : K × TableOut toy :=
  (1, ⟨received toy (by decide) (by decide) (by decide) (by decide) 0 ![1, 1, 1], #v[0]⟩)

/-- The toy's statement `0` with the same received claims. -/
def stmt0 : K × TableOut toy :=
  (0, ⟨received toy (by decide) (by decide) (by decide) (by decide) 0 ![1, 1, 1], #v[0]⟩)

/-- The value of the toy's line at statement `1` and challenge `y`: `(1 + y)·1 + y·0`. -/
def good : List E := [1 + y]

/-- A wrong value. -/
def wrong : List E := [y]

/-- One value too many. -/
def extra : List E := [1 + y, 0]

-- The expected value of the one line, and the check on it.
#guard expectedValues toy (1: K) y = good
-- The check accepts the value and rejects a wrong, a missing and an extra value.
#guard check toy stmt1 y good
#guard ¬ check toy stmt1 y wrong
#guard ¬ check toy stmt1 y []
#guard ¬ check toy stmt1 y extra

-- On the honest stack, a prover that answers truthfully sends the expected values.
#guard trueValues toy honest (1: K) y = expectedValues toy (1: K) y
#guard trueValues toy honest (1: K) r₂ = expectedValues toy (1: K) r₂
#guard trueValues toy honest (1: K) 0 = expectedValues toy (1: K) 0

/-! ## A wrong stack -/

/-- Column 2 changed to `[1, 1]`: cell 1 is not the statement's `0`. -/
def badLine : Column 3 := ⟨#v[1, 1, 1, 1, 1, 1, 0, 0]⟩

-- A prover that sends its column's true evaluation is rejected by the check at a sampled
-- challenge, and accepted at the one bad challenge `r = 0`, where the line is cell 0 alone.
#guard ¬ check toy stmt1 y (trueValues toy badLine 1 y)
#guard ¬ check toy stmt1 r₂ (trueValues toy badLine 1 r₂)
#guard check toy stmt1 0 (trueValues toy badLine 1 0)

-- The same event on the claims: every pooled claim holds of the honest stack; of the wrong
-- stack one fails at a sampled challenge, and all hold at the bad challenge. So the bound
-- `1/|E|` is attained, and a prover that sends the expected value passes the check with a
-- claim that is false of its stack.
#guard ∀ c ∈ (pooled toy stmt1 y).2.columns.toList, c.Holds honest
#guard ¬ ∀ c ∈ (pooled toy stmt1 y).2.columns.toList, c.Holds badLine
#guard ∀ c ∈ (pooled toy stmt1 0).2.columns.toList, c.Holds badLine

-- A wrong statement (cell 0 is `0`, the honest stack's is `1`): rejected at a sampled
-- challenge, accepted at the one bad challenge `r = 1`, where `(1 + r)·cell0` vanishes.
#guard ¬ check toy stmt0 y (trueValues toy honest 0 y)
#guard check toy stmt0 1 (trueValues toy honest 0 1)

/-! ## The pool -/

-- The verifier keeps the statement and pools the received claims first, then the line.
#guard (pooled toy stmt1 y).1 = 1
#guard ((pooled toy stmt1 y).2.columns.toList.map fun c ↦ c.col) =
  [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 2⟩]
#guard ((pooled toy stmt1 y).2.columns.toList.map fun c ↦ c.value) = [1, 1, 1] ++ good
-- The pool the verifier builds reads the message: at the expected values it is the pool of
-- the lines' claims, and at a wrong value it carries that value, which is why the check must
-- reject it.
#guard ((pooledFrom toy stmt1 y good rfl).2.columns.toList.map fun c ↦ c.value) =
  ((pooled toy stmt1 y).2.columns.toList.map fun c ↦ c.value)
#guard ((pooledFrom toy stmt1 y wrong rfl).2.columns.toList.map fun c ↦ c.value) =
  [1, 1, 1] ++ wrong
#guard ¬ ∀ c ∈ (pooledFrom toy stmt1 y wrong rfl).2.columns.toList, c.Holds honest
-- A message without one value per sent line is rejected by every verifier of the phase's
-- shape, the one without a check included.
#guard accepts toy (check toy) stmt1 y good
#guard ¬ accepts toy (fun _ _ _ ↦ true) stmt1 y extra
#guard ¬ accepts toy (fun _ _ _ ↦ true) stmt1 y []

/-! ## Which values are sent -/

/-- The toy with its line's value not sent. -/
abbrev noneSent : M3Instance :=
  { toy with publicLines := fun v ↦ #v[⟨⟨0, 2⟩, v, 0, false, by decide⟩] }

/-- Its statement `1` with the received claims. -/
def stmtNone : K × TableOut noneSent :=
  (1, ⟨received noneSent (by decide) (by decide) (by decide) (by decide) 0 ![1, 1, 1], #v[0]⟩)

-- The message is empty, a value is rejected, and the line is pooled all the same.
#guard expectedValues noneSent (1: K) y = []
#guard check noneSent stmtNone y []
#guard ¬ check noneSent stmtNone y good
#guard ((pooled noneSent stmtNone y).2.columns.toList.map fun c ↦ c.value) = [1, 1, 1] ++ good
#guard ¬ ∀ c ∈ (pooled noneSent stmtNone y).2.columns.toList, c.Holds badLine

/-- Three lines shaped like the memory limbs: two with their value sent, and a third with cells
`(0, 0)` and no value sent. -/
abbrev threeLimbs : M3Instance :=
  { toy with
    nLines := 3
    publicLines := fun v ↦
      #v[⟨⟨0, 0⟩, v, 1, true, by decide⟩, ⟨⟨0, 1⟩, 1, 1, true, by decide⟩,
        ⟨⟨0, 2⟩, 0, 0, false, by decide⟩] }

/-- Its statement `1` with the three columns' cells 1 received. -/
def stmtLimbs : K × TableOut threeLimbs :=
  (1, ⟨received threeLimbs (by decide) (by decide) (by decide) (by decide) 1 ![1, 1, 0], #v[0]⟩)

/-- A stack whose three columns hold their lines: `[1, 1]`, `[1, 1]`, `[0, 0]`. -/
def goodLimbs : Column 3 := ⟨#v[1, 1, 1, 1, 0, 0, 0, 0]⟩

/-- The top column's cell 0 changed to `1`. -/
def badTopLimb : Column 3 := ⟨#v[1, 1, 1, 1, 1, 0, 0, 0]⟩

/-- The three lines' values at any challenge: `(1 + r) + r`, twice, and `0`. -/
def limbValues : List E := [1, 1, 0]

-- Two values are sent and three claims are pooled after the received ones, the third with
-- value `0`.
#guard (expectedValues threeLimbs (1: K) y).length = 2
#guard ((pooled threeLimbs stmtLimbs y).2.columns.toList.map fun c ↦ c.value).drop 3 =
  limbValues
#guard ((pooled threeLimbs stmtLimbs y).2.columns.toList.map fun c ↦ c.col).drop 3 =
  [⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩]
#guard ∀ c ∈ (pooled threeLimbs stmtLimbs y).2.columns.toList, c.Holds goodLimbs
-- The wrong top cell passes the check, which sees the two sent values only, and fails the third
-- claim; the pool without the third claim accepts the stack.
#guard check threeLimbs stmtLimbs y (trueValues threeLimbs badTopLimb 1 y)
#guard ¬ ∀ c ∈ (pooled threeLimbs stmtLimbs y).2.columns.toList, c.Holds badTopLimb
#guard ∀ c ∈ ((pooled threeLimbs stmtLimbs y).2.columns.toList.take 5), c.Holds badTopLimb

/-! ## Two sent lines -/

/-- Two limbs with zero public words, both values sent. -/
abbrev twoLimbs : M3Instance :=
  { toy with
    nLines := 2
    publicLines := fun _ ↦
      #v[⟨⟨0, 0⟩, 0, 0, true, by decide⟩, ⟨⟨0, 1⟩, 0, 0, true, by decide⟩] }

/-- Its statement with the received claims. -/
def stmtTwo : K × TableOut twoLimbs :=
  (0, ⟨received twoLimbs (by decide) (by decide) (by decide) (by decide) 0 ![0, 1, 0], #v[0]⟩)

/-- A stack whose two limbs are `[0, 1]` and `[1, 0]`: both violate the public input. -/
def badLimbs : Column 3 := ⟨#v[0, 1, 1, 0, 0, 0, 0, 0]⟩

/-- The challenge `y / (1 + y)`. -/
def rStar : E := y / (1 + y)

/-- The two true evaluations at that challenge: `r` and `1 + r`. -/
def atStar : List E := [rStar, 1 + rStar]

#guard trueValues twoLimbs badLimbs 0 rStar = atStar
-- The check per limb rejects the true evaluations of a wrong stack, at that challenge and at a
-- sampled one, and a message that is not the expected values.
#guard ¬ check twoLimbs stmtTwo rStar atStar
#guard ¬ check twoLimbs stmtTwo y (trueValues twoLimbs badLimbs 0 y)
#guard check twoLimbs stmtTwo y (expectedValues twoLimbs (0 : K) y)
#guard ¬ check twoLimbs stmtTwo y [y, 1]
-- With two sent lines the message has two values: any other length is rejected.
#guard ¬ check twoLimbs stmtTwo y []
#guard ¬ check twoLimbs stmtTwo y [0]
#guard ¬ check twoLimbs stmtTwo y [0, 0, 0]

/-! ## The phase in its slot -/

/-- Two rounds: the challenge, then the prover's values, which the verdict reads and nothing
else; the slot's error is `1/|E|` on the one challenge. -/
example : pubSlot.tree = .public E fun _ ↦ .public (List E) fun _ ↦ .done := rfl

example : pubErrors = (overE 1, fun _ _ ↦ PUnit.unit) := rfl

/-- The two halves typecheck against the two seams, at the slot's errors. -/
example : Typed.Complete (phase toy) (Seam.table toy) (Seam.pub toy) := complete toy

example : Typed.Security (phase toy) (Seam.table toy) (Seam.pub toy) pubErrors := security toy

/-! ## The check is load-bearing -/

section Refutations

open OracleComp OracleSpec
open scoped NNReal

/-- Three received claims true of a stack by construction: the three columns of the first
table at the cube point `0`, each at the value its extension takes there. -/
def receivedTrue (I : M3Instance) (h : I.tableClaims = 3) (h0 : 0 < I.ntab)
    (hw : 3 ≤ I.width ⟨0, h0⟩) (hτ : I.τ ⟨0, h0⟩ = 1) (q : Column I.μ) :
    Vector (ColumnClaim I) I.tableClaims :=
  Vector.cast h.symm (Vector.ofFn fun i : Fin 3 ↦
    ⟨⟨⟨0, h0⟩, ⟨i.val, by omega⟩⟩, Vector.cast hτ.symm (boolVec 0),
      CMlPolynomialEval.eval₂Mle (I.column q ⟨⟨0, h0⟩, ⟨i.val, by omega⟩⟩).values
        (algebraMap K E) (Vector.cast hτ.symm (boolVec 0))⟩)

theorem receivedTrue_holds (I : M3Instance) (h : I.tableClaims = 3) (h0 : 0 < I.ntab)
    (hw : 3 ≤ I.width ⟨0, h0⟩) (hτ : I.τ ⟨0, h0⟩ = 1) (q : Column I.μ) :
    ∀ c ∈ (receivedTrue I h h0 hw hτ q).toList, c.Holds q := by
  intro c hc
  simp only [receivedTrue, Vector.toList_cast, Vector.toList_ofFn, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  rfl

/-- A stack as the one oracle. -/
def oracleOf {I : M3Instance} (q : Column I.μ) : ∀ i, TheOracle I i := fun _ ↦ q

/-- An instance without a Keccak region has nothing to hold there, at any point. -/
theorem aux_of_none {I : M3Instance} (h : I.keccak = none) (pt : List E) (q : Column I.μ) :
    I.auxAt pt q := by
  intro r hr
  rw [h] at hr
  exact (Option.not_mem_none r hr).elim

/-- The path through the phase with challenge `c` and message `m`: no challenge after `c`. -/
abbrev restOf (m : List E) :
    (Interaction.Oracle.TypeTree.public (List E) fun _ ↦ .done).ExecutionPath :=
  ⟨m, PUnit.unit⟩

/-! ### The check removed -/

/-- The phase that accepts every message and pools the values sent. -/
abbrev noCheck := phaseWith toy (fun _ _ _ ↦ true) (pooledFrom toy)

/-- The statement `1` with the received claims true of `badLine`, whose line fails. -/
def stmtBad : K × TableOut toy :=
  (1, ⟨receivedTrue toy (by decide) (by decide) (by decide) (by decide) badLine, #v[0]⟩)

theorem stmtBad_not_table : ((stmtBad, oracleOf badLine), ()) ∉ Seam.table toy :=
  fun h ↦ absurd (h.2.1 ⟨⟨0, 2⟩, 1, 0, true, by decide⟩ (by simp [stmtBad])).2 (by decide)

/-- At every challenge, the verdict on the true values of `badLine` is in the public seam. -/
theorem noCheck_pub (c : E) :
    ((verdict toy (pooledFrom toy) stmtBad c (trueValues toy badLine 1 c), oracleOf badLine),
      ()) ∈ Seam.pub toy := by
  refine ⟨fun cl hcl ↦ ?_, aux_of_none rfl _ _⟩
  rw [verdict, dite_eq_left (show (trueValues toy badLine 1 c).length =
    sentCount toy (toy.publicLines stmtBad.1) from trueValues_length toy badLine 1 c)] at hcl
  simp only [pooledFrom, Vector.toList_append, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact receivedTrue_holds toy (by decide) (by decide) (by decide) (by decide) badLine cl hcl
  · simp only [claimsFrom, claimsWith, Vector.toList_ofFn, List.mem_ofFn] at hcl
    obtain ⟨i, rfl⟩ := hcl
    fin_cases i
    rfl

/-- Without the check there is no round-by-round knowledge error below one: at `stmtBad`, a
prover that sends its stack's true value at any challenge is accepted with a pool inside the
public seam. Whatever the extractor. -/
example {err : Typed.Errors pubSlot.tree pubSlot.roles}
    (S : Typed.Security noCheck (Seam.table toy) (Seam.pub toy) err) : 1 ≤ err.1 :=
  S.one_le_of_escape stmtBad (oracleOf badLine) (fun _ h ↦ stmtBad_not_table h) fun c ↦
    ⟨restOf (trueValues toy badLine 1 c), trivial, _, (),
      (@verdictWith_of_accepts toy (fun _ _ _ ↦ true) (pooledFrom toy) stmtBad c
        (trueValues toy badLine 1 c) (by
          simp only [accepts, Bool.and_true, decide_eq_true_eq]
          exact trueValues_length toy badLine 1 c)), noCheck_pub c⟩

/-! ### The check weakened to its first value -/

/-- The phase that checks the first value only, on `twoLimbs`. -/
abbrev firstOnly := phaseWith twoLimbs
  (fun s r cs ↦ decide (cs.head? = (expectedValues twoLimbs s.1 r).head?)) (pooledFrom twoLimbs)

/-- Limb 0 is `[0, 0]`, as its line says; limb 1 is `[1, 0]`, against its line. -/
def oneBadLimb : Column 3 := ⟨#v[0, 0, 1, 0, 0, 0, 0, 0]⟩

/-- The statement `0` with the received claims true of `oneBadLimb`. -/
def stmtOneBad : K × TableOut twoLimbs :=
  (0, ⟨receivedTrue twoLimbs (by decide) (by decide) (by decide) (by decide) oneBadLimb, #v[0]⟩)

theorem stmtOneBad_not_table : ((stmtOneBad, oracleOf oneBadLimb), ()) ∉ Seam.table twoLimbs :=
  fun h ↦ absurd (h.2.1 ⟨⟨0, 1⟩, 0, 0, true, by decide⟩ (by simp)).1 (by decide)

/-- The message that passes the first-value check: the expected value of limb 0, then the true
value of limb 1 on `oneBadLimb`, the line through its cells `1, 0` at `c`. -/
def firstOnlyMsg (c : E) : List E :=
  [lineValue twoLimbs c ⟨⟨0, 0⟩, 0, 0, true, by decide⟩, 1 - c]

theorem firstOnly_pub (c : E) :
    ((verdict twoLimbs (pooledFrom twoLimbs) stmtOneBad c (firstOnlyMsg c), oracleOf oneBadLimb),
      ()) ∈ Seam.pub twoLimbs := by
  have c0 : (twoLimbs.column oneBadLimb ⟨0, 0⟩).values.get ⟨0, by decide⟩ = 0 := by decide
  have c1 : (twoLimbs.column oneBadLimb ⟨0, 0⟩).values.get ⟨1, by decide⟩ = 0 := by decide
  have d0 : (twoLimbs.column oneBadLimb ⟨0, 1⟩).values.get ⟨0, by decide⟩ = 1 := by decide
  have d1 : (twoLimbs.column oneBadLimb ⟨0, 1⟩).values.get ⟨1, by decide⟩ = 0 := by decide
  refine ⟨fun cl hcl ↦ ?_, aux_of_none rfl _ _⟩
  rw [verdict, dite_eq_left (show (firstOnlyMsg c).length =
    sentCount twoLimbs (twoLimbs.publicLines stmtOneBad.1) from rfl)] at hcl
  simp only [pooledFrom, Vector.toList_append, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact receivedTrue_holds twoLimbs (by decide) (by decide) (by decide) (by decide) oneBadLimb
      cl hcl
  · simp only [claimsFrom, claimsWith, Vector.toList_ofFn, List.mem_ofFn] at hcl
    obtain ⟨i, rfl⟩ := hcl
    fin_cases i
    · show CMlPolynomialEval.eval₂Mle (twoLimbs.column oneBadLimb ⟨0, 0⟩).values
        (algebraMap K E) (linePoint (by decide) c) = lineValue twoLimbs c _
      rw [eval₂Mle_linePoint, c0, c1]
      simp [lineValue]
    · show CMlPolynomialEval.eval₂Mle (twoLimbs.column oneBadLimb ⟨0, 1⟩).values
        (algebraMap K E) (linePoint (by decide) c) = 1 - c
      rw [eval₂Mle_linePoint, d0, d1]
      simp

/-- Checking the first value only leaves no round-by-round knowledge error below one: the
second value is pooled unchecked. -/
example {err : Typed.Errors pubSlot.tree pubSlot.roles}
    (S : Typed.Security firstOnly (Seam.table twoLimbs) (Seam.pub twoLimbs) err) : 1 ≤ err.1 :=
  S.one_le_of_escape stmtOneBad (oracleOf oneBadLimb) (fun _ h ↦ stmtOneBad_not_table h)
    fun c ↦ ⟨restOf (firstOnlyMsg c), trivial, _, (),
      (@verdictWith_of_accepts twoLimbs
        (fun s r cs ↦ decide (cs.head? = (expectedValues twoLimbs s.1 r).head?))
        (pooledFrom twoLimbs) stmtOneBad c (firstOnlyMsg c) (by
          simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨rfl, by simp [firstOnlyMsg, expectedValues]⟩)), firstOnly_pub c⟩

/-! ### An unsent line's claim dropped -/

/-- The pool with an unsent line's claim at zero, as if that claim were dropped, on
`noneSent`. -/
def poolDropped (s : K × TableOut noneSent) (r : E) (cs : List E)
    (h : cs.length = sentCount noneSent (noneSent.publicLines s.1)) : K × PubOut noneSent :=
  (s.1, ⟨s.2.columns ++ claimsWith noneSent r (fun _ ↦ 0) (noneSent.publicLines s.1) cs h, s.2.point⟩)

/-- The phase with the check and the dropped claim. -/
abbrev dropped := phaseWith noneSent (check noneSent) poolDropped

/-- The statement `1` with the received claims true of `goodLimbs`, whose column 2 is `[0, 0]`
against the line's cells `(1, 0)`. -/
def stmtDropped : K × TableOut noneSent :=
  (1, ⟨receivedTrue noneSent (by decide) (by decide) (by decide) (by decide) goodLimbs, #v[0]⟩)

theorem stmtDropped_not_table :
    ((stmtDropped, oracleOf goodLimbs), ()) ∉ Seam.table noneSent :=
  fun h ↦ absurd (h.2.1 ⟨⟨0, 2⟩, 1, 0, false, by decide⟩ (by simp [stmtDropped])).1 (by decide)

theorem dropped_pub (c : E) :
    ((verdict noneSent poolDropped stmtDropped c [], oracleOf goodLimbs), ()) ∈
      Seam.pub noneSent := by
  have c0 : (noneSent.column goodLimbs ⟨0, 2⟩).values.get ⟨0, by decide⟩ = 0 := by decide
  have c1 : (noneSent.column goodLimbs ⟨0, 2⟩).values.get ⟨1, by decide⟩ = 0 := by decide
  refine ⟨fun cl hcl ↦ ?_, aux_of_none rfl _ _⟩
  rw [verdict, dite_eq_left (show ([] : List E).length =
    sentCount noneSent (noneSent.publicLines stmtDropped.1) from rfl)] at hcl
  simp only [poolDropped, Vector.toList_append, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact receivedTrue_holds noneSent (by decide) (by decide) (by decide) (by decide) goodLimbs
      cl hcl
  · simp only [claimsWith, Vector.toList_ofFn, List.mem_ofFn] at hcl
    obtain ⟨i, rfl⟩ := hcl
    fin_cases i
    show CMlPolynomialEval.eval₂Mle (noneSent.column goodLimbs ⟨0, 2⟩).values (algebraMap K E)
      (linePoint (by decide) c) = 0
    rw [eval₂Mle_linePoint, c0, c1]
    simp

/-- Dropping an unsent line's claim leaves no round-by-round knowledge error below one: the
empty message passes the check and the pool says nothing of the line. -/
example {err : Typed.Errors pubSlot.tree pubSlot.roles}
    (S : Typed.Security dropped (Seam.table noneSent) (Seam.pub noneSent) err) : 1 ≤ err.1 :=
  S.one_le_of_escape stmtDropped (oracleOf goodLimbs) (fun _ h ↦ stmtDropped_not_table h)
    fun c ↦ ⟨restOf [], trivial, _, (),
      (@verdictWith_of_accepts noneSent (check noneSent) poolDropped stmtDropped c [] rfl),
      dropped_pub c⟩

/-! ### A check the honest prover fails -/

/-- The statement `1` with the received claims true of the honest stack: in the table seam. -/
def stmtHonest : K × TableOut toy :=
  (1, ⟨receivedTrue toy (by decide) (by decide) (by decide) (by decide) honest, #v[0]⟩)

theorem stmtHonest_table : ((stmtHonest, oracleOf honest), ()) ∈ Seam.table toy :=
  ⟨receivedTrue_holds toy (by decide) (by decide) (by decide) (by decide) honest, by decide,
    aux_of_none rfl _ _⟩

/-- The check with the two cells swapped: `(1 + r)·cell1 + r·cell0`. -/
def swappedValues (input : K) (r : E) : List E :=
  ((toy.publicLines input).toList.filter (·.sent)).map fun l ↦
    (1 + r) * ofK l.cell1 + r * ofK l.cell0

/-- The phase with the swapped check. -/
abbrev swapped := phaseWith toy (fun s r cs ↦ decide (cs = swappedValues s.1 r)) (pooledFrom toy)

/-- The honest run at challenge `r`: the expected values sent, the pool output. -/
theorem honest_runs {I : M3Instance} (accept) (pool) (s : I.Stmt × TableOut I)
    (o : ∀ i, TheOracle I i) (r : E) :
    Typed.Runs pubSlot.tree pubSlot.roles pubSlot.samplers
      ((phaseWith I accept pool).prover (s, o) ()) ⟨r, expectedValues I s.1 r, PUnit.unit⟩
      ((pooled I s r, o), ()) :=
  ⟨mem_support_uniformSample E, _, (mem_support_pure_iff _ _).mpr rfl, _,
    (mem_support_pure_iff _ _).mpr rfl, rfl⟩

/-- A phase of this shape whose check rejects the honest message at some challenge, on a
statement in the table seam, is not complete. -/
theorem not_complete_of_reject {I : M3Instance} (accept) (pool) (s : I.Stmt × TableOut I)
    (o : ∀ i, TheOracle I i) (hin : ((s, o), ()) ∈ Seam.table I) (r : E)
    (h : accepts I accept s r (expectedValues I s.1 r) = false) :
    ¬ Typed.Complete (phaseWith I accept pool) (Seam.table I) (Seam.pub I) := fun C ↦
  nomatch (verdictWith_of_reject I accept pool h).symm.trans
    (C s o () hin _ _ (honest_runs accept pool s o r)).1

/-- The swapped check rejects the honest prover at the challenge `y`: the line's value is
`1 + y` and the swapped one `y`. So the phase is not complete. -/
example : ¬ Typed.Complete swapped (Seam.table toy) (Seam.pub toy) :=
  not_complete_of_reject _ _ stmtHonest (oracleOf honest) stmtHonest_table y (by
    rw [accepts, show decide (expectedValues toy stmtHonest.1 y = swappedValues stmtHonest.1 y) =
      false from decide_eq_false fun h ↦ by
        simp [expectedValues, swappedValues, lineValue, stmtHonest] at h, Bool.and_false])

/-- The phase with an extra check: the message has two values. -/
abbrev extraCheck :=
  phaseWith toy (fun s r cs ↦ check toy s r cs && decide (cs.length = 2)) (pooledFrom toy)

/-- The extra check rejects the honest prover, whose message has one value. -/
example : ¬ Typed.Complete extraCheck (Seam.table toy) (Seam.pub toy) :=
  not_complete_of_reject _ _ stmtHonest (oracleOf honest) stmtHonest_table y (by
    rw [accepts, show decide ((expectedValues toy stmtHonest.1 y).length = 2) = false from rfl,
      Bool.and_false, Bool.and_false])

/-! ### The unsent line pooled at the constant zero -/

/-- The pool with every unsent line's claim at the constant `0`, as earlier deployed verifiers
pooled the top limb (`cpu/mod.rs` at leanVM `a386121f84292f6fa663aaa3e570c15bc0240ea2`),
instead of the value computed from the statement, which the verifiers at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d` compute for every limb (at the pin `40f877dc`,
`crates/verifier/src/lib.rs`). -/
def poolZero (I : M3Instance) (s : I.Stmt × TableOut I) (r : E) (cs : List E)
    (h : cs.length = sentCount I (I.publicLines s.1)) : I.Stmt × PubOut I :=
  (s.1, ⟨s.2.columns ++ claimsWith I r (fun _ ↦ 0) (I.publicLines s.1) cs h, s.2.point⟩)

-- The two pools are the same where the unsent line is zero, as the top limb is: on three lines
-- shaped like the memory limbs the claims are the same, the value pooled at `0` being the line's.
#guard ((poolZero threeLimbs stmtLimbs y [1, 1] rfl).2.columns.toList.map fun c ↦ c.value) =
  ((pooledFrom threeLimbs stmtLimbs y [1, 1] rfl).2.columns.toList.map fun c ↦ c.value)

/-- Three lines like the memory limbs, but with a top line that is not zero: cells `(1, 0)`. The
public words have a zero top limb, so the leanISA statements have no such line, and the
constant zero rests on that. -/
abbrev topOne : M3Instance :=
  { toy with
    nLines := 3
    publicLines := fun v ↦
      #v[⟨⟨0, 0⟩, v, 1, true, by decide⟩, ⟨⟨0, 1⟩, 1, 1, true, by decide⟩,
        ⟨⟨0, 2⟩, 1, 0, false, by decide⟩] }

-- There the two pools differ: the value computed for the top line at `y` is `1 + y`, and the
-- constant is `0`.
#guard ((poolZero topOne (1, ⟨receivedTrue topOne (by decide) (by decide) (by decide) (by decide)
    goodLimbs, #v[0]⟩) y [1, 1] rfl).2.columns.toList.map fun c ↦ c.value) ≠
  ((pooledFrom topOne (1, ⟨receivedTrue topOne (by decide) (by decide) (by decide) (by decide)
    goodLimbs, #v[0]⟩) y [1, 1] rfl).2.columns.toList.map fun c ↦ c.value)

/-- The phase with the specification's check and that pool, on the statement with the top line
`(1, 0)`. -/
abbrev zeroTop := phaseWith topOne (check topOne) (poolZero topOne)

/-- The statement `1` with the received claims true of `goodLimbs`, whose top column `[0, 0]`
is not the top line's `(1, 0)`. -/
def stmtTop : K × TableOut topOne :=
  (1, ⟨receivedTrue topOne (by decide) (by decide) (by decide) (by decide) goodLimbs, #v[0]⟩)

theorem stmtTop_not_table : ((stmtTop, oracleOf goodLimbs), ()) ∉ Seam.table topOne :=
  fun h ↦ absurd (h.2.1 ⟨⟨0, 2⟩, 1, 0, false, by decide⟩ (by simp [stmtTop])).1 (by decide)

/-- The two sent limbs hold their lines, so the message `[1, 1]`, their values at every
challenge, passes the check whatever the top column holds. -/
theorem zeroTop_accepts (c : E) :
    accepts topOne (check topOne) stmtTop c [1, 1] = true := by
  rw [accepts_check_iff]
  apply decide_eq_true
  have h1 : ofK (1 : K) = 1 := map_one (algebraMap K E)
  have hl : (1 + c) * ofK 1 + c * ofK 1 = 1 := by
    rw [h1]
    linear_combination c * CharTwo.add_self_eq_zero (1 : E)
  show ([1, 1] : List E) = [(1 + c) * ofK 1 + c * ofK 1, (1 + c) * ofK 1 + c * ofK 1]
  rw [hl]

/-- The verdict is in the public seam at every challenge: the top claim at `0` is true of the
all-zero top column. -/
theorem zeroTop_pub (c : E) :
    ((verdict topOne (poolZero topOne) stmtTop c [1, 1], oracleOf goodLimbs), ()) ∈
      Seam.pub topOne := by
  have c0 : (topOne.column goodLimbs ⟨0, 0⟩).values.get ⟨0, by decide⟩ = 1 := by decide
  have c1 : (topOne.column goodLimbs ⟨0, 0⟩).values.get ⟨1, by decide⟩ = 1 := by decide
  have d0 : (topOne.column goodLimbs ⟨0, 1⟩).values.get ⟨0, by decide⟩ = 1 := by decide
  have d1 : (topOne.column goodLimbs ⟨0, 1⟩).values.get ⟨1, by decide⟩ = 1 := by decide
  have e0 : (topOne.column goodLimbs ⟨0, 2⟩).values.get ⟨0, by decide⟩ = 0 := by decide
  have e1 : (topOne.column goodLimbs ⟨0, 2⟩).values.get ⟨1, by decide⟩ = 0 := by decide
  refine ⟨fun cl hcl ↦ ?_, aux_of_none rfl _ _⟩
  rw [verdict, dite_eq_left (show ([1, 1] : List E).length =
    sentCount topOne (topOne.publicLines stmtTop.1) from rfl)] at hcl
  simp only [poolZero, Vector.toList_append, List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · exact receivedTrue_holds topOne (by decide) (by decide) (by decide) (by decide) goodLimbs
      cl hcl
  · simp only [claimsWith, Vector.toList_ofFn, List.mem_ofFn] at hcl
    obtain ⟨i, rfl⟩ := hcl
    fin_cases i
    · show CMlPolynomialEval.eval₂Mle (topOne.column goodLimbs ⟨0, 0⟩).values
        (algebraMap K E) (linePoint (by decide) c) = 1
      rw [eval₂Mle_linePoint, c0, c1]
      simp
    · show CMlPolynomialEval.eval₂Mle (topOne.column goodLimbs ⟨0, 1⟩).values
        (algebraMap K E) (linePoint (by decide) c) = 1
      rw [eval₂Mle_linePoint, d0, d1]
      simp
    · show CMlPolynomialEval.eval₂Mle (topOne.column goodLimbs ⟨0, 2⟩).values
        (algebraMap K E) (linePoint (by decide) c) = 0
      rw [eval₂Mle_linePoint, e0, e1]
      simp

/-- Pooling the unsent line at the constant zero leaves no round-by-round knowledge error below
one when the line is not zero: the stack whose top column is `[0, 0]` against the line's
`(1, 0)` is accepted at every challenge. It is sound where the line is zero, which is why the
sources may pool the top limb at `0`, and that the adaptor's statements have a zero top line
is the obligation behind it. -/
example {err : Typed.Errors pubSlot.tree pubSlot.roles}
    (S : Typed.Security zeroTop (Seam.table topOne) (Seam.pub topOne) err) : 1 ≤ err.1 :=
  S.one_le_of_escape stmtTop (oracleOf goodLimbs) (fun _ h ↦ stmtTop_not_table h) fun c ↦
    ⟨restOf [1, 1], trivial, _, (),
      (@verdictWith_of_accepts topOne (check topOne) (poolZero topOne) stmtTop c [1, 1]
        (zeroTop_accepts c)), zeroTop_pub c⟩

-- The specification's verifier, which pools the value computed, as the deployed verifiers now
-- do, is not fooled: the claim it pools for the top line is false of that stack.
#guard ¬ ∀ c ∈ (verdict topOne (pooledFrom topOne) stmtTop y [1, 1]).2.columns.toList,
  c.Holds goodLimbs

/-! ### The bad challenge is attained -/

-- On `oneBadLimb`, limb 1 holds the cells `(1, 0)` against `(0, 0)`. A prover that sends its
-- stack's true values passes the check at `r = 1` and at no other challenge tried, and at that
-- challenge every claim of the pool holds of its stack: the bound `1/|E|` of
-- `PublicInput.security` is attained, so it cannot be lowered.
#guard check twoLimbs stmtOneBad 1 (trueValues twoLimbs oneBadLimb 0 1)
#guard ¬ check twoLimbs stmtOneBad y (trueValues twoLimbs oneBadLimb 0 y)
#guard ¬ check twoLimbs stmtOneBad r₂ (trueValues twoLimbs oneBadLimb 0 r₂)
#guard ∀ c ∈ (pooled twoLimbs stmtOneBad 1).2.columns.toList, c.Holds oneBadLimb

end Refutations

end LeanVMTests.Protocol.PublicInput

end

-- tests/LeanVMTests/Protocol/Spine.lean
section

/-!
# Protocol spine tests

`M3Holds` on the toy: the honest stack passes, each of the four checkable clauses fails alone on
a stack with one cell changed (the public line on either of its two cells), and balance is a
multiset equality (a stack a field-summed balance would accept is rejected). The instance's
closed forms on the toy: one sumcheck table of height 2 and width 3, one constraint, two push
leaves, no boundary column, four pooled claims. The slots: the bus phase's errors are bounded on
the toy; the public-input phase fills its slot; a pass-through that keeps the statement is
knowledge sound at any seam; a refinement transports an extracted witness slot. (The typed
composition of the phases, `Spine.Compose`, went with Flock: its five-phase bundle had a Flock
slot, and the Keccak reduction has no typed phase.) A plain file, so `#guard` evaluates the compiled decision
procedures and the kernel computes degrees.
-/

namespace LeanVMTests.Protocol.Spine

open LeanVM.Parameters LeanVM.Protocol LeanVMTests.Protocol.Toy CompPoly CPoly OracleComp
  Interaction Interaction.Oracle Interaction.Oracle.Security Typed
open scoped NNReal

/-! ## The toy instance is honest -/

-- The honest stack satisfies the relation at statement `1` (cell 0 of column 2 is `1`). The toy
-- has no padding row (its row count is its height), so its padding rows are honest vacuously.
#guard M3Holds toy (1: K) honest
#guard toy.PaddingHonest honest

-- Each clause can fail alone.

/-- Column 2 changed to `[2, 0]`, where `2 : K` is the polynomial `x`, not Boolean. At statement
`2`, so that the public line still holds, only the constraint clause fails. -/
def badConstraint : Column 3 := ⟨#v[1, 1, 1, 1, K.ofBits 2, 0, 0, 0]⟩

#guard ¬ toy.ConstraintsVanish badConstraint
#guard toy.Balanced badConstraint
#guard toy.CountsNonzero badConstraint
#guard toy.PublicLinesHold (K.ofBits 2 : K) badConstraint
#guard ¬ M3Holds toy (K.ofBits 2 : K) badConstraint

/-- Column 0 changed to `[1, 0]`: pushed `{1, 0}` against pulled `{1, 1}`, only balance fails. -/
def badBalance : Column 3 := ⟨#v[1, 0, 1, 1, 1, 0, 0, 0]⟩

#guard toy.ConstraintsVanish badBalance
#guard ¬ toy.Balanced badBalance
#guard toy.CountsNonzero badBalance
#guard toy.PublicLinesHold (1: K) badBalance
#guard ¬ M3Holds toy (1: K) badBalance

/-- Column 1 changed to `[1, 0]`: only the count clause fails. -/
def badCount : Column 3 := ⟨#v[1, 1, 1, 0, 1, 0, 0, 0]⟩

#guard toy.ConstraintsVanish badCount
#guard toy.Balanced badCount
#guard ¬ toy.CountsNonzero badCount
#guard toy.PublicLinesHold (1: K) badCount
#guard ¬ M3Holds toy (1: K) badCount

-- The honest stack at the wrong statement: only the public clause fails.
#guard toy.PublicLinesHold (1: K) honest
#guard ¬ toy.PublicLinesHold (0: K) honest
#guard ¬ M3Holds toy (0: K) honest

/-- Column 2 changed to `[1, 1]`: still Boolean, so the constraint holds, and balance and counts
are untouched; cell 1 of the public line is not `0`, so only the line clause fails. -/
def badLine : Column 3 := ⟨#v[1, 1, 1, 1, 1, 1, 0, 0]⟩

#guard toy.ConstraintsVanish badLine
#guard toy.Balanced badLine
#guard toy.CountsNonzero badLine
#guard ¬ toy.PublicLinesHold (1: K) badLine
#guard ¬ M3Holds toy (1: K) badLine

/-- Column 0 changed to `[0, 0]`: the pushed values `0, 0` against the pulled `1, 1`. Their
sum in `K` is `0` on both sides, so a field-summed balance (Clean's, over characteristic two)
would accept it; the multiset balance rejects it, and only it fails. -/
def badBalanceSum : Column 3 := ⟨#v[0, 0, 1, 1, 1, 0, 0, 0]⟩

#guard toy.ConstraintsVanish badBalanceSum
#guard ¬ toy.Balanced badBalanceSum
#guard toy.CountsNonzero badBalanceSum
#guard toy.PublicLinesHold (1: K) badBalanceSum
#guard ¬ M3Holds toy (1: K) badBalanceSum
-- The value coordinates of both sides sum to zero: the sum does not see the imbalance.
#guard ((toy.tuples badBalanceSum .push).map fun t ↦ t.get 1).sum =
  ((toy.tuples badBalanceSum .pull).map fun t ↦ t.get 1).sum

-- The toy has no Keccak region, so its Keccak predicate holds of every stack.
#guard toy.aux badBalanceSum

-- The layout reads the three slices, through the lift alone.
#guard (toy.column honest ⟨0, 0⟩).values = #v[1, 1]
#guard (toy.column honest ⟨0, 2⟩).values = #v[1, 0]
#guard toy.row honest 0 1 = ![1, 1, 0]
#guard boolIndex (toy.layout.extend ⟨0, 2⟩ (boolVec (1 : Fin 2))) = (5 : Fin 8)

-- One pushed tuple per row of the table, one pulled tuple per row of the boundary block; the
-- separator slot is `0`, slot 1 carries column 0, the other slots are zero.
#guard (toy.tuples honest .push).length = 2
#guard (toy.tuples honest .pull).length = 2
#guard toy.tuples honest .push = toy.tuples honest .pull
#guard (toy.tuples honest .push).map (fun t ↦ t.get 0) = [0, 0]
#guard (toy.tuples honest .push).map (fun t ↦ t.get 1) = [1, 1]
#guard (toy.tuples honest .push).map (fun t ↦ t.get 2) = [0, 0]

/-! ## What the schedule reads off the toy -/

-- The one table has a constraint, so it is a sumcheck table; its height is the largest.
#guard toy.SumcheckTable 0
example : toy.τmax = 1 := by decide
example : toy.B = 1 := by decide
-- Two push leaves (the flush on two rows), no pushing boundary block: leaf stacks of height 2.
example : toy.pushLeaves = 2 := by decide
example : toy.μBus = 1 := by decide
-- No committed boundary column; three table columns; one public line.
example : toy.boundaryColumns = [] := by decide
example : toy.tableColumns = 3 := by decide
example : toy.pubClaims = 4 := by decide

/-! ## The slots -/

/-- The bus phase's errors on the toy: `2` on `(α, β)` and the binary layer's `2 + 1`. -/
example : Errors.Bounded (busSlot toy).tree (busSlot toy).roles (busErrors toy)
    (overE (2 ^ 1 + ((1 + 1) * 2 + 2 * 1 * 1 + 3 * 1 + 3))) :=
  busErrors_bounded toy

/-! ## The seams -/

/-- The public-input phase fills its slot: its two halves typecheck against the spine's seams
and at the slot's errors. -/
example : Typed.Complete (PublicInput.phase toy) (Seam.table toy) (Seam.pub toy) :=
  PublicInput.complete toy

example : Typed.Security (PublicInput.phase toy) (Seam.table toy) (Seam.pub toy) pubErrors :=
  PublicInput.security toy

/-- A pass-through that keeps the statement is knowledge sound at any seam, at no error: the
identity at the public-input seam. -/
example : Typed.Security (passThrough (TheOracle toy) (id : K × PubOut toy → K × PubOut toy))
    (Seam.pub toy) (Seam.pub toy) doneErrors :=
  passThroughSecurity fun _ _ _ ↦ Iff.rfl

/-- The relation the protocol starts from is `M3Holds`, in ArkLib's shape. -/
example (input : K) (q : Column 3) :
    ((input, fun i : Fin 0 ↦ i.elim0), q) ∈ M3Rel toy ↔ M3Holds toy input q := Iff.rfl

/-- The commit seam pins the oracle to the witness of record. -/
example (input : K) (q : Column 3) :
    ((input, fun _ : Fin 1 ↦ q), ()) ∈ Seam.commit toy ↔ M3Holds toy input q := Iff.rfl

/-- Completeness starts from `M3Honest`: `M3Holds`, and every padding row holds its public row. -/
example (input : K) (q : Column 3) :
    ((input, fun i : Fin 0 ↦ i.elim0), q) ∈ M3HonestRel toy ↔
      M3Holds toy input q ∧ toy.PaddingHonest q := Iff.rfl

example (input : K) (q : Column 3) :
    ((input, fun _ : Fin 1 ↦ q), ()) ∈ Seam.commitHonest toy ↔ M3Honest toy input q := Iff.rfl

/-- The last seam leaves nothing to check. -/
example (o : ∀ i, TheOracle toy i) : (((), o), ()) ∈ Seam.done toy := trivial

/-- Before the question, the opened seam is the final claim holding of the stack. -/
example (c : WeightedClaim toy) (q : Column 3) :
    ((c, fun _ : Fin 1 ↦ q), ()) ∈ Seam.opened toy ↔ c.Holds q :=
  Seam.opened_iff toy c _ ()

/-! ## The bus seam bounds the degree of its row polynomials -/

/-- The toy's constraint is a row polynomial of the bus seam: degree at most `d = 2`. -/
example : toy.RowPoly 0 := ⟨constraint, by decide +kernel⟩

/-- The cubic `X₂³` is not: the bound is not vacuous at `d = 2`. -/
example : ¬ ((CMvPolynomial.X 2 * CMvPolynomial.X 2 * CMvPolynomial.X 2 :
    CMvPolynomial 3 K).totalDegree ≤ toy.d) := by decide +kernel

/-! ## Refinements -/

/-- A refinement transports an extracted witness slot: the doubled relation on `ℕ`. -/
def double :
    Refinement (Stmt := Unit) {p : Unit × ℕ | p.2 % 2 = 0} {p : Unit × ℕ | p.2 % 4 = 0} where
  map := fun _ w ↦ 2 * w
  map_valid := fun _ w h ↦ by simp only [Set.mem_ofPred_eq] at h ⊢; omega

example : ∀ w' ∈ (some 6).map (double.map ()), ((), w') ∈ {p : Unit × ℕ | p.2 % 4 = 0} :=
  double.map_option_valid () (some 6) (by decide)

end LeanVMTests.Protocol.Spine

end

-- tests/LeanVMTests/Protocol/Stack.lean
section

/-!
# Stack of columns controls

The fixture is the three blocks of heights 4, 2, 1 of `LeanVMTests.Protocol.Stacking`. The
reading law is checked on a column no honest prover would commit and at a point outside `K`; a
selector with its bits reversed breaks it; a placement with the small block first has no
selector at all. Three blocks of height 2, renamed to the columns of the toy instance, take the
place of its hand-written layout, and the relation decides the same. One block of height 8 read
as two strided slots: the slots against the aligned halves, the lifted points against the
verifier's `Placement::stack_point` (at `127510d1`), the reading law at a point outside `K`
against the aligned reading, and the union with the aligned layout. A plain file, so `#guard`
evaluates the compiled definitions.
-/

namespace LeanVMTests.Protocol.Stack

open LeanVM.Parameters LeanVM.Protocol CompPoly CMlPolynomialEval

/-! ## The honest stack -/

-- Blocks at their windows, zero in the one uncovered cell.
#guard (blocks.stackColumn tables 3).values = #v[1, K.ofBits 2, K.ofBits 3, K.ofBits 4, K.ofBits 5, K.ofBits 6, K.ofBits 7, 0]

-- Reading the honest stack returns each block.
#guard (blocks.readColumn blocks_total_le (blocks.stackColumn tables 3)
  (0 : Fin 3)).values.toList = [1, K.ofBits 2, K.ofBits 3, K.ofBits 4]
#guard (blocks.readColumn blocks_total_le (blocks.stackColumn tables 3)
  (1 : Fin 3)).values.toList = [K.ofBits 5, K.ofBits 6]
#guard (blocks.readColumn blocks_total_le (blocks.stackColumn tables 3)
  (2 : Fin 3)).values.toList = [K.ofBits 7]

/-! ## The reading law on an arbitrary column -/

/-- A column that is not the stack of the fixture's blocks, with a nonzero uncovered cell. -/
def arbitrary : Column 3 := ⟨#v[K.ofBits 9, K.ofBits 8, K.ofBits 7, K.ofBits 6, K.ofBits 5, K.ofBits 4, K.ofBits 3, K.ofBits 2]⟩

/-- A point of `E` outside `K`. -/
def u : E := E.ofLimbs 0 1

example : ¬ IsInK u := by decide

-- The blocks read off it are its windows: cells 0 to 3, cells 4 and 5, cell 6.
#guard (blocks.readColumn blocks_total_le arbitrary (0 : Fin 3)).values.toList = [K.ofBits 9, K.ofBits 8, K.ofBits 7, K.ofBits 6]
#guard (blocks.readColumn blocks_total_le arbitrary (1 : Fin 3)).values.toList = [K.ofBits 5, K.ofBits 4]
#guard (blocks.readColumn blocks_total_le arbitrary (2 : Fin 3)).values.toList = [K.ofBits 3]

-- A lifted point is the point followed by the selector bits, low bit first: block 1 sits at
-- selector index 2, bits `(0, 1)`.
#guard blocks.extendPoint blocks_total_le (1 : Fin 3) (#v[u] : Vector E 1) = #v[u, 0, 1]
#guard blocks.extendPoint blocks_total_le (0 : Fin 3) (#v[u, u + 1] : Vector E 2) =
  #v[u, u + 1, 0]
#guard blocks.extendPoint blocks_total_le (2 : Fin 3) (#v[] : Vector E 0) = #v[0, 1, 1]

-- The law, through the `Layout` an instance carries, for every block.
#guard eval₂Mle ((blocks.layout blocks_total_le).read arbitrary (0 : Fin 3)).values
    (algebraMap K E) #v[u, u + 1] =
  eval₂Mle arbitrary.values (algebraMap K E)
    ((blocks.layout blocks_total_le).extend (0 : Fin 3) #v[u, u + 1])
#guard eval₂Mle ((blocks.layout blocks_total_le).read arbitrary (1 : Fin 3)).values
    (algebraMap K E) #v[u] =
  eval₂Mle arbitrary.values (algebraMap K E)
    ((blocks.layout blocks_total_le).extend (1 : Fin 3) #v[u])
#guard eval₂Mle ((blocks.layout blocks_total_le).read arbitrary (2 : Fin 3)).values
    (algebraMap K E) #v[] =
  eval₂Mle arbitrary.values (algebraMap K E)
    ((blocks.layout blocks_total_le).extend (2 : Fin 3) #v[])

-- Mutation: block 1's selector bits reversed, `(1, 0)`, select cells 2 and 3 instead.
#guard eval₂Mle (blocks.readColumn blocks_total_le arbitrary (1 : Fin 3)).values
    (algebraMap K E) #v[u] ≠
  eval₂Mle arbitrary.values (algebraMap K E) #v[u, 1, 0]

/-! ## Alignment needs the largest block first -/

-- Sizes 0, 1, 2 in that order are not a `Blocks`.
example : ¬ Antitone (![0, 1, 2] : Fin 3 → ℕ) := fun h ↦
  absurd (h (show (0 : Fin 3) ≤ 1 by decide)) (by decide)

/-- The same cells with the small block first: the block `[5, 6]` sits at offset 1. -/
def smallFirst : CMlPolynomialEval K 3 := #v[K.ofBits 7, K.ofBits 5, K.ofBits 6, 1, K.ofBits 2, K.ofBits 3, K.ofBits 4, 0]

-- No selector reads the block `[5, 6]` off that placement: every slice of height 2 differs.
#guard (List.finRange 4).all fun j ↦
  slice (k := 1) (m := 2) smallFirst j ≠ (#v[K.ofBits 5, K.ofBits 6] : CMlPolynomialEval K 1)
-- Largest first, the selector of index 2 reads it.
#guard slice (k := 1) (m := 2) (blocks.stackColumn tables 3).values (2 : Fin 4) =
  (#v[K.ofBits 5, K.ofBits 6] : CMlPolynomialEval K 1)

/-! ## The aligned layout in an instance -/

/-- Three blocks of height 2, the columns of the toy instance. -/
def toyBlocks : Blocks where
  n := 3
  size := fun _ ↦ 1
  descending := fun _ _ _ ↦ le_refl 1

theorem toyBlocks_total_le : toyBlocks.total ≤ 2 ^ 3 := by decide

/-- The aligned layout of `toyBlocks`, its blocks renamed to the columns of the toy's table. -/
def toyLayout : Layout 3 Toy.Col (fun _ ↦ 1) :=
  (toyBlocks.layout toyBlocks_total_le).comap (fun c ↦ c.2) (fun _ ↦ rfl)

-- It reads the cells the toy's hand-written layout reads, on its honest stack and on an
-- arbitrary column, and lifts points the same way.
#guard (List.finRange 3).all fun c ↦
  (toyLayout.read Toy.honest ⟨0, c⟩).values.toList =
    (Toy.layout.read Toy.honest ⟨0, c⟩).values.toList
#guard (List.finRange 3).all fun c ↦
  (toyLayout.read arbitrary ⟨0, c⟩).values.toList =
    (Toy.layout.read arbitrary ⟨0, c⟩).values.toList
#guard (List.finRange 3).all fun c ↦
  toyLayout.extend ⟨0, c⟩ #v[u] = Toy.layout.extend ⟨0, c⟩ #v[u]

/-- The toy instance with the aligned layout in place of its own. -/
abbrev toyAligned : M3Instance := { Toy.toy with layout := toyLayout }

-- The relation decides the same: the honest stack passes, and a stack with one cell of the
-- constrained column changed fails.
#guard M3Holds toyAligned (1: K) Toy.honest
#guard ¬ M3Holds toyAligned (1: K) ⟨#v[1, 1, 1, 1, K.ofBits 2, 0, 0, 0]⟩
#guard ¬ M3Holds toyAligned (0: K) Toy.honest

/-! ## Evaluation at an arbitrary point -/

/-- A point of `E^3` off the cube and outside `K`. -/
def ζ : Vector E 3 := #v[u, u + 1, u * u]

-- The zero-padded stack is the weighted sum of its blocks.
#guard eval₂Mle (blocks.stackColumn tables 3).values (algebraMap K E) ζ =
  ∑ b : Fin blocks.n, blocks.selectorWeight blocks_total_le b ζ *
    eval₂Mle (tables b) (algebraMap K E) (blocks.lowPoint blocks_total_le b ζ)

/-- The fixture's tables over `E`, as the leaves of a product tree are. -/
def tablesE : blocks.Tables E := fun b ↦ CMlPolynomialEval.map (algebraMap K E) (tables b)

/-- The weighted sum of the blocks at `ζ`. -/
def covered : E :=
  ∑ b : Fin blocks.n, blocks.selectorWeight blocks_total_le b ζ *
    evalMle (tablesE b) (blocks.lowPoint blocks_total_le b ζ)

/-- The total selector weight at `ζ`. -/
def weight : E := ∑ b : Fin blocks.n, blocks.selectorWeight blocks_total_le b ζ

-- The one-padded stack adds the weight of the uncovered cell.
#guard evalMle (blocks.stackAt tablesE 3 1) ζ = covered + (1 + weight)
-- Mutations: the padding term is neither absent nor the constant `1`.
#guard evalMle (blocks.stackAt tablesE 3 1) ζ ≠ covered
#guard evalMle (blocks.stackAt tablesE 3 1) ζ ≠ covered + 1

/-! ## Strided slots -/

/-- One block of height `2 ^ 3`, filling a stack of height `2 ^ 3`. -/
def oneBlock : Blocks where
  n := 1
  size := fun _ ↦ 3
  descending := fun _ _ _ ↦ le_refl 3

theorem oneBlock_total_le : oneBlock.total ≤ 2 ^ 3 := by decide

/-- Stride two: slots `0` and `1` of the block, each a column of height `2 ^ 2`. -/
def strided : Layout 3 (Fin 2) (fun _ ↦ 2) :=
  oneBlock.stridedLayout oneBlock_total_le (0 : Fin 1) 1 (fun c ↦ c) (fun _ ↦ rfl)

/-- Eight distinct cells. -/
def cells : Column 3 :=
  ⟨#v[K.ofBits 10, K.ofBits 11, K.ofBits 12, K.ofBits 13, K.ofBits 14, K.ofBits 15,
    K.ofBits 16, K.ofBits 17]⟩

-- Slot 0 reads the cells at even indices and slot 1 those at odd indices, where the aligned
-- slice of height 4 at index 0 reads the first four.
#guard (strided.read cells 0).values.toList =
  [K.ofBits 10, K.ofBits 12, K.ofBits 14, K.ofBits 16]
#guard (strided.read cells 1).values.toList =
  [K.ofBits 11, K.ofBits 13, K.ofBits 15, K.ofBits 17]
#guard (slice (k := 2) (m := 1) cells.values 0).toList =
  [K.ofBits 10, K.ofBits 11, K.ofBits 12, K.ofBits 13]

-- A claim on slot 1 at `(u, u + 1)` lifts to `(1, u, u + 1)`: the slot bit, the point, and no
-- selector bit, the block filling the stack.
#guard (strided.extend 1 #v[u, u + 1]).toList = [1, u, u + 1]

/-- The verifier's `Placement::stack_point` at leanVM `127510d14c98ade4e8a97646c44fa7f1ff5e752d`
(at the pin `40f877dc`, `crates/verifier/src/multilinear.rs`, it has no low coordinates,
`low = 0`): the bits of `index` as a point of
`stackLog` coordinates, low bit first; the low `low` of them, then the claim's point, then the
bits above the window. -/
def stackPoint (nvars index low : ℕ) (point : List E) (stackLog : ℕ) : List E :=
  let bits := (List.range stackLog).map fun k ↦ if index.testBit k then (1 : E) else 0
  bits.take low ++ point ++ bits.drop (low + nvars)

-- The lifted point of a slot is `stackPoint`'s placement of a two-variable claim at the slot's
-- index with one low coordinate, on a stack of `2 ^ 3`; the fixture's aligned block 1, at
-- offset 4 with no low coordinate, agrees too.
#guard (strided.extend 1 #v[u, u + 1]).toList = stackPoint 2 1 1 [u, u + 1] 3
#guard (strided.extend 0 #v[u, u + 1]).toList = stackPoint 2 0 1 [u, u + 1] 3
#guard (blocks.extendPoint blocks_total_le (1 : Fin 3) (#v[u] : Vector E 1)).toList =
  stackPoint 1 4 0 [u] 3

/-- Slot 1 read off the cells, at `(u, u + 1)`. -/
def slotValue : E := eval₂Mle (strided.read cells 1).values (algebraMap K E) #v[u, u + 1]

/-- The cells at the lifted point. -/
def liftedValue : E :=
  eval₂Mle cells.values (algebraMap K E) (strided.extend 1 #v[u, u + 1])

/-- The cells at `(u, u + 1, 1)`: the slot bit on top, the aligned reading of the upper half. -/
def alignedValue : E := eval₂Mle cells.values (algebraMap K E) #v[u, u + 1, 1]

-- The reading law at that point, and a mutation: the slot bit on top reads another column.
#guard slotValue = liftedValue
#guard slotValue ≠ alignedValue

-- The union with the aligned layout of the block reads a slot on the left and the block on
-- the right.
#guard ((strided.piecewise (oneBlock.layout oneBlock_total_le)).read cells
  (.inl 1)).values.toList = [K.ofBits 11, K.ofBits 13, K.ofBits 15, K.ofBits 17]
#guard ((strided.piecewise (oneBlock.layout oneBlock_total_le)).read cells
  (.inr (0 : Fin 1))).values.toList = cells.values.toList

end LeanVMTests.Protocol.Stack

end

-- tests/LeanVMTests/Protocol/Sumcheck.lean
section

/-!
# Sumcheck tests

Over `E`, with no public data and no oracle, on a summand of degree two in two variables, the
product of two tables' extensions.

* **The plain sumcheck, by hand.** The claim is the sum of the summand over the cube; each honest
  round polynomial passes the check and evaluates to the next claim; the first challenge is the
  highest coordinate, so the claim after one round sums over the low coordinate with the high
  one at the challenge; the honest values pass the final check, and the output relation holds.
* **The normalized sumcheck, by hand.** The same with the weights of an equality polynomial: the
  claim is `Σ_x eq(p, x) · summand(x)`, the round check weighs `q(0)` and `q(1)` by `1 - p_k` and
  `p_k`, and the final claim is the summand at the challenges, with no equality factor.
* **What is rejected.** A round polynomial with one coefficient changed, a wrong claim, and
  values that are not the tables' at the final point.
* **The wire.** The Rust verifier's decoding of a round (`sumcheck_round_poly`,
  `crates/verifier/src/transcript.rs` at leanVM `127510d1`): the plain round drops
  `c_1`, recomputed as `claim + c_2 + … + c_d`; the normalized round drops `c_0`, recomputed as
  `claim + r · (c_1 + … + c_d)`. `decodeWire` agrees with both on honest messages of degree two
  and three, and returns the honest message from the wire of `d` values; a round read on the wire
  keeps its security at the same errors (`transport`).
* **The final check is load-bearing.** Without it the last message has no security at any error,
  whatever the extractor: a statement whose claim is not the summand at its point is carried
  into the output relation by the true values.
* **Degree in each variable.** A summand of the table sumcheck's shape, a padding coordinate times
  an equality factor in another coordinate times a constraint of degree two on a lifted table, has
  degree three in each variable, though its factors' degrees add up to four.
* **The slot.** The table sumcheck's slot `tableSlot` takes the batching challenge followed by the
  rounds and the last message of a plain sumcheck of degree three, by definitional equality.
* **Completeness** has an inhabitant for both variants.
* **Knowledge soundness** has an inhabitant for both variants, at the slot's unit, as plain
  definitions that compute at `E`; the rounds of a cubic plain sumcheck over the toy's stack meet
  the table slot's per-round error `overE 3`; without its check, a round of the family has no
  knowledge error below one.

A plain file, so `#guard` evaluates the compiled definitions. Values of `E` written with numerals
are named as definitions before a guard uses them.
-/

namespace LeanVMTests.Protocol.Sumcheck

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Sumcheck CompPoly CMlPolynomialEval
  OracleComp OracleSpec

/-- No oracle. -/
def noO : ∀ i, NoOracle i := fun i ↦ i.elim0

/-- Values of `E`. -/
def a : E := y
def b : E := y + 1
def c : E := y * y + y
def one : E := 1
def zero : E := 0

/-- Two tables on two variables. -/
def t₁ : CMlPolynomialEval E 2 := #v[a, b, c, 1]
def t₂ : CMlPolynomialEval E 2 := #v[b, 1, a, c]

/-- The virtual polynomial `t₁ · t₂`. -/
def V : Virtual E Unit NoOracle Unit 2 2 where
  tables := fun _ ↦ ![t₁, t₂]
  formula := fun _ _ v ↦ v[0] * v[1]

/-- The context: no public data, no oracle, no witness. -/
def ctx : SumcheckRound.Ctx Unit NoOracle Unit := (((), noO), ())

/-- No side condition. -/
def noSide : SumcheckRound.Ctx Unit NoOracle Unit → Prop := fun _ ↦ True

/-- Three distinct nodes. -/
def nodes : Fin 3 → E := ![0, 1, y]

/-- Unit weights on two coordinates. -/
def wtOne : CoordWeights E Unit 2 := unitWeights

/-- The word with limbs `c0`, `c1`. -/
def e (c0 c1 : ℕ) : E := E.ofLimbs (K.ofBits c0) (K.ofBits c1)

/-! ## The plain sumcheck, by hand -/

/-- The claimed sum. -/
def T : E := weightedSum V wtOne ctx

-- The claim is the sum of `t₁ · t₂` over the cube.
#guard T = a * b + b * 1 + c * a + 1 * c

def s0 : SumcheckRound.Stmt Unit E 0 := ((), (#v[], T))
/-- The honest first round polynomial, by its coefficients: each guard evaluates its terms
afresh, and the interpolation is the costly step. -/
def q0 : SumcheckRound.Message E 2 := #v[e 0 2, e 0 2, e 2 4]

#guard q0 = roundPoly V wtOne nodes ctx 0 #v[]

-- The honest polynomial passes the check `q(0) + q(1) = T`.
#guard SumcheckRound.check 0 (domain wtOne) s0 q0
#guard SumcheckRound.evaluate 2 q0 0 + SumcheckRound.evaluate 2 q0 1 = T

def r0 : E := c
def s1 : SumcheckRound.Stmt Unit E 1 :=
  SumcheckRound.next 0 s0 (SumcheckRound.evaluate 2 q0 r0) r0

-- The first challenge is the highest coordinate: the new claim sums over coordinate 0 with
-- coordinate 1 at `r0`.
#guard s1.2.2 = V.summand ctx #v[0, r0] + V.summand ctx #v[1, r0]
#guard s1.2.2 = claim V wtOne ctx 1 #v[r0]

def q1 : SumcheckRound.Message E 2 := #v[e 0x18 0x3e, e 0x7c 0xcb, e 0x5a 0x93]

#guard q1 = roundPoly V wtOne nodes ctx 1 s1.2.1

#guard SumcheckRound.check 1 (domain wtOne) s1 q1

def r1 : E := a + 1
def s2 : SumcheckRound.Stmt Unit E 2 :=
  SumcheckRound.next 1 s1 (SumcheckRound.evaluate 2 q1 r1) r1

-- The final claim is the summand at the final point `(r1, r0)`, coordinate 0 the last challenge.
#guard s2.2.2 = V.summand ctx #v[r1, r0]

/-- The honest values at the final point. -/
def vals : Vector E 2 := V.values ctx s2.2.1.reverse

#guard finalCheck V s2 vals
#guard (finalOut s2 vals).2.1.toList = [r1, r0]
-- The output relation: each value is its table's extension at the point.
#guard V.values ((((finalOut s2 vals).1, noO), ())) (finalOut s2 vals).2.1 = (finalOut s2 vals).2.2
#guard vals[0] = evalMle t₁ #v[r1, r0] ∧ vals[1] = evalMle t₂ #v[r1, r0]

/-! ## What is rejected -/

-- A round polynomial with its top coefficient changed.
#guard ¬ SumcheckRound.check 0 (domain wtOne) s0 (q0.set 2 (q0[2] + 1))
-- A wrong claim.
#guard ¬ SumcheckRound.check 0 (domain wtOne) ((), (#v[], T + 1)) q0
-- Values other than the tables' at the final point.
#guard ¬ finalCheck V s2 (vals.set 0 (vals[0] + 1))

/-! ## The normalized sumcheck, by hand -/

/-- The point of the equality polynomial. -/
def p : Vector E 2 := #v[a, c]

/-- The weights of `eq(p, ·)`. -/
def wtEq : CoordWeights E Unit 2 := eqWeights fun _ ↦ p

def Tn : E := weightedSum V wtEq ctx

-- The claim is `Σ_x eq(p, x) · t₁(x) t₂(x)`, coordinate 0 the low bit.
#guard Tn = (1 - a) * (1 - c) * (a * b) + a * (1 - c) * (b * 1) + (1 - a) * c * (c * a) +
  a * c * (1 * c)

def n0 : SumcheckRound.Stmt Unit E 0 := ((), (#v[], Tn))
def h0 : SumcheckRound.Message E 2 := #v[e 3 7, e 1 2, e 5 8]

#guard h0 = roundPoly V wtEq nodes ctx 0 #v[]

-- The round binds coordinate 1 first: the check weighs `h(0)` and `h(1)` by `1 - p_1`, `p_1`.
#guard SumcheckRound.check 0 (domain wtEq) n0 h0
#guard (1 - c) * SumcheckRound.evaluate 2 h0 0 + c * SumcheckRound.evaluate 2 h0 1 = Tn

def n1 : SumcheckRound.Stmt Unit E 1 :=
  SumcheckRound.next 0 n0 (SumcheckRound.evaluate 2 h0 r0) r0
def h1 : SumcheckRound.Message E 2 := #v[e 0x18 0x3e, e 0x7c 0xcb, e 0x5a 0x93]

#guard h1 = roundPoly V wtEq nodes ctx 1 n1.2.1

#guard SumcheckRound.check 1 (domain wtEq) n1 h1
#guard ¬ SumcheckRound.check 1 (domain wtEq) n1 (h1.set 0 (h1[0] + 1))

def n2 : SumcheckRound.Stmt Unit E 2 :=
  SumcheckRound.next 1 n1 (SumcheckRound.evaluate 2 h1 r1) r1

-- The final claim is the summand at the challenges, with no equality factor.
#guard n2.2.2 = V.summand ctx #v[r1, r0]
#guard finalCheck V n2 (V.values ctx n2.2.1.reverse)

/-! ## The wire -/

-- The wire carries `d` of the `d + 1` coefficients. With unit weights the check does not see
-- `c_0` in characteristic two (its weight is `1 + 1 = 0`), so the plain round drops `c_1`, whose
-- weight is `1`; with the weights `1 - r, r` the weight of `c_0` is `1`, so the normalized round
-- drops `c_0`.
#guard coeffWeight (domain wtOne () 0) 0 = 0 ∧ coeffWeight (domain wtOne () 0) 1 = 1
#guard coeffWeight (domain wtEq () 0) 0 = 1

-- The plain round's wire is `c_0, c_2`; the decoder recomputes `c_1 = claim + c_2` (the Rust's
-- `claim + sum_from(2)`) and returns the honest message.
#guard encodeWire 1 q0 = #v[q0[0], q0[2]]
#guard decodeWire (domain wtOne () 0) 1 T #v[q0[0], q0[2]] = q0
#guard (decodeWire (domain wtOne () 0) 1 T #v[q0[0], q0[2]])[1] = T + q0[2]
-- The normalized round's wire is `c_1, c_2`; `c_0 = claim + r·(c_1 + c_2)` with `r = p_1`, the
-- coordinate the first round binds (the Rust's `claim + r * sum_from(1)`).
#guard decodeWire (domain wtEq () 0) 0 Tn #v[h0[1], h0[2]] = h0
#guard (decodeWire (domain wtEq () 0) 0 Tn #v[h0[1], h0[2]])[0] = Tn + c * (h0[1] + h0[2])
-- Any wire decodes to a message that passes the check, and the wire is read back unchanged.
#guard SumcheckRound.check 0 (domain wtOne) s0 (decodeWire (domain wtOne () 0) 1 T #v[a, b])
#guard encodeWire 1 (decodeWire (domain wtOne () 0) 1 T #v[a, b]) = #v[a, b]
-- A wrong wire decodes to a message other than the honest one.
#guard decodeWire (domain wtOne () 0) 1 T #v[q0[0], q0[2] + 1] ≠ q0

/-- A third table, for a cubic summand like the table sumcheck's. -/
def t₃ : CMlPolynomialEval E 2 := #v[c, a, 1, b]

/-- The cubic virtual polynomial `t₁ · t₂ · t₃`. -/
def V3 : Virtual E Unit NoOracle Unit 2 3 where
  tables := fun _ ↦ ![t₁, t₂, t₃]
  formula := fun _ _ v ↦ v[0] * v[1] * v[2]

/-- Four distinct nodes. -/
def nodes4 : Fin 4 → E := ![0, 1, y, y + 1]

def T3 : E := weightedSum V3 wtOne ctx
def k0 : SumcheckRound.Message E 3 := #v[e 5 9, e 9 0x14, e 8 0x17, e 5 9]

#guard k0 = roundPoly V3 wtOne nodes4 ctx 0 #v[]

-- The cubic round, as the table sumcheck sends it: the wire is `c_0, c_2, c_3`, and the decoder
-- recomputes `c_1 = claim + c_2 + c_3`.
#guard SumcheckRound.check 0 (domain wtOne) ((), (#v[], T3)) k0
#guard decodeWire (domain wtOne () 0) 1 T3 #v[k0[0], k0[2], k0[3]] = k0
#guard (decodeWire (domain wtOne () 0) 1 T3 #v[k0[0], k0[2], k0[3]])[1] = T3 + k0[2] + k0[3]

/-! ## The slot of the table sumcheck -/

/-- The public data of the table sumcheck after its batching challenge. -/
abbrev TableX : Type := (Toy.toy.Stmt × BusOut Toy.toy) × E

/-- A plain virtual polynomial of degree three over the toy's stack: the three columns of its
table, lifted to `E`, under a formula of the shape of a constraint. -/
def Vtoy : Virtual E TableX (TheOracle Toy.toy) Unit Toy.toy.τmax Toy.toy.tableColumns where
  tables := fun ctx i ↦ CMlPolynomialEval.map (algebraMap K E)
    (Toy.slice (ctx.1.2 0) ⟨0, ⟨i.val, i.isLt⟩⟩).values
  formula := fun _ _ v ↦ v[2] * v[2] + v[2]

/-- The table phase's output, here the public statement and the values: the last message's output
map makes the phase's own statement, not the sumcheck's. -/
def tableOut (s : SumcheckRound.Stmt TableX E Toy.toy.τmax) (v : Vector E Toy.toy.tableColumns) :
    Toy.toy.Stmt × Vector E Toy.toy.tableColumns :=
  (s.1.1.1, v)

/-- The table sumcheck's shape, at the table slot by definitional equality: the batching
challenge, then the rounds and the last message of the plain sumcheck. -/
def tableShape : Typed.Def (TheOracle Toy.toy) (Toy.toy.Stmt × BusOut Toy.toy) Unit
    (Toy.toy.Stmt × Vector E Toy.toy.tableColumns) Unit (tableSlot Toy.toy) :=
  ((Typed.sampleChallenge (TheOracle Toy.toy) E (fun _ ↦ true)
      fun s ξ ↦ (((s, ξ), (#v[], 0)) : SumcheckRound.Stmt TableX E 0)).append
    (rounds Vtoy unitWeights nodes4)).append (final Vtoy tableOut)

/-! ## Completeness -/

theorem y_ne_zero : y ≠ 0 := by simpa using LeanVM.Protocol.Ring.y_ne_ofK 0

theorem y_ne_one : y ≠ 1 := by simpa using LeanVM.Protocol.Ring.y_ne_ofK 1

theorem nodes_injective : Function.Injective nodes := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [nodes, y_ne_zero, y_ne_one, y_ne_zero.symm, y_ne_one.symm]

theorem V_degree : ∀ ctx, IndividualDegreeLE (V.summand ctx) 2 := fun ctx k ↦ by
  have e : V.summand ctx = fun z ↦ evalMle t₁ z * evalMle t₂ z := by
    funext z
    simp only [Virtual.summand, Virtual.values, V, Vector.getElem_ofFn]
    rfl
  rw [e]
  exact (DegreeLEAt.evalMle t₁).mul (DegreeLEAt.evalMle t₂)

/-! ## Degree in each variable -/

/-- A table on the low coordinate, lifted to two: it ignores the high coordinate. -/
def tLift : CMlPolynomialEval E 2 := #v[a, b, a, b]

/-- The summand of the table sumcheck's shape on two variables, for a table of height one joining
in the second round: the padding `z_1`, the equality factor `eq(a, z_0)`, and the constraint
`v² + v` on the lifted table. -/
def tableShaped (z : Vector E 2) : E :=
  z[1] * ((1 - a) * (1 - z[0]) + a * z[0]) *
    (evalMle tLift z * evalMle tLift z + evalMle tLift z)

-- The factors' degrees in every variable add up to `1 + 1 + 2 = 4`, but in each variable the
-- summand has degree three: the padding and the equality factor are in different variables.
theorem tableShaped_degree : IndividualDegreeLE tableShaped 3 := by
  intro k
  have hc : DegreeLEAt (fun z : Vector E 2 ↦
      evalMle tLift z * evalMle tLift z + evalMle tLift z) k 2 :=
    ((DegreeLEAt.evalMle tLift).mul (DegreeLEAt.evalMle tLift)).add
      ((DegreeLEAt.evalMle tLift).mono (by omega))
  by_cases hk : k < 2
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · -- In `z_0`: the padding has degree `0`, the equality factor `1`, the constraint `2`.
      have hz : DegreeLEAt (fun z : Vector E 2 ↦ z[0]) 0 1 := DegreeLEAt.coord_self (by omega)
      have he : DegreeLEAt (fun z : Vector E 2 ↦ (1 - a) * (1 - z[0]) + a * z[0]) 0 1 :=
        (((DegreeLEAt.const (1 - a)).mul
            (((DegreeLEAt.const 1).mono (Nat.zero_le 1)).sub hz)).mono (by omega)).add
          (((DegreeLEAt.const a).mul hz).mono (by omega))
      exact (((DegreeLEAt.coord_ne (n := 2) (by omega) (by omega)).mul he).mul hc).mono
        (by omega)
    · -- In `z_1`: the padding has degree `1`, the equality factor `0`, the constraint `2`.
      have he : DegreeLEAt (fun z : Vector E 2 ↦ (1 - a) * (1 - z[0]) + a * z[0]) 1 0 :=
        DegreeLEAt.of_set_eq fun z hk x ↦ by
          rw [Vector.getElem_set_ne hk (by omega) (by omega)]
      exact (((DegreeLEAt.coord_self (n := 2) (by omega)).mul he).mul hc).mono (by omega)
  · exact fun _ hk' ↦ absurd hk' hk

/-! ## The final check is load-bearing -/

-- For every statement, the one with its claim moved off the summand at its point has no
-- security for the last message without its check, at any error: the true values carry it into
-- the output relation.
example {err : Typed.Errors (Typed.sayTree (Vector E 2)) (Typed.sayRoles _)}
    (S : Typed.Security (Typed.sendChecked NoOracle (Vector E 2)
      (fun p ↦ V.values (SumcheckRound.ctxOf p) p.1.1.2.1.reverse) (fun _ _ ↦ true)
      (finalOut (X := Unit) (F := E) (n := 2) (m := 2)))
      (SumcheckRound.rel (family V wtOne nodes noSide) 2) (relOut V noSide) err)
    (s : SumcheckRound.Stmt Unit E 2) : False :=
  Typed.sendChecked_no_security S ((), (s.2.1, V.summand ctx s.2.1.reverse + 1)) noO
    (fun _ h ↦ one_ne_zero (add_eq_left.mp ((mem_rel_self V wtOne nodes noSide _).mp h).2))
    (V.values ctx s.2.1.reverse) rfl ()
    ⟨rfl, trivial⟩

-- Completeness of both variants on `t₁ · t₂`.
theorem completePlain :
    Typed.Complete (plain V nodes) (relIn V unitWeights noSide) (relOut V noSide) :=
  weightedComplete V unitWeights nodes noSide V_degree nodes_injective

theorem completeNormalized :
    Typed.Complete (normalized V (fun _ ↦ p) nodes) (relIn V wtEq noSide) (relOut V noSide) :=
  weightedComplete V (eqWeights fun _ ↦ p) nodes noSide V_degree nodes_injective

/-- A side condition: the first entry of the first table is `a`. The sumcheck carries it, in its
input and output relations, without reading it. -/
def firstIsA : SumcheckRound.Ctx Unit NoOracle Unit → Prop := fun ctx ↦ (V.tables ctx 0)[0] = a

-- The honest statement meets the input relation with the side condition, which holds of `t₁`.
example : ((((), (#v[], T)), noO), ()) ∈ relIn V wtOne firstIsA := ⟨rfl, rfl⟩

-- Completeness carries the side condition into the output relation.
theorem completeSide :
    Typed.Complete (plain V nodes) (relIn V unitWeights firstIsA) (relOut V firstIsA) :=
  weightedComplete V unitWeights nodes firstIsA V_degree nodes_injective

/-! ## Knowledge soundness -/

open scoped NNReal

/-- Knowledge soundness of the plain sumcheck on `t₁ · t₂`, at `overE 2` per round; a plain
definition, so it computes. -/
def securityPlain :
    Typed.Security (plain V nodes) (relIn V unitWeights noSide) (relOut V noSide)
      (Typed.Errors.append (Typed.roundsSlot E 2 2).tree (Typed.roundsSlot E 2 2).roles
        (Typed.roundsErrors E 2 (overE 2) 2) (Typed.sayErrors (Vector E 2))) :=
  (weightedSecurity V unitWeights nodes noSide V_degree nodes_injective).mono
    (Typed.Errors.Le.append _ _ (Typed.roundsErrors_le E 2
      (le_of_eq (natCast_div_card_eq_overE 2)) 2) (Typed.Errors.Le.refl _ _ _))

/-- Knowledge soundness of the normalized sumcheck on `t₁ · t₂` against `eq(p, ·)`. -/
def securityNormalized :
    Typed.Security (normalized V (fun _ ↦ p) nodes) (relIn V wtEq noSide) (relOut V noSide)
      (Typed.Errors.append (Typed.roundsSlot E 2 2).tree (Typed.roundsSlot E 2 2).roles
        (Typed.roundsErrors E 2 (overE 2) 2) (Typed.sayErrors (Vector E 2))) :=
  (weightedSecurity V (eqWeights fun _ ↦ p) nodes noSide V_degree nodes_injective).mono
    (Typed.Errors.Le.append _ _ (Typed.roundsErrors_le E 2
      (le_of_eq (natCast_div_card_eq_overE 2)) 2) (Typed.Errors.Le.refl _ _ _))

theorem y_add_one_ne_zero : y + 1 ≠ 0 := fun h ↦
  y_ne_one ((add_eq_zero_iff_eq_neg.mp h).trans (CharTwo.neg_eq 1))

theorem nodes4_injective : Function.Injective nodes4 := by
  have h1 : y + 1 ≠ 1 := fun h ↦ y_ne_zero (add_eq_right.mp h)
  have h2 : y + 1 ≠ y := fun h ↦ one_ne_zero (add_eq_left.mp h)
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [nodes4, y_ne_zero, y_ne_one, y_ne_zero.symm, y_ne_one.symm, y_add_one_ne_zero,
      y_add_one_ne_zero.symm, h1.symm, h2.symm]

theorem Vtoy_degree : ∀ ctx, IndividualDegreeLE (Vtoy.summand ctx) 3 := fun ctx k ↦ by
  have h2 : 2 < Toy.toy.tableColumns := by decide
  have e : Vtoy.summand ctx = fun z ↦
      evalMle (Vtoy.tables ctx ⟨2, h2⟩) z * evalMle (Vtoy.tables ctx ⟨2, h2⟩) z +
        evalMle (Vtoy.tables ctx ⟨2, h2⟩) z := by
    funext z
    simp only [Virtual.summand, Virtual.values, Vtoy, Vector.getElem_ofFn]
  have hv := DegreeLEAt.evalMle (Vtoy.tables ctx ⟨2, h2⟩) (k := k)
  rw [e]
  exact ((hv.mul hv).add (hv.mono (by omega))).mono (by omega)

/-- The rounds of the cubic plain sumcheck over the toy's stack meet the table slot's per-round
error, `overE 3`. -/
def tableRoundsSecurity :
    Typed.Security (rounds Vtoy unitWeights nodes4) (relIn Vtoy unitWeights fun _ ↦ True)
      (SumcheckRound.rel (family Vtoy unitWeights nodes4 fun _ ↦ True) Toy.toy.τmax)
      (Typed.roundsErrors E 3 (overE 3) Toy.toy.τmax) :=
  (roundsSecurity Vtoy unitWeights nodes4 _ Vtoy_degree nodes4_injective).mono
    (Typed.roundsErrors_le E 3 (le_of_eq (natCast_div_card_eq_overE 3)) _)

/-- The family of the plain sumcheck on `t₁ · t₂`. -/
abbrev Φ : SumcheckRound.Family E Unit NoOracle Unit 2 := family V wtOne nodes noSide

/-- The first round's next statement, from a recorded polynomial and a challenge. -/
def nextClaim (p : SumcheckRound.MidStmt Unit E 0 2) (c : E) : SumcheckRound.Stmt Unit E 1 :=
  SumcheckRound.next 0 p.1 (SumcheckRound.evaluate 2 p.2 c) c

/-- The round check is load-bearing: the first round's challenge drawn without checking the
polynomial has no knowledge error below one, whatever the extractor, since from a running claim
off by one the honest polynomial is carried into the next relation at every challenge. -/
theorem unchecked_round_one_le {e : ℝ≥0}
    (S : Typed.Security (Typed.sampleChallenge NoOracle E (fun _ ↦ true) nextClaim)
      (SumcheckRound.relMid Φ 0) (SumcheckRound.rel Φ 1) (Typed.drawErrors E e)) : 1 ≤ e :=
  Typed.sampleChallenge_one_le S
    (((), (#v[], Φ.claim ctx 0 #v[] + 1)), Φ.poly ctx 0 #v[]) noO
    (fun _ h ↦ one_ne_zero (add_eq_left.mp h.1.2)) rfl fun c ↦
      ⟨(), trivial, (family_honest V wtOne nodes noSide V_degree nodes_injective).next ctx 0 #v[] c
        (by decide)⟩

/-- The wire: a round read on the wire, `d` of its coefficients, keeps the round's security at
the same errors. -/
example (S : Typed.Security (SumcheckRound.round Φ.poly 0 Φ.weight) (SumcheckRound.rel Φ 0)
      (SumcheckRound.rel Φ 1) (Typed.roundErrors E 2 (overE 2))) :
    Nonempty (Typed.Security ((SumcheckRound.round Φ.poly 0 Φ.weight).decode
        (fun s w ↦ decodeWire (Φ.weight s.1 0) 1 s.2.2 w) fun _ q ↦ encodeWire 1 q)
      (SumcheckRound.rel Φ 0) (SumcheckRound.rel Φ 1) fun _ ↦ Typed.drawErrors E (overE 2)) :=
  ⟨transport S 1⟩

end LeanVMTests.Protocol.Sumcheck

end

-- tests/LeanVMTests/Protocol/TableSumcheck.lean
section

/-!
# Table sumcheck tests

On an instance with two sumcheck tables of log-heights 2 and 1, one column each, both columns
Boolean, the taller table with a second constraint that is the zero polynomial; no bus, so the
bus phase's output is written by hand: a point `ζ`, one form on the push side per table, and the
totals those forms reach on the honest stack.

* **Sizes and positions.** `τ_max = 2`, `B = 3`, two final values; the constraints are numbered
  table by table and the columns too (`constraintPos`, `columnPos`, `position_val`).
* **The weights.** A table's weight at a point is `∏_{m<τ_t} (1 + ζ_m + r_m) · ∏_{m≥τ_t} r_m`,
  the deployed verifier's `weights[index]` (`crates/verifier/src/bus.rs` at leanVM
  `127510d1`).
* **The target** (`sum_tableSummand`). On the honest stack the sum of the summand over the
  cube is `Σ_s ξ^(B + s) · total_s`, the batch of the claimed values, nonzero; the true values are
  the claimed ones.
* **An honest run** is accepted: each round's honest polynomial passes its check, the honest
  values pass the final check, and every final claim holds of the stack. On the two-table
  instance, and in one round on the toy instance, whose table has a form on each side of the
  bus.
* **A row violating a constraint** (a non-Boolean cell) makes the true value of that constraint,
  and of no other, nonzero; the honest first round fails its check against the derived target,
  and a prover that repairs each round's check from the wire's derived coefficient is caught by
  the final check.
* **Variable order.** The running claim after the rounds is the summand at
  the challenges in coordinate order, the first challenge the highest coordinate; read in the
  order drawn, the point mismatches `eq(ζ_{<τ_t}, ·)` and the padding.
* **Shared bus powers.** With side `s` of table `t` at its own power instead
  of the shared `ξ^(B + s)`, the sum over the cube is not the target.
* **Column groups.** A table with no constraint, flush or count column
  takes no part: on an instance with a taller column group the number of rounds is the sumcheck
  tables' `τ_max`.
* **Inhabitants.** The phase fills the slot `tableSlot` on the toy instance, and its parts'
  completeness halves compose (`tableSumcheckComplete`), with inhabitants on both instances.
* **The checks are load-bearing.** Without the final check the last message has no security at
  any error, whatever the extractor; without the round check the first round's challenge has no
  knowledge error below one.

A plain file, so `#guard` evaluates the compiled definitions. Values of `E` written with numerals
are named as definitions before a guard uses them.
-/

namespace LeanVMTests.Protocol.TableSumcheck

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.TableSumcheck CompPoly CPoly
  CMlPolynomialEval

/-! ## A two-table instance -/

/-- Two tables of log-heights 2 and 1, one column each. -/
abbrev shape : Shape := ⟨2, fun j ↦ if j.val = 0 then 2 else 1, fun _ ↦ 1⟩

/-- Their columns' blocks in the stack, the taller first. -/
def blocks : Blocks := ⟨2, fun b ↦ if b.val = 0 then 2 else 1, fun a b h ↦ by
  fin_cases a <;> fin_cases b <;> simp_all⟩

theorem blocks_total : blocks.total ≤ 2 ^ 3 := by
  simp [blocks, Blocks.total, Blocks.offsetNat]
  decide

/-- Table `j`'s column is block `j`: cells `0 to 3` and `4 to 5` of a stack of eight. -/
def layout : Layout 3 shape.ColumnId (fun c ↦ shape.τ c.1) :=
  (blocks.layout blocks_total).comap (fun c ↦ c.1) fun _ ↦ rfl

/-- The column is Boolean. -/
def bool : CMvPolynomial 1 K := CMvPolynomial.X 0 * CMvPolynomial.X 0 - CMvPolynomial.X 0

theorem bool_totalDegree : bool.totalDegree ≤ 2 := by
  rw [totalDegree_equiv (S := K), bool]
  erw [CPoly.map_sub]
  rw [CPoly.map_mul, CMvPolynomial.fromCMvPolynomial_X]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp))

theorem zero_totalDegree : (0 : CMvPolynomial 1 K).totalDegree ≤ 2 := by
  rw [totalDegree_equiv (S := K)]
  simp

/-- The instance: table 0 carries `X² − X` and the zero polynomial, table 1 carries `X² − X`. -/
abbrev twoTab : M3Instance where
  toShape := shape
  Stmt := Unit
  constraints := fun j ↦ if j.val = 0 then [bool, 0] else [bool]
  flushes := fun _ ↦ []
  d := 2
  constraints_degree := fun j C h ↦ by
    split at h
    · rcases List.mem_pair.mp h with rfl | rfl
      · exact bool_totalDegree
      · exact zero_totalDegree
    · rw [List.mem_singleton.mp h]; exact bool_totalDegree
  flushes_degree := fun _ f h ↦ absurd h List.not_mem_nil
  counts := fun _ ↦ []
  rows := fun j ↦ 2 ^ shape.τ j
  rows_le := fun _ ↦ le_rfl
  padRow := fun _ _ ↦ 0
  boundary := []
  μ := 3
  layout := layout
  nLines := 0
  publicLines := fun _ ↦ #v[]
  derived := fun _ ↦ none
  keccak := none

/-- The two sumcheck tables. -/
def t0 : twoTab.SumcheckTables := ⟨0, by decide⟩
def t1 : twoTab.SumcheckTables := ⟨1, by decide⟩

/-! ## Sizes and positions -/

#guard twoTab.τmax = 2
#guard twoTab.B = 3
#guard twoTab.tableColumns = 2
#guard twoTab.busClaims = 0
-- The constraints are numbered table by table: table 0's two, then table 1's.
#guard (constraintPos twoTab ⟨t0, ⟨0, by decide⟩⟩ : ℕ) = 0
#guard (constraintPos twoTab ⟨t0, ⟨1, by decide⟩⟩ : ℕ) = 1
#guard (constraintPos twoTab ⟨t1, ⟨0, by decide⟩⟩ : ℕ) = 2
-- The columns too: one value per column, table by table.
#guard (columnPos twoTab ⟨t0, ⟨0, by decide⟩⟩ : ℕ) = 0
#guard (columnPos twoTab ⟨t1, ⟨0, by decide⟩⟩ : ℕ) = 1

/-! ## The bus phase's output, by hand -/

/-- Values of `E`. -/
def ζ0 : E := y + 1
def ζ1 : E := y * y
def ξ : E := y * y + y + 1
def w0 : E := y
def w1 : E := y * y + 1

/-- The bus point. -/
def ζ : Vector E twoTab.τmax := #v[ζ0, ζ1]

/-- The row polynomial `X`, within the degree bound. -/
def xRow (j : Fin twoTab.ntab) : twoTab.RowPoly j :=
  ⟨CMvPolynomial.X 0, by
    rw [totalDegree_equiv (S := K)]
    simp [CMvPolynomial.fromCMvPolynomial_X]⟩

/-- One push form per table, `w_t · X`; nothing on the pull and count sides. -/
def forms : Fin 3 → (j : twoTab.SumcheckTables) → twoTab.Form j.1 :=
  fun s j ↦ if s.val = 0 then [(if j.1.val = 0 then w0 else w1, xRow j.1)] else []

/-- The honest stack: table 0's column `[1, 0, 1, 1]`, table 1's `[0, 1]`. -/
def honest : Column 3 := ⟨#v[1, 0, 1, 1, 0, 1, 0, 0]⟩

#guard M3Holds twoTab () honest

/-- The bus output on a stack: the point, the forms, and the totals they reach on the stack. -/
def busOutOn (q : Column 3) : BusOut twoTab where
  point := ζ
  forms := forms
  totals := fun s ↦ ∑ t, M3Instance.Form.eval twoTab (forms s t) q (twoTab.lowPoint ζ t)
  columns := #v[]

/-- The oracle: the stack. -/
def oracles (q : Column 3) : ∀ i, TheOracle twoTab i := fun _ ↦ q

def out : BusOut twoTab := busOutOn honest

/-- The sumcheck's data: the statement, the bus output, `ξ`. -/
def x : Data twoTab := (((), out), ξ)

def ctx : SumcheckRound.Ctx (Data twoTab) (TheOracle twoTab) Unit := ((x, oracles honest), ())

/-- The verifier's domain of each round: the points `0, 1` with unit weights. -/
def dom : SumcheckRound.Weights E (Data twoTab) :=
  Sumcheck.domain (n := twoTab.τmax) Sumcheck.unitWeights

/-! ## The weights -/

def r0 : E := y * y * y
def r1 : E := y + y * y

-- A table's weight at `r` is `∏_{m<τ_t} (1 + ζ_m + r_m) · ∏_{m≥τ_t} r_m`: the deployed verifier's
-- `weights[t] *= if tau > m { 1 + ζ_m + r_m } else { r_m }`.
#guard prodWeight (tableWeights twoTab ζ t0) #v[r0, r1] = (1 + ζ0 + r0) * (1 + ζ1 + r1)
#guard prodWeight (tableWeights twoTab ζ t1) #v[r0, r1] = (1 + ζ0 + r0) * r1

/-! ## The target -/

/-- The verifier's target: the claimed values batched by `ξ`. -/
def T : E := powerBatch (claimed twoTab x.1) ξ

-- The target is `Σ_s ξ^(B + s) · total_s`, derived from the bus phase's totals, and not zero.
#guard T = ∑ s : Fin 3, out.totals s * ξ ^ (twoTab.B + s.val)
#guard T ≠ 0
-- On the honest stack the true values are the claimed ones: the constraints' extensions are zero
-- at `ζ` and the forms reach their totals.
#guard ∀ k : Fin (twoTab.B + 3), trueValues twoTab x.1 honest k = claimed twoTab x.1 k
-- The sum of the summand over the cube is the target (`sum_tableSummand`).
#guard Sumcheck.weightedSum (tableSummand twoTab) Sumcheck.unitWeights ctx = T

/-! ## Runs of the rounds

The honest prover's round polynomials interpolate over `E`, which the interpreter computes slowly,
and a definition is evaluated again by every guard that reads it, so
each run is computed once, inside one guard. -/

/-- The challenges. -/
def c0 : E := y * y * y + y
def c1 : E := y * y + 1

/-- The rounds of a run at the challenges `c0, c1`: the prover's first polynomial, and the
polynomials sent with the statements they lead to. With `repair`, the prover sends its polynomial
with coefficient 1 derived from the running claim, as the wire's decoder does, so that it passes
the round's check whatever the claim. -/
structure Run where
  /-- The prover's first polynomial, before any repair. -/
  p0 : SumcheckRound.Message E 3
  /-- The first polynomial sent. -/
  q0 : SumcheckRound.Message E 3
  /-- The statement after the first round. -/
  s1 : SumcheckRound.Stmt (Data twoTab) E 1
  /-- The second polynomial sent. -/
  q1 : SumcheckRound.Message E 3
  /-- The statement after the second round. -/
  s2 : SumcheckRound.Stmt (Data twoTab) E 2

/-- The run from a context and a first statement. -/
def run (ctx : SumcheckRound.Ctx (Data twoTab) (TheOracle twoTab) Unit)
    (s0 : SumcheckRound.Stmt (Data twoTab) E 0) (repair : Bool) : Run :=
  let send := fun (j : ℕ) (claim : E) (q : SumcheckRound.Message E 3) ↦
    if repair then Sumcheck.decodeRound (dom s0.1 j) 1 claim q else q
  let p0 := Sumcheck.roundPoly (tableSummand twoTab) Sumcheck.unitWeights nodes ctx 0 #v[]
  let q0 := send 0 s0.2.2 p0
  let s1 := SumcheckRound.next 0 s0 (SumcheckRound.evaluate 3 q0 c0) c0
  let q1 := send 1 s1.2.2
    (Sumcheck.roundPoly (tableSummand twoTab) Sumcheck.unitWeights nodes ctx 1 s1.2.1)
  ⟨p0, q0, s1, q1, SumcheckRound.next 1 s1 (SumcheckRound.evaluate 3 q1 c1) c1⟩

/-- The honest run's first statement: the derived target. -/
def s0 : SumcheckRound.Stmt (Data twoTab) E 0 := start twoTab x.1 ξ T

/-! ## An honest run, and the variable order -/

#guard
  let r := run ctx s0 false
  let vals := (tableSummand twoTab).values ctx r.s2.2.1.reverse
  let claims := (tableOut twoTab r.s2 vals).2.columns.toList
  -- Each round's honest polynomial passes its check, and the honest values the final check.
  SumcheckRound.check 0 dom s0 r.q0 && SumcheckRound.check 1 dom r.s1 r.q1 &&
  Sumcheck.finalCheck (tableSummand twoTab) r.s2 vals &&
  -- The final point is the challenges in coordinate order, the first challenge the highest.
  decide (r.s2.2.1.reverse = #v[c1, c0]) &&
  -- Every claim the phase hands on holds of the stack: table 0's column at `(c1, c0)`, table 1's
  -- at `c1`, the coordinate of the second round, where table 1 joined.
  claims.all (fun c ↦
    decide (eval₂Mle (twoTab.column honest c.col).values (algebraMap K E) c.point = c.value)) &&
  decide (claims.map (fun c ↦ c.point.toList) = [[c1, c0], [c1]]) &&
  -- Variable order: the running claim after the rounds is the summand at the challenges in
  -- coordinate order; read in the order drawn, the point misses it, since `eq(ζ_{<τ_t}, ·)` and
  -- the padding see the wrong coordinates, and the final check rejects the honest values there.
  decide (r.s2.2.2 = (tableSummand twoTab).summand ctx #v[c1, c0]) &&
  decide (r.s2.2.2 ≠ (tableSummand twoTab).summand ctx #v[c0, c1]) &&
  !Sumcheck.finalCheck (tableSummand twoTab) (r.s2.1, (r.s2.2.1.reverse, r.s2.2.2)) vals

/-! ## A row violating a constraint -/

/-- Table 0's third cell is `2`, not Boolean. -/
def bad : Column 3 := ⟨#v[1, 0, K.ofBits 2, 1, 0, 1, 0, 0]⟩

#guard ¬ M3Holds twoTab () bad

def xBad : Data twoTab := (((), busOutOn bad), ξ)
def ctxBad : SumcheckRound.Ctx (Data twoTab) (TheOracle twoTab) Unit := ((xBad, oracles bad), ())
def TBad : E := powerBatch (claimed twoTab xBad.1) ξ

-- The violated constraint's true value is nonzero; the zero constraint's and table 1's are zero;
-- the forms still reach their totals.
#guard trueValues twoTab xBad.1 bad ⟨0, by decide⟩ ≠ 0
#guard trueValues twoTab xBad.1 bad ⟨1, by decide⟩ = 0 ∧
  trueValues twoTab xBad.1 bad ⟨2, by decide⟩ = 0
#guard ∀ s : Fin 3, trueValues twoTab xBad.1 bad (Fin.natAdd twoTab.B s) =
  claimed twoTab xBad.1 (Fin.natAdd twoTab.B s)
-- So the sum over the cube is not the target.
#guard Sumcheck.weightedSum (tableSummand twoTab) Sumcheck.unitWeights ctxBad ≠ TBad

def b0 : SumcheckRound.Stmt (Data twoTab) E 0 := start twoTab xBad.1 ξ TBad

#guard
  let r := run ctxBad b0 true
  -- The honest first polynomial fails its check against the derived target.
  !SumcheckRound.check 0 dom b0 r.p0 &&
  -- Repaired, each round passes its check.
  SumcheckRound.check 0 dom b0 r.q0 && SumcheckRound.check 1 dom r.s1 r.q1 &&
  -- The final check catches it: the true values at the final point miss the running claim.
  !Sumcheck.finalCheck (tableSummand twoTab) r.s2
    ((tableSummand twoTab).values ctxBad r.s2.2.1.reverse)

/-! ## Shared bus powers -/

/-- What table `t` owes with side `s` at the table's own power `ξ^(B + 3t + s)` instead of the
shared `ξ^(B + s)`. -/
def rowValuePerTable (x : Data twoTab) (t : twoTab.SumcheckTables)
    (e : Fin (twoTab.width t.1) → E) : E :=
  (∑ i : Fin (twoTab.constraints t.1).length,
    x.2 ^ (constraintPos twoTab ⟨t, i⟩ : ℕ) * evalRow (twoTab.constraints t.1)[i] e) +
  ∑ s : Fin 3, x.2 ^ (twoTab.B + 3 * t.1.val + s.val) * formAt (x.1.2.forms s t) e

/-- The summand with per-table side powers. -/
def perTable : Sumcheck.Virtual E (Data twoTab) (TheOracle twoTab) Unit twoTab.τmax
    twoTab.tableColumns where
  tables := (tableSummand twoTab).tables
  formula := fun x z v ↦ ∑ t : twoTab.SumcheckTables,
    prodWeight (tableWeights twoTab x.1.2.point t) z * rowValuePerTable x t (tableValues twoTab v t)

-- With per-table powers the honest sum is not the target: the target no longer factors through
-- the totals.
#guard Sumcheck.weightedSum perTable Sumcheck.unitWeights ctx ≠ T

/-! ## Column groups -/

/-- A column group of log-height 3 beside the two sumcheck tables. -/
abbrev groupShape : Shape := ⟨3, fun j ↦ if j.val = 0 then 3 else if j.val = 1 then 2 else 1,
  fun _ ↦ 1⟩

def groupBlocks : Blocks :=
  ⟨3, fun b ↦ if b.val = 0 then 3 else if b.val = 1 then 2 else 1, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩

theorem groupBlocks_total : groupBlocks.total ≤ 2 ^ 4 := by
  simp [groupBlocks, Blocks.total, Blocks.offsetNat]
  decide

/-- The instance: table 0 a column group, tables 1 and 2 Boolean. -/
abbrev withGroup : M3Instance where
  toShape := groupShape
  Stmt := Unit
  constraints := fun j ↦ if j.val = 0 then [] else [bool]
  flushes := fun _ ↦ []
  d := 2
  constraints_degree := fun j C h ↦ by
    split at h
    · exact absurd h List.not_mem_nil
    · rw [List.mem_singleton.mp h]; exact bool_totalDegree
  flushes_degree := fun _ f h ↦ absurd h List.not_mem_nil
  counts := fun _ ↦ []
  rows := fun j ↦ 2 ^ groupShape.τ j
  rows_le := fun _ ↦ le_rfl
  padRow := fun _ _ ↦ 0
  boundary := []
  μ := 4
  layout := (groupBlocks.layout groupBlocks_total).comap (fun c ↦ c.1) fun _ ↦ rfl
  nLines := 0
  publicLines := fun _ ↦ #v[]
  derived := fun _ ↦ none
  keccak := none

-- The column group is the tallest table, and no sumcheck table: the sumcheck runs `τ_max = 2`
-- rounds, not 3, and sends two values, not three.
#guard ¬ withGroup.SumcheckTable 0
#guard withGroup.τmax = 2
#guard withGroup.tableColumns = 2

/-! ## A run on the toy instance -/

/-- The row polynomial `X_i` of the toy's table, within the degree bound. -/
def toyRow (i : Fin 3) (j : Fin Toy.toy.ntab) : Toy.toy.RowPoly j :=
  ⟨CMvPolynomial.X i, by
    rw [totalDegree_equiv (S := K)]
    simp [CMvPolynomial.fromCMvPolynomial_X]⟩

/-- One form per side: `w0 · X₀` pushed, `w1 · X₁` pulled, `X₂` on the count side. -/
def toyForms : Fin 3 → (j : Toy.toy.SumcheckTables) → Toy.toy.Form j.1 :=
  fun s j ↦ [(if s.val = 0 then w0 else if s.val = 1 then w1 else 1, toyRow s j.1)]

/-- The toy's bus point. -/
def ζToy : Vector E Toy.toy.τmax := #v[ζ0]

/-- The toy's bus output on its honest stack: the totals its forms reach there. -/
def outToy : BusOut Toy.toy where
  point := ζToy
  forms := toyForms
  totals := fun s ↦
    ∑ t, M3Instance.Form.eval Toy.toy (toyForms s t) Toy.honest (Toy.toy.lowPoint ζToy t)
  columns := #v[]

def xToy : Data Toy.toy := (((1 : K), outToy), ξ)
def ctxToy : SumcheckRound.Ctx (Data Toy.toy) (TheOracle Toy.toy) Unit :=
  ((xToy, fun _ ↦ Toy.honest), ())
def TToy : E := powerBatch (claimed Toy.toy xToy.1) ξ
def s0Toy : SumcheckRound.Stmt (Data Toy.toy) E 0 := start Toy.toy xToy.1 ξ TToy

#guard Toy.toy.τmax = 1 ∧ Toy.toy.B = 1 ∧ Toy.toy.tableColumns = 3 ∧ Toy.toy.busClaims = 0
#guard M3Holds Toy.toy (1 : K) Toy.honest
-- The sum over the cube is the target, which every side's total enters.
#guard Sumcheck.weightedSum (tableSummand Toy.toy) Sumcheck.unitWeights ctxToy = TToy
#guard ∀ s : Fin 3, outToy.totals s ≠ 0

#guard
  let q0 := Sumcheck.roundPoly (tableSummand Toy.toy) Sumcheck.unitWeights nodes ctxToy 0 #v[]
  let s1 := SumcheckRound.next 0 s0Toy (SumcheckRound.evaluate 3 q0 c0) c0
  let vals := (tableSummand Toy.toy).values ctxToy s1.2.1.reverse
  -- The round passes its check, the values the final check, and the three claims hold.
  SumcheckRound.check 0 (Sumcheck.domain (n := Toy.toy.τmax) Sumcheck.unitWeights) s0Toy q0 &&
  Sumcheck.finalCheck (tableSummand Toy.toy) s1 vals &&
  (tableOut Toy.toy s1 vals).2.columns.toList.all (fun c ↦ decide
    (eval₂Mle (Toy.toy.column Toy.honest c.col).values (algebraMap K E) c.point = c.value))

/-! ## Inhabitants -/

-- The phase fills the table slot.
example : Typed.Def (TheOracle Toy.toy) (Toy.toy.Stmt × BusOut Toy.toy) Unit
    (Toy.toy.Stmt × TableOut Toy.toy) Unit (tableSlot Toy.toy) :=
  tableSumcheck Toy.toy

/-- **Completeness on the typed framework**: the phase's parts compose, from the bus seam to the
table seam. -/
theorem tableSumcheckComplete (I : M3Instance) (hd : I.d ≤ 2) :
    Typed.Complete (tableSumcheck I) (Seam.bus I) (Seam.table I) :=
  ((Typed.batchComplete (batch_complete I)).append
    (Sumcheck.roundsComplete (tableSummand I) Sumcheck.unitWeights nodes (side I)
      (tableSummand_degree I hd) nodes_injective)).append
    (Sumcheck.finalComplete (tableSummand I) Sumcheck.unitWeights nodes (side I) (tableOut I)
      fun s o w hside ↦ by
        cases w
        exact tableOut_mem_table I s o hside)

/-- Completeness on the toy instance. -/
theorem completeToy :
    Typed.Complete (tableSumcheck Toy.toy) (Seam.bus Toy.toy) (Seam.table Toy.toy) :=
  tableSumcheckComplete Toy.toy le_rfl

/-- Completeness on the two-table instance. -/
theorem completeTwo : Typed.Complete (tableSumcheck twoTab) (Seam.bus twoTab) (Seam.table twoTab) :=
  tableSumcheckComplete twoTab le_rfl

/-! ## Knowledge soundness -/

/-- The final check is load-bearing: the last message without it has no security from the end of
the rounds to the table seam, at any error and whatever the extractor, once a statement meets the
side condition and its running claim is not the summand at its point, since the true values then
pass and land in the table seam. -/
theorem final_unchecked_no_security {I : M3Instance}
    {honest : (SumcheckRound.Stmt (Data I) E I.τmax × ∀ i, TheOracle I i) × Unit →
      Vector E I.tableColumns}
    {err : Typed.Errors (Typed.sayTree (Vector E I.tableColumns)) (Typed.sayRoles _)}
    (S : Typed.Security (Typed.sendChecked (TheOracle I) (Vector E I.tableColumns) honest
      (fun _ _ ↦ true) (tableOut I))
      (SumcheckRound.rel (Sumcheck.family (tableSummand I) Sumcheck.unitWeights nodes (side I))
        I.τmax) (Seam.table I) err)
    (s : SumcheckRound.Stmt (Data I) E I.τmax) (o : ∀ i, TheOracle I i)
    (hside : side I ((s.1, o), ()))
    (hs : s.2.2 ≠ (tableSummand I).summand ((s.1, o), ()) s.2.1.reverse) : False :=
  Typed.sendChecked_no_security S s o
    (fun w h ↦ hs (by
      cases w
      exact ((Sumcheck.mem_rel_self (tableSummand I) Sumcheck.unitWeights nodes (side I) _).mp
        h).2))
    _ rfl () (tableOut_mem_table I s o hside)

/-- The side condition holds on the two-table instance's honest stack: no bus claim, no public
line, no Flock region. -/
theorem side_twoTab (x : Data twoTab) (q : Column 3) (hx : x.1.2.columns = #v[]) :
    side twoTab ((x, oracles q), ()) := by
  refine ⟨fun c hc ↦ ?_, fun l hl ↦ ?_, fun r hr ↦ ?_⟩
  · rw [hx] at hc
    exact absurd hc List.not_mem_nil
  · simp at hl
  · simp at hr

/-- On the two-table instance: a running claim off by one at the end of the rounds leaves the
unchecked last message with no security. -/
theorem final_unchecked_twoTab
    {hp : (SumcheckRound.Stmt (Data twoTab) E twoTab.τmax × ∀ i, TheOracle twoTab i) × Unit →
      Vector E twoTab.tableColumns}
    {err : Typed.Errors (Typed.sayTree (Vector E twoTab.tableColumns)) (Typed.sayRoles _)}
    (S : Typed.Security (Typed.sendChecked (TheOracle twoTab) (Vector E twoTab.tableColumns)
      hp (fun _ _ ↦ true) (tableOut twoTab))
      (SumcheckRound.rel (Sumcheck.family (tableSummand twoTab) Sumcheck.unitWeights nodes
        (side twoTab)) twoTab.τmax) (Seam.table twoTab) err) : False :=
  final_unchecked_no_security S
    (x, (#v[c0, c1], (tableSummand twoTab).summand ctx (#v[c0, c1] : Vector E 2).reverse + 1))
    (oracles honest) (side_twoTab x honest rfl) fun h ↦ one_ne_zero (add_eq_left.mp h)

open scoped NNReal in
/-- The round check is load-bearing: on the two-table instance, the first round's challenge drawn
without checking the polynomial has no knowledge error below one, whatever the extractor, since
from a running claim off by one the honest polynomial is carried into the next relation at every
challenge. -/
theorem round_unchecked_one_le {e : ℝ≥0}
    (S : Typed.Security (Typed.sampleChallenge (TheOracle twoTab) E (fun _ ↦ true)
        (fun p : SumcheckRound.MidStmt (Data twoTab) E 0 3 ↦ fun c ↦
          SumcheckRound.next 0 p.1 (SumcheckRound.evaluate 3 p.2 c) c))
      (SumcheckRound.relMid (Sumcheck.family (tableSummand twoTab) Sumcheck.unitWeights nodes
        (side twoTab)) 0)
      (SumcheckRound.rel (Sumcheck.family (tableSummand twoTab) Sumcheck.unitWeights nodes
        (side twoTab)) 1) (Typed.drawErrors E e)) : 1 ≤ e :=
  Typed.sampleChallenge_one_le S
    ((x, (#v[], Sumcheck.claim (tableSummand twoTab) Sumcheck.unitWeights ctx 0 #v[] + 1)),
      Sumcheck.roundPoly (tableSummand twoTab) Sumcheck.unitWeights nodes ctx 0 #v[])
    (oracles honest) (fun _ h ↦ one_ne_zero (add_eq_left.mp h.1.2)) rfl fun c ↦
      ⟨(), side_twoTab x honest rfl,
        (Sumcheck.family_honest (tableSummand twoTab) Sumcheck.unitWeights nodes (side twoTab)
          (tableSummand_degree twoTab le_rfl) nodes_injective).next ctx 0 #v[] c (by decide)⟩

end LeanVMTests.Protocol.TableSumcheck

end
