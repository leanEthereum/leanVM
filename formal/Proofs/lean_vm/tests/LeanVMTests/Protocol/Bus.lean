import LeanVM.Prover.Fast.Prover
import LeanVM.Protocol.Bus
import LeanVMTests.Protocol.Toy
import LeanVMTests.Protocol.GrandProduct
import CompPoly.Multivariate.Eval
import CompPoly.Multivariate.MvPolyEquiv.Eval
import CompPoly.Multivariate.Operations
import Mathlib.Algebra.MvPolynomial.CommRing
import LeanVM.Protocol.BusSecurity

/-!
# Tests: the bus phase

The parts, in order:

* Bus phase tests
* Bus phase knowledge-soundness tests
-/

/-!
## Bus phase tests

On an instance built for the bus (`busToy`): one table of height 2 with a value column `a` and a
count column `c`, one push flush `(0, a, c, 0, …)`, its slot 0 the constant domain separator; a push boundary block of two constant tuples `(7, 0, …)`, a pull block
`(0, 1, c, 0, …)` whose third coordinate is the committed count column, and a pull block of two
constant tuples `(7, 0, …)`. Both rows are executed. The bus balances exactly when `a = [1, 1]`.
The push side has two blocks of equal height, so the tie order decides the offsets; the count
side has two leaves on a depth of two, so it is padded.

* **The side conditions** hold, the separator among them, and the instance's sizes: `μ_bus = 2`,
  one boundary column.
* **The tie order.** The push side keeps its boundary block before the table's flush (a stable
  sort): the boundary block at offset 0, the flush at offset 2.
* **The honest stack.** `M3Holds` holds; at a challenge `(α, β)` the push and pull products agree
  and the count product is nonzero, so the honest roots pass the check.
* **The leaves at a point** (`leaf_decomposition`) on all three sides at a point off the cube.
* **The last step.** With the leaf claims true at `ζ` and the honest values, every side's forms
  sum to its total, the boundary claim holds, and the forms carry each flush's terms.
* **The zero-count mutation.** A count cell `0` keeps the bus balanced but makes the count product
  `0`: the honest roots fail the check, and `M3Holds` fails at the counts alone. Without the
  check, the roots step has no security at any error (`roots_unchecked_no_security`, over any
  instance with such a stack and honest padding rows): the check is load-bearing.
* **The pad.** The count side padded with `0` instead of `1` has product `0`: the honest prover
  would be rejected.
* **The spine's toy** meets the side conditions too; its public line holds at the statement its
  stack satisfies and fails at another; completeness has inhabitants on both.

The phase runs here by parts (the challenges and roots, the leaves at a point, the last step): the
grand-product argument between them is the one the grand-product tests run by hand, and the
composed honest run is `busComplete`.

A plain file, so `#guard` evaluates the compiled definitions. Values of `E` written with numerals
are named as definitions before a guard uses them.
-/

namespace LeanVMTests.Protocol.Bus

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Bus CompPoly CPoly
  CMlPolynomialEval OracleComp OracleSpec

/-! ### The instance -/

/-- One table of height two and width two. -/
abbrev shape : Shape := ⟨1, fun _ ↦ 1, fun _ ↦ 2⟩

/-- The two columns' blocks in the stack. -/
def colBlocks : Blocks := ⟨2, fun _ ↦ 1, fun _ _ _ ↦ le_rfl⟩

theorem colBlocks_total : colBlocks.total ≤ 2 ^ 2 := by
  simp [colBlocks, Blocks.total, Blocks.offsetNat]
  native_decide

/-- Column `i` is the aligned block `i`: cells `2i, 2i + 1`. -/
def layout : Layout 2 shape.ColumnId (fun c ↦ shape.τ c.1) :=
  (colBlocks.layout colBlocks_total).comap (fun c ↦ ⟨c.2.val, c.2.isLt⟩) fun _ ↦ rfl

/-- The push flush `(0, a, c, 0, …)`: slot 0, the domain separator, is constant. -/
def flush : Side × Vector (CMvPolynomial 2 K) 16 :=
  (.push, Vector.ofFn fun k ↦
    if k.val = 1 then CMvPolynomial.X 0 else if k.val = 2 then CMvPolynomial.X 1 else 0)

private theorem flush_totalDegree (k : Fin 16) : (flush.2.get k).totalDegree ≤ 1 := by
  rw [totalDegree_equiv (S := K)]
  simp only [flush, Vector.get_ofFn]
  split
  · simp [CMvPolynomial.fromCMvPolynomial_X]
  · split
    · simp [CMvPolynomial.fromCMvPolynomial_X]
    · simp

/-- Two constant tuples `(7, 0, …)` on a side. -/
def constBlock (s : Side) : BoundaryBlock shape where
  κ := 1
  side := s
  coords := Vector.ofFn fun k ↦ if k.val = 0 then .const (K.ofBits 7) else .const 0

/-- The pull block `(0, 1, c, 0, …)`: the flush's separator, a known column of ones and the
committed count column. -/
def countPull : BoundaryBlock shape where
  κ := 1
  side := .pull
  coords := Vector.ofFn fun k ↦
    if k.val = 1 then .known ⟨#v[1, 1]⟩ else if k.val = 2 then .committed ⟨0, 1⟩ rfl else .const 0

/-- The instance. -/
abbrev busToy : M3Instance where
  toShape := shape
  Stmt := Unit
  flushes := fun _ ↦ [flush]
  d := 2
  flushes_degree := fun _ f h k ↦ by
    rw [List.mem_singleton.mp h]; exact (flush_totalDegree k).trans (by native_decide)
  counts := fun _ ↦ [1]
  rows := fun j ↦ 2 ^ shape.τ j
  rows_le := fun _ ↦ le_rfl
  padRow := fun _ _ ↦ 0
  boundary := [constBlock .push, countPull, constBlock .pull]
  μ := 2
  layout := layout
  nLines := 0
  publicLines := fun _ ↦ #v[]
  derived := fun _ ↦ none
  keccak := none

/-! ### Sizes and side conditions -/

#guard busToy.μBus = 2
#guard busToy.busClaims = 1
#guard busToy.τmax = 1
#guard leafCount busToy 0 = 4 ∧ leafCount busToy 1 = 4 ∧ leafCount busToy 2 = 2

/-- Four push leaves: `μ_bus = 2`. -/
theorem μBus_eq : busToy.μBus = 2 := by
  change Nat.clog 2 busToy.pushLeaves = 2
  rw [show busToy.pushLeaves = 2 ^ 2 by native_decide, Nat.clog_pow _ _ one_lt_two]

/-- A flush whose slot 0 is the zero polynomial meets the separator condition. -/
theorem separator_of_zero {I : M3Instance}
    (h0 : ∀ j (f : Fin (I.flushes j).length), (flushPolys j f)[0] = 0) :
    ∀ j (f : Fin (I.flushes j).length) (r r' : Fin (I.width j) → K),
      ((flushPolys j f)[0]).eval r = ((flushPolys j f)[0]).eval r' := fun j f r r' ↦ by
  rw [h0 j f, CMvPolynomial.eval_zero, CMvPolynomial.eval_zero]

/-- The side conditions hold. -/
theorem conditions : Conditions busToy where
  one_le_d := by native_decide
  pull_fits := by rw [μBus_eq]; native_decide
  count_fits := by rw [μBus_eq]; native_decide
  separator := separator_of_zero fun _ f ↦ by
    obtain ⟨_ | _, hf⟩ := f
    · show (LeanVMTests.Protocol.Bus.flush.2)[0] = 0
      simp [LeanVMTests.Protocol.Bus.flush]
    · simp at hf

/-! ### The tie order -/

/-- The kind of a block, for the guards. -/
def kind {I : M3Instance} : Source I → String
  | .boundary _ => "boundary"
  | .flush _ _ => "flush"
  | .count _ _ => "count"

-- The push side's two blocks have the same height; the boundary block stays first.
#guard (sorted busToy 0).map kind = ["boundary", "flush"]
#guard (List.finRange (blocks busToy 0).n).map (blocks busToy 0).offset = [0, 2]
#guard (sorted busToy 1).map kind = ["boundary", "boundary"]
#guard (sorted busToy 2).map kind = ["count"]

/-! ### The honest stack -/

/-- `a = [1, 1]`, `c = [x, x + 1]`. -/
def honest : Column 2 := ⟨#v[1, 1, K.ofBits 2, K.ofBits 3]⟩

#guard M3Holds busToy () honest
#guard busToy.PaddingHonest honest

/-- Challenges off the cube. -/
def α : Fin 16 → E := fun i ↦ y ^ (i.val + 1) + 1
def β : E := y * y * y + 1
def ζ : Vector E busToy.μBus := Vector.ofFn fun i ↦ if i.val = 0 then y + 1 else y * y
def e0 : E := 0

/-- The three leaf stacks of the honest stack at the challenges. -/
def pushHonest : CMlPolynomialEval E busToy.μBus := pushLeaves busToy α β honest
def pullHonest : CMlPolynomialEval E busToy.μBus := pullLeaves busToy α β honest
def countHonest : CMlPolynomialEval E busToy.μBus := countLeaves busToy honest

-- The push and pull products agree, and the count product is nonzero.
#guard (∏ x : Fin (2 ^ busToy.μBus), pushHonest[x]) = ∏ x : Fin (2 ^ busToy.μBus), pullHonest[x]
#guard (∏ x : Fin (2 ^ busToy.μBus), countHonest[x]) ≠ e0

/-- The oracles holding a stack. -/
def oracles (q : Column 2) : ∀ i, TheOracle busToy i := fun _ ↦ q

-- The honest roots pass the check.
#guard decide ((rootsHonest busToy ((((), (α, β)), oracles honest), ())).2 ≠ 0)

/-! ### The leaves at a point -/

#guard ∀ k : Fin 3, evalMle (sideLeaves busToy k α β honest) ζ =
  (∑ b, (blocks busToy k).selectorWeight (conditions.fits k) b ζ *
    (src busToy k b).leafEval α β honest ((blocks busToy k).lowPoint (conditions.fits k) b ζ)) +
  (1 + ∑ b, (blocks busToy k).selectorWeight (conditions.fits k) b ζ)

/-! ### The last step -/

/-- The leaf claims, true at `ζ`. -/
def v (k : Fin 3) : E := evalMle (sideLeaves busToy k α β honest) ζ

/-- The grand-product argument's last statement. -/
def last : Gkr.LayerStmt (Data busToy) E 3 busToy.μBus := (((), (α, β)), (ζ, v))

/-- What the bus phase hands on with the honest values. -/
def out : BusOut busToy := busOut conditions last (honestValues conditions honest ζ)

-- Every side's forms sum to its total.
#guard ∀ k : Fin 3, ∑ j, M3Instance.Form.eval busToy (out.forms k j) honest
  (busToy.lowPoint out.point j) = out.totals k
-- The boundary claim, on the count column, holds.
#guard ∀ c ∈ out.columns.toList,
  eval₂Mle (busToy.column honest c.col).values (algebraMap K E) c.point = c.value
-- A wrong leaf claim breaks its side's equation.
#guard ∑ j, M3Instance.Form.eval busToy
  ((busOut conditions (((), (α, β)), (ζ, fun k ↦ v k + 1)) (honestValues conditions honest ζ)).forms
    0 j) honest (busToy.lowPoint out.point j) ≠
  (busOut conditions (((), (α, β)), (ζ, fun k ↦ v k + 1))
    (honestValues conditions honest ζ)).totals 0
-- The push side's form on the table: `β` against `1` and seventeen terms in all, the pull side's
-- none (its blocks are boundary blocks), the count side's one.
#guard ∀ j, (out.forms 0 j).length = 17 ∧ (out.forms 1 j).length = 0 ∧ (out.forms 2 j).length = 1

/-! ### The zero-count mutation: the check `R_c ≠ 0` is load-bearing -/

/-- A count cell `0`. -/
def zeroCount : Column 2 := ⟨#v[1, 1, K.ofBits 2, 0]⟩

-- The bus still balances; only the counts fail.
#guard busToy.Balanced zeroCount ∧ busToy.PaddingHonest zeroCount
#guard ¬ busToy.CountsNonzero zeroCount
/-- The three leaf stacks of the zero-count stack. -/
def pushZero : CMlPolynomialEval E busToy.μBus := pushLeaves busToy α β zeroCount
def pullZero : CMlPolynomialEval E busToy.μBus := pullLeaves busToy α β zeroCount
def countZero : CMlPolynomialEval E busToy.μBus := countLeaves busToy zeroCount

#guard (∏ x : Fin (2 ^ busToy.μBus), pushZero[x]) = ∏ x : Fin (2 ^ busToy.μBus), pullZero[x]
-- The count product is `0`, so the roots fail the check.
#guard (∏ x : Fin (2 ^ busToy.μBus), countZero[x]) = e0
#guard ¬ decide ((rootsHonest busToy ((((), (α, β)), oracles zeroCount), ())).2 ≠ 0)

/-- Without the check `R_c ≠ 0`, the roots step has no security from `afterChallenge` to the
grand-product argument's input relation, at any error and whatever the extractor: a stack whose
bus balances and whose lines and Keccak predicate hold, but with a zero count, has no witness, and
its honest roots land in the argument's input relation, its padding rows honest. `zeroCount` is
such a stack, by the guards above; the kernel cannot evaluate the bus's permutation on a concrete
stack, so the facts are hypotheses here. -/
theorem roots_unchecked_no_security {I : M3Instance} (h : Conditions I) (s : I.Stmt)
    (q : Column I.μ) (hb : I.Balanced q) (hl : I.PublicLinesHold s q) (ha : I.aux q) (hpad : I.PaddingHonest q)
    (hz : ¬ I.CountsNonzero q) (α : Fin 16 → E)
    (β : E) {hp : (Data I × ∀ i, TheOracle I i) × Unit → E × E}
    {err : Typed.Errors (Typed.sayTree (E × E)) (Typed.sayRoles _)}
    (S : Typed.Security (Typed.sendChecked (TheOracle I) (E × E) hp (fun _ _ ↦ true)
      fun (x : Data I) (r : E × E) ↦ (x, ![r.1, r.1, r.2]))
      (afterChallenge I) (Gkr.relIn 3 I.μBus (leaves I) (linesHold I)) err) : False := by
  let o : ∀ i, TheOracle I i := fun _ ↦ q
  refine Typed.sendChecked_no_security S (s, (α, β)) o
    (fun _ hw ↦ hz (countsNonzero_of_prod h α β q hw.2.1))
    (rootsHonest I (((s, (α, β)), o), ())) rfl ()
    ⟨⟨hl, ha⟩, fun t ↦ ?_⟩
  fin_cases t
  · rfl
  · change ∏ x : Fin (2 ^ I.μBus), (pushLeaves I α β q)[x] =
      ∏ x : Fin (2 ^ I.μBus), (pullLeaves I α β q)[x]
    rw [prod_pushLeaves, prod_pullLeaves h, padProduct_of_honest hpad, padProduct_of_honest hpad,
      Multiset.coe_eq_coe.mpr hb]
  · rfl

/-! ### The pad -/

-- The count side padded with `0` has product `0`: the honest roots would fail the check.
#guard (∏ x : Fin (2 ^ busToy.μBus),
  ((blocks busToy 2).stackAt (tables busToy 2 α β honest) busToy.μBus 0)[x]) = e0

/-! ### Completeness -/

/-- **Perfect completeness of the bus phase on the typed framework**, from a stack whose padding
rows are honest: its parts' halves compose. -/
theorem busComplete (I : M3Instance) (h : Bus.Conditions I) :
    Typed.Complete (busPhase I h) (Seam.commitHonest I) (Seam.bus I) :=
  (((Bus.challengeComplete h).append Bus.rootsComplete).append
    (LeanVMTests.Protocol.GrandProduct.gkrComplete 3 I.μBus (Bus.leaves I)
      (Bus.linesHold I))).append
    (Bus.valuesComplete h)

example : Typed.Complete (busPhase busToy conditions) (Seam.commitHonest busToy)
    (Seam.bus busToy) :=
  busComplete busToy conditions

/-- The spine's toy has two push leaves: `μ_bus = 1`. -/
theorem toy_μBus_eq : Toy.toy.μBus = 1 := by
  change Nat.clog 2 Toy.toy.pushLeaves = 1
  rw [show Toy.toy.pushLeaves = 2 ^ 1 by native_decide, Nat.clog_pow _ _ one_lt_two]

/-- The spine's toy meets the side conditions: its flush's slot 0 is the constant `0`. -/
theorem toyConditions : Conditions Toy.toy where
  one_le_d := by native_decide
  pull_fits := by rw [toy_μBus_eq]; native_decide
  count_fits := by rw [toy_μBus_eq]; native_decide
  separator := separator_of_zero fun _ f ↦ by
    obtain ⟨_ | _, hf⟩ := f
    · show (Toy.flush.2)[0] = 0
      simp [Toy.flush]
    · simp at hf

/-- `1` in `E`. -/
def e1 : E := 1

-- The spine's toy has a public line, cell 0 the statement: it holds at the honest statement `1`
-- and fails at the statement `0`.
#guard Toy.toy.PublicLinesHold (1 : K) Toy.honest
#guard ¬ Toy.toy.PublicLinesHold (0 : K) Toy.honest

example : Typed.Complete (busPhase Toy.toy toyConditions) (Seam.commitHonest Toy.toy)
    (Seam.bus Toy.toy) :=
  busComplete Toy.toy toyConditions

end LeanVMTests.Protocol.Bus

/-!
## Bus phase knowledge-soundness tests

* **The challenges' bound rests on the products.** A stack whose only failing clause is the
  balance (`a = [1, 0]`: the push tuple `(0, x + 1)` is pulled as `(1, x + 1)`) has different
  products at the tests' challenge: the state after the challenges is false there, and true only
  at a collision.

* **The separator is load-bearing** (Proposition `prop:pad`). On a table with a padding row, the
  verifier replaces the row's leaf `φ(x)` by `φ(x) + 1 − φ(p)`, which is `1 − π(t − t(p))`: `1` on
  an honest row. The weights `eq(a, ι)` sum to one, so a difference `d` equal in every slot gives
  the leaf `1 − d_0` at every challenge; a constant slot 0, the flush's domain separator
  (`Conditions.separator`), keeps the leaf's constant coefficient `1`. `noSep` has none: one table
  of two rows, one executed, pushing `(X₀, …, X₀)` and pulling `(X₁, …, X₁)`. On `collide`
  (executed row `(0, 1)`, padding row `(1, 1)` against the public `(0, 0)`) the bus is unbalanced
  and only the balance fails, but both sides' padding difference is the all-ones tuple: each side
  has a padding leaf `0`, and the push and pull products are both `0` at every challenge `(a, β)`
  (`noSep_collide_products`). `withSep`, the same instance with a constant slot 0, meets the side
  conditions, its challenges sound at `2^{μ_bus + 2}/|E|`, and on it `collide`'s products differ
  at a challenge.

The refutation of the check `R_c ≠ 0` is in the bus tests (`roots_unchecked_no_security`).
-/

namespace LeanVMTests.Protocol.BusSecurity

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Bus LeanVMTests.Protocol.Bus
  CompPoly CPoly CMlPolynomialEval
open scoped NNReal

/-! ### The challenges' bound rests on the products -/

/-- `a = [1, 0]`: counts nonzero, but unbalanced. -/
def unbalanced : Column 2 := ⟨#v[1, 0, K.ofBits 2, K.ofBits 3]⟩

#guard busToy.CountsNonzero unbalanced
#guard ¬ busToy.Balanced unbalanced
#guard ¬ M3Holds busToy () unbalanced

/-- Its push and pull leaf stacks at the tests' challenge. -/
def pushUnbalanced : CMlPolynomialEval E busToy.μBus := pushLeaves busToy α β unbalanced
def pullUnbalanced : CMlPolynomialEval E busToy.μBus := pullLeaves busToy α β unbalanced

#guard (∏ x : Fin (2 ^ busToy.μBus), pushUnbalanced[x]) ≠
  ∏ x : Fin (2 ^ busToy.μBus), pullUnbalanced[x]

/-! ### The separator is load-bearing (Proposition `prop:pad`) -/

/-- The all-ones tuple. -/
def onesTuple : Vector K 16 := Vector.replicate 16 1

/-- At the protocol's weights the all-ones tuple has the fingerprint `1`: the weights `eq(a, ι)`
sum to one. -/
theorem fingerprint_eqWeights_ones (a : Fin 4 → E) : fingerprint (eqWeights a) onesTuple = 1 := by
  have h := sumCube_lagrangeBasis (Vector.ofFn a)
  simp only [sumCube, Fin.getElem_fin] at h
  simp only [fingerprint, fingerprintWeights, eqWeights, onesTuple, Fin.getElem_fin,
    Vector.getElem_ofFn, Vector.getElem_replicate, Vector.get_eq_getElem, ofK_one, mul_one]
  exact h

/-- A point off the cube, for the protocol's weights `eq(a₀, ·)`. -/
def a₀ : Fin 4 → E := fun i ↦ y ^ (i.val + 1) + 1

/-- A variable has total degree at most two. -/
theorem X_totalDegree (i : Fin 2) : (CMvPolynomial.X i : CMvPolynomial 2 K).totalDegree ≤ 2 := by
  rw [totalDegree_equiv (S := K)]
  simp [CMvPolynomial.fromCMvPolynomial_X]

/-- The pad tests' instance on a list of flushes: the bus tests' table of two columns and two
rows, row 0 executed and row 1 padding, the public padding row `(0, 0)`; no count column or
boundary block. -/
abbrev padInst (fl : List (Side × Vector (CMvPolynomial 2 K) 16))
    (hfl : ∀ f ∈ fl, ∀ k, (f.2.get k).totalDegree ≤ 2) : M3Instance where
  toShape := shape
  Stmt := Unit
  flushes := fun _ ↦ fl
  d := 2
  flushes_degree := fun _ f h k ↦ hfl f h k
  counts := fun _ ↦ []
  rows := fun _ ↦ 1
  rows_le := fun _ ↦ Nat.one_le_two_pow
  padRow := fun _ _ ↦ 0
  boundary := []
  μ := 2
  layout := layout
  nLines := 0
  publicLines := fun _ ↦ #v[]
  derived := fun _ ↦ none
  keccak := none

/-- Every slot `X₀`, pushed: no slot is constant. -/
def pushAll : Side × Vector (CMvPolynomial 2 K) 16 :=
  (.push, Vector.replicate 16 (CMvPolynomial.X 0))

/-- Every slot `X₁`, pulled. -/
def pullAll : Side × Vector (CMvPolynomial 2 K) 16 :=
  (.pull, Vector.replicate 16 (CMvPolynomial.X 1))

/-- `(0, X₀, …, X₀)`, pushed: slot 0 a constant separator. -/
def pushSep : Side × Vector (CMvPolynomial 2 K) 16 :=
  (.push, Vector.ofFn fun k ↦ if k.val = 0 then 0 else CMvPolynomial.X 0)

/-- `(0, X₁, …, X₁)`, pulled. -/
def pullSep : Side × Vector (CMvPolynomial 2 K) 16 :=
  (.pull, Vector.ofFn fun k ↦ if k.val = 0 then 0 else CMvPolynomial.X 1)

/-- The instance with no separator. -/
abbrev noSep : M3Instance := padInst [pushAll, pullAll] fun f hf k ↦ by
  rcases List.mem_pair.mp hf with rfl | rfl <;> simpa [pushAll, pullAll] using X_totalDegree _

/-- The same instance with a constant slot 0. -/
abbrev withSep : M3Instance := padInst [pushSep, pullSep] fun f hf k ↦ by
  rcases List.mem_pair.mp hf with rfl | rfl <;>
    (simp only [pushSep, pullSep, Vector.get_ofFn]; split
     · rw [totalDegree_equiv (S := K)]; simp
     · exact X_totalDegree _)

/-- Executed row `(0, 1)`, padding row `(1, 1)`: column 0 is `[0, 1]`, column 1 `[1, 1]`. -/
def collide : Column 2 := ⟨#v[0, 1, 1, 1]⟩

/-- Executed row `(1, 1)`, padding row `(0, 0)`, the public one. -/
def honestPad : Column 2 := ⟨#v[1, 0, 1, 0]⟩

-- On `noSep`, `collide` fails the balance alone: the executed row pushes `(0, …)` and pulls
-- `(1, …)`.
#guard noSep.CountsNonzero collide ∧ noSep.PublicLinesHold () collide ∧ noSep.aux collide
#guard ¬ noSep.Balanced collide
#guard ¬ M3Holds noSep () collide
-- Its padding row is dishonest: both sides' padding difference with the public row is the all-ones
-- tuple, a padding leaf `1 − π(1, …, 1)`.
#guard ¬ noSep.PaddingHonest collide

/-- `collide`'s padding differences on `noSep`, push and pull: the all-ones tuple. -/
theorem collide_sidePadTuples_push : sidePadTuples noSep collide .push = [onesTuple] := by
  native_decide

theorem collide_sidePadTuples_pull : sidePadTuples noSep collide .pull = [onesTuple] := by
  native_decide

/-- `collide`'s count leaf stack on `noSep` at the protocol's weights. -/
def countNoSep : CMlPolynomialEval E noSep.μBus := Bus.sideLeaves noSep 2 (eqWeights a₀) β collide

-- No count column, so the count product is the pad's `1`.
#guard (∏ x : Fin (2 ^ noSep.μBus), countNoSep[x]) = e1

-- An honest padding row is harmless without the separator too: its padding leaves are `1`.
#guard M3Holds noSep () honestPad ∧ noSep.PaddingHonest honestPad
#guard (∏ x : Fin (2 ^ noSep.μBus), (pushLeaves noSep (eqWeights a₀) β honestPad)[x]) =
  ∏ x : Fin (2 ^ noSep.μBus), (pullLeaves noSep (eqWeights a₀) β honestPad)[x]

/-- `noSep` fails the separator condition: slot 0 of its push flush is `X₀`. -/
theorem noSep_separator_fails : ¬ ∀ j (f : Fin (noSep.flushes j).length)
    (r r' : Fin (noSep.width j) → K),
      ((flushPolys j f)[0]).eval r = ((flushPolys j f)[0]).eval r' := fun h ↦ by
  have h0 := h 0 ⟨0, by decide⟩ (fun _ ↦ 0) (fun _ ↦ 1)
  change (pushAll.2[0]).eval (fun _ ↦ (0 : K)) = (pushAll.2[0]).eval (fun _ ↦ 1) at h0
  simp [pushAll, CMvPolynomial.eval_X] at h0

/-- Two push leaves: `μ_bus = 1`, on both instances. -/
theorem padInst_μBus_eq (fl : List (Side × Vector (CMvPolynomial 2 K) 16))
    (hfl : ∀ f ∈ fl, ∀ k, (f.2.get k).totalDegree ≤ 2)
    (h : (padInst fl hfl).pushLeaves = 2 ^ 1) : (padInst fl hfl).μBus = 1 := by
  change Nat.clog 2 (padInst fl hfl).pushLeaves = 1
  rw [h, Nat.clog_pow _ _ one_lt_two]

theorem noSep_μBus_eq : noSep.μBus = 1 := padInst_μBus_eq _ _ (by native_decide)
theorem withSep_μBus_eq : withSep.μBus = 1 := padInst_μBus_eq _ _ (by native_decide)

/-- `noSep` meets every other side condition, so it fails them at the separator alone. -/
example : 1 ≤ noSep.d ∧ leafCount noSep 1 ≤ 2 ^ noSep.μBus ∧
    leafCount noSep 2 ≤ 2 ^ noSep.μBus := by
  rw [noSep_μBus_eq]
  exact ⟨by native_decide, by native_decide, by decide⟩

theorem noSep_not_conditions : ¬ Conditions noSep := fun h ↦ noSep_separator_fails h.separator

/-- **The planted violation.** At the protocol's weights `eq(a, ·)` each side of `collide` on
`noSep` has the padding leaf `1 − π(1, …, 1) = 0`, so the push and pull products are both `0` at
every challenge `(a, β)`, although the bus is unbalanced: without the separator the challenges
catch nothing. -/
theorem noSep_collide_products (a : Fin 4 → E) (β : E) :
    ∏ x : Fin (2 ^ noSep.μBus), (pushLeaves noSep (eqWeights a) β collide)[x] = 0 ∧
      ∏ x : Fin (2 ^ noSep.μBus), (pullLeaves noSep (eqWeights a) β collide)[x] = 0 := by
  have hpad (s : Side) (hs : sidePadTuples noSep collide s = [onesTuple]) :
      padProduct (eqWeights a) (sidePadTuples noSep collide s) = 0 := by
    simp [hs, padProduct, fingerprint_eqWeights_ones]
  have hfit : (blocks noSep 1).total ≤ 2 ^ noSep.μBus := by
    rw [blocks_total, noSep_μBus_eq]
    native_decide
  rw [prod_pushLeaves, prod_sideLeaves_eq (k := 1) (s := .pull) rfl _ _ _ hfit,
    hpad _ collide_sidePadTuples_push, hpad _ collide_sidePadTuples_pull]
  exact ⟨mul_zero _, mul_zero _⟩

/-- `withSep` meets the side conditions, the separator among them. -/
theorem withSep_conditions : Conditions withSep where
  one_le_d := by native_decide
  pull_fits := by rw [withSep_μBus_eq]; native_decide
  count_fits := by rw [withSep_μBus_eq]; native_decide
  separator := separator_of_zero fun _ f ↦ by
    obtain ⟨_ | _ | _, hf⟩ := f
    · show (pushSep.2)[0] = 0
      simp [pushSep]
    · show (pullSep.2)[0] = 0
      simp [pullSep]
    · simp at hf

/-- So its challenges are sound at the slot's error, `2^{μ_bus + 2}/|E|`. -/
example : Typed.Security (challengeStep withSep) (Seam.commit withSep) (afterChallenge withSep)
    (Typed.drawErrors _ (overE (2 ^ (withSep.μBus + 2)))) :=
  challengeSecurity withSep_conditions

-- On `withSep` the same stack is unbalanced and its padding differences are `(0, 1, …, 1)`, a
-- padding leaf `eq(a, 0)`: the products differ at a challenge.
#guard ¬ withSep.Balanced collide
#guard (sidePadTuples withSep collide .push).map (·.toList) = [0 :: List.replicate 15 1]
#guard (sidePadTuples withSep collide .pull).map (·.toList) = [0 :: List.replicate 15 1]
#guard (∏ x : Fin (2 ^ withSep.μBus), (pushLeaves withSep (eqWeights a₀) β collide)[x]) ≠
  ∏ x : Fin (2 ^ withSep.μBus), (pullLeaves withSep (eqWeights a₀) β collide)[x]

end LeanVMTests.Protocol.BusSecurity
