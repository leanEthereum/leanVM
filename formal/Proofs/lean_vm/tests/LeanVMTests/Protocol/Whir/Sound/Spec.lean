import LeanVM.Prover.Fast.Verifier
import LeanVM.Protocol.Verifier.WhirTarget
import LeanVM.Protocol.Whir.Sound.Spec
import LeanVM.Protocol.Whir.Complete.OpeningProof
import LeanVM.Protocol.WithHash
import LeanVM.Protocol.Whir.Params.Iface

-- The library code the `#guard`s run, compiled with the copies.
fast_copy_modules LeanVM.Protocol.Whir.Complete.Tables

/-!
# Tests: WHIR soundness, completeness and parameters

The parts, in order:

* WHIR soundness controls
* Completeness of the WHIR opening: tests
* Deployed WHIR parameter controls
-/

/-!
## WHIR soundness controls

* **Inhabitant.** `smallCode` is a `LevelCode` (`κ = 1`, `R = 1`, one fold, threshold `3`), whose
  rounds' list is defined (`n·d < A²`).
* **Lane order.** `dot(row, eq_kernel([a, b]))` is the fold with `a` on the low lane bit
  (`dot_eqKernel`); folding with the challenges swapped gives a different value, so the order of
  `foldsN` is load-bearing.
* **Round polynomial.** The coefficient `c₁ = σ + c₂` that `sumcheck_round_poly` derives gives
  `q(0) + q(1) = σ` (`quadOK_roundPoly`); deriving `c₁ = σ + c₀` instead does not.
* **Level-0 lanes.** `lanesOf` reads a level-0 leaf lane `0` first, the lanes past it zero;
  reading it reversed gives a different enforced value, so the order is load-bearing.
* **Chunks.** `sample_queries`' shifted chunks are the base-`2^depth` digits
  (`chunk_eq_shiftRight`).
* **Distinct powers.** The glued claim uses the powers `1, λ, λ², λ³, …`; with a repeated power
  (the out-of-domain claim and the first query both with `λ`) a nonzero discrepancy vector
  `(0, 1, −1)` gives a batched discrepancy that vanishes at every `λ`, so the distinct powers of
  `card_lambda_bad_le` are load-bearing.
-/

namespace LeanVMTests.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound ReedSolomon.HiddenDerivative

/-! ### A concrete level code -/

/-- A level code: `κ = 1`, `R = 1`, one fold, threshold `3`. -/
def smallCode : LevelCode := ⟨1, 1, 1, 3, by norm_num, le_rfl⟩

example : smallCode.n = 4 := rfl
example : smallCode.A = 3 := rfl
example : smallCode.n * smallCode.deg < smallCode.A * smallCode.A := by decide

/-! ### Lane order -/

private def a₀ : E := E.ofLimbs (K.ofBits 3) (K.ofBits 5) (K.ofBits 1)
private def b₀ : E := E.ofLimbs (K.ofBits 7) (K.ofBits 2) (K.ofBits 2)
private def row₀ : List E :=
  [E.ofLimbs (K.ofBits 1) 0 (K.ofBits 3), E.ofLimbs (K.ofBits 9) (K.ofBits 4) (K.ofBits 4),
    E.ofLimbs (K.ofBits 6) (K.ofBits 1) (K.ofBits 5),
    E.ofLimbs (K.ofBits 12) (K.ofBits 8) (K.ofBits 6)]

/-- The row folded low bit first, written out: `(1+a)(1+b) r₀ + a(1+b) r₁ + (1+a) b r₂ +
a b r₃` (characteristic two). -/
private def folded (a b : E) (r : List E) : E :=
  (1 + a) * (1 + b) * r.getD 0 0 + a * (1 + b) * r.getD 1 0 + (1 + a) * b * r.getD 2 0 +
    a * b * r.getD 3 0

#guard dot row₀ (eqKernel [a₀, b₀]) == folded a₀ b₀ row₀
#guard dot row₀ (eqKernel [a₀, b₀]) != folded b₀ a₀ row₀

example : dot row₀ (eqKernel [a₀, b₀]) =
    foldsN [a₀, b₀] (fun j (_ : Unit) ↦ row₀.getD j 0) 0 () :=
  dot_eqKernel row₀ [a₀, b₀] rfl

/-! ### The round polynomial -/

private def σ₀ : E := E.ofLimbs (K.ofBits 11) (K.ofBits 13) (K.ofBits 7)
private def c₀ : E := E.ofLimbs (K.ofBits 19) (K.ofBits 23) (K.ofBits 8)
private def c₂ : E := E.ofLimbs (K.ofBits 29) (K.ofBits 31) (K.ofBits 9)

#guard polyEval [c₀, σ₀ + sumE [c₂], c₂] 0 + polyEval [c₀, σ₀ + sumE [c₂], c₂] 1 == σ₀
#guard polyEval [c₀, σ₀ + c₀, c₂] 0 + polyEval [c₀, σ₀ + c₀, c₂] 1 != σ₀

example : QuadOK [c₀, σ₀ + sumE [c₂], c₂] σ₀ := quadOK_roundPoly σ₀ c₀ c₂

/-! ### Level-0 lanes -/

private def leaf : List K := [K.ofBits 2, K.ofBits 3, K.ofBits 5, K.ofBits 7]

#guard dot (lanesOf 0 2 leaf) (eqKernel [a₀, b₀]) != dot (leaf.reverse.map ofK) (eqKernel [a₀, b₀])
#guard lanesOf 0 2 leaf == leaf.map ofK
#guard lanesOf 0 3 leaf == leaf.map ofK ++ List.replicate 4 0

/-! ### Query chunks -/

#guard chunk 3 1 0b101110 == 5
#guard (0b101110 >>> (1 * 3)) % 2 ^ 3 == chunk 3 1 0b101110
#guard (List.range 4).all fun k ↦ (0xdeadbeef >>> (k * 8)) % 2 ^ 8 == chunk 8 k 0xdeadbeef

/-! ### Distinct powers -/

private def lams : List E :=
  [E.ofLimbs (K.ofBits 2) 0 (K.ofBits 10), E.ofLimbs (K.ofBits 3) (K.ofBits 1) (K.ofBits 11),
    E.ofLimbs 0 (K.ofBits 5) (K.ofBits 12), E.ofLimbs (K.ofBits 9) (K.ofBits 9) (K.ofBits 13)]

-- Repeated power: the discrepancy `(0, 1, −1)` batched with `(1, λ, λ)` vanishes everywhere.
#guard lams.all fun lam ↦ 0 + lam * 1 + lam * (0 - 1) == (0 : E)
-- Distinct powers `(1, λ, λ²)`: the same discrepancy batches to `λ − λ²`, nonzero at these `λ`.
#guard lams.all fun lam ↦ 0 + lam * 1 + lam * lam * (0 - 1) != (0 : E)

/-! ### Statement shapes -/

noncomputable example {μ R : ℕ} {codes : ℕ → LevelCode} {εmax : ENNReal} {t : E} {w : List E → E}
    {level : Whir.Level} {rest : List Whir.Level}
    (hc : Whir.ladder μ R = some (level :: rest))
    (hℓ : level.fold = LeanVM.Protocol.EndToEnd.laneBits)
    (hμ : LeanVM.Protocol.EndToEnd.laneBits ≤ μ)
    (hκ₀ : (codes 0).κ = μ - LeanVM.Protocol.EndToEnd.laneBits) (hR₀ : (codes 0).R = R)
    (hthr : (codes 0).deg < (codes 0).A) (hw : IsMultiaffine μ w)
    (B : ∀ j, RoundBounds (codes j) εmax) (hA : LadderOK codes εmax 0 (level :: rest))
    (Bad : LeanVM.Protocol.Column μ → Prop) :
    Spec (verifyWhirG μ R t w) (fun h ↦ WhirPre μ R (codes 0) w t Bad (commits h))
      (fun tr h ↦ traceGood codes 0 (lvl0Pred μ Bad) tr (commits h)) εmax 0 0 :=
  whirSpec hc hℓ hμ hκ₀ hR₀ hthr hw B hA Bad

end LeanVMTests.Protocol.Whir.Sound

/-!
## Completeness of the WHIR opening: tests

* **Statement locks** of `runFrom_verifyStackedOpening` and `openingComplete`: a change of a
  hypothesis or of the conclusion fails here.
* **The honest round polynomials** (`#guard`, compiled): the sumcheck identity
  `polyEval_roundQuad` on small tables (and its failure on a wrong claim), the derived linear
  coefficient, linearity in the weight table; the equality kernel, the partial fold and the
  multilinear extension against their sums.
-/

namespace LeanVMTests.Protocol.Whir.Complete.Opening

open LeanVM.Prover (Script)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
  LeanVM.Protocol.Compile LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete

/-! ### Statement locks -/

example : OpeningComplete → ∀ {μ R lanes : ℕ}, Whir.Admissible μ R → lanes ≤ 2 ^ laneBits →
    ∀ (q : Column μ), (∀ x, lanes * 2 ^ (μ - laneBits) ≤ x → q.values.getD x 0 = 0) →
    ∀ (claims : List StackClaim), claims.length ≤ maxStackedClaims →
    (∀ c ∈ claims, StackClaim.Holds μ c q) → (∀ c ∈ claims, IsMultilinearFn μ c.1) →
    ∀ (h : List Ev), commits h = [stackCommit μ R lanes q] → ∀ (S : Strategy),
    (∀ e, S.msg (h ++ e) = (honestOpening μ R q claims).msgAt e ∧
      S.word (h ++ e) = (honestOpening μ R q claims).wordAt e) →
    ∀ (chal : List Ev → E),
      S.runFrom chal (verifyStackedOpening μ R claims) h = some () ∧
        S.ShapedFrom chal (verifyStackedOpening μ R claims) h :=
  @runFrom_verifyStackedOpening

example : OpeningComplete := openingComplete

/-- info: 'LeanVM.Protocol.Whir.Complete.openingComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms openingComplete

/-- The stack's commitment is opened at level `0` with the shape `commitStack` announces. -/
example : stackCommit 15 1 5 ⟨Vector.replicate _ 0⟩ = (10, 5, stackWord 15 1 5 ⟨Vector.replicate _ 0⟩) :=
  rfl

/-! ### The honest round polynomials -/

/-- A field element from three words, one a limb. -/
def eK (a b c : ℕ) : E := E.ofLimbs (K.ofBits a) (K.ofBits b) (K.ofBits c)

/-- A pseudo-random table of `n` entries. -/
def tbl (seed n : ℕ) : List E :=
  (List.range n).map fun i ↦ eK (i * 0x9E3779B97F4A7C15 + seed) (i * i + 3 * seed) (seed + 7 * i)

-- The sumcheck round: the polynomial built from the two scalars sent and the claim `Σ W·g` is,
-- at `c`, the sum of the folded product.
#guard (List.range 4).all fun k ↦
  let W := tbl 1 (2 ^ (k + 1))
  let g := tbl 2 (2 ^ (k + 1))
  let c := eK 5 6 7
  decide (polyEval (roundQuad (dot W g) W g) c = dot (foldPairs c W) (foldPairs c g))

-- Negative: with a claim off by one the identity fails (the claim is load-bearing).
#guard
  let W := tbl 1 8
  let g := tbl 2 8
  let c := eK 5 6 7
  polyEval (roundQuad (dot W g + 1) W g) c ≠ dot (foldPairs c W) (foldPairs c g)

-- `h(0) + h(1)` is the claim: the linear coefficient the verifier derives is the honest one.
#guard
  let W := tbl 3 16
  let g := tbl 4 16
  let h := roundQuad (dot W g) W g
  polyEval h 0 + polyEval h 1 = dot W g

-- The round polynomial is linear in the weight table (gluing).
#guard
  let W := tbl 1 8
  let T := tbl 9 8
  let g := tbl 2 8
  let s := eK 11 0 1
  roundC0 (axpy s W T) g = roundC0 W g + s * roundC0 T g ∧
    roundC2 (axpy s W T) g = roundC2 W g + s * roundC2 T g

-- The equality kernel is `eq(j, p)` entrywise, and pairing with it is the multilinear extension.
#guard
  let p := [eK 1 2 3, eK 4 5 6, eK 7 8 9]
  let t := tbl 6 8
  (List.range 8).all (fun j ↦ decide ((eqKernel p).getD j 0 = eqEval (boolPoint 3 j) p)) &&
    decide (dot t (eqKernel p) = multilinearEval t p)

-- Partial folding: fixing the first two of four coordinates.
#guard
  let t := tbl 8 16
  let r := [eK 2 3 5, eK 7 11 13]
  (List.range 4).all fun x ↦
    decide ((foldAll t r).getD x 0 =
      ((List.range 4).map fun j ↦ eqEval (boolPoint 2 j) r * t.getD (j + 4 * x) 0).sum)

end LeanVMTests.Protocol.Whir.Complete.Opening

/-!
## Deployed WHIR parameter controls

* **Level 0.** The largest list bound is `3895`, at `(20, 1)`; the threshold at `(16, 1)` is
  `A₀ = 1449`.
* **Queries.** Level 0 of `(16, 1)` passes its checks, and with one query fewer, as at `(32, 4)`,
  its query row fails: the Rust's query counts are the smallest that pass.
* **Use.** `openingIface` fills the soundness assembly's interface.
-/

namespace LeanVMTests.Protocol.Whir.Params

open LeanVM.Parameters LeanVM.Protocol.Whir.Params

#guard listMax₀ 20 1 = 3895
#guard (List.range 17).all fun i ↦ (List.range 4).all fun r ↦ listMax₀ (16 + i) (r + 1) ≤ 3895
#guard thr0Of 16 1 = 1449

/-- Level 0's checks with one query fewer. -/
def dropOne (μ R : ℕ) : Bool :=
  match Whir.ladder μ R, certsOf μ R with
  | some (cfg :: _), c :: _ => levelChecks μ c { cfg with queries := cfg.queries - 1 }
  | _, _ => true

#guard !dropOne 16 1
#guard !dropOne 32 4

#guard match Whir.ladder 16 1, certsOf 16 1 with
  | some (cfg :: _), c :: _ => levelChecks 16 c cfg
  | _, _ => false

noncomputable example : LeanVM.Protocol.EndToEnd.Sound.OpeningIface := openingIface

end LeanVMTests.Protocol.Whir.Params
