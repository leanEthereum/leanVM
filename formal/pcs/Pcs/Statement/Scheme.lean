/-
  Pcs.Statement.Scheme

  The stacked polynomial commitment scheme leanVM's verifier opens: the committed stack, its
  claims, the stacks a commitment binds, the opening's completeness, and its round-by-round
  soundness by list decoding.
-/

module

public import Common.Statement.Verifier.RoundByRound
public import Pcs.Statement.Security
public import Pcs.Statement.Prover.Whir
public import CompPoly.Multilinear.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The stacked polynomial commitment scheme

The prover commits one stack: a column `q : Column μ` of `2^μ` values in `K`, the values of a
multilinear on the cube. The verifier's programs (`Pcs/Statement/Whir.lean`) give the
scheme's three phases:

* **commit**, `commitStack μ R`: the stack's root, a level-0 word of `2^(μ − 6 + R)` columns of
  `2^6` words each (`ShapeOK₀`);
* **claims**, `StackClaim`s: a weight function `w` and a value `t`, which hold of a stack when the
  weight's values on the cube, paired with the stack, give the value (`StackClaim.Holds`);
* **opening**, `verifyStackedOpening μ R claims`: at most `maxStackedClaims` claims, batched with
  the powers of one challenge into one WHIR opening.

## The stacks a commitment binds

The leaf stores the lanes of its column in reverse order (`row.reverse`): lane `u` of column `v`
is word `63 − u` of leaf `v` (`laneOf`). Lane `u` of an honest word is the encoding (`enc`, the
novel-basis Reed-Solomon code) of the stack's block `u`: the `2^(μ−6)` consecutive cells at offset
`u · 2^(μ−6)`, so that the stack's coordinates are the message's `μ − 6` low bits and the lane's
six high bits (`blockOf`, Annex B "Optimizations", `f(u, x) = q(x, u)`).

Level 0's fold rounds are analysed at its final degree `2^κ − 1 + 6` (`κ = μ − 6`), so the list
the opening starts on holds lane polynomials of that degree: block `u` of a stack in the low part
(the novel-basis coefficients below `2^κ`) and a free high part, `W_κ·H_u` with
`deg H_u < 6`, `W_κ` the subspace polynomial (`vanishingAt`, Annex B, `thm:rbr`). The claims weigh
only the low part. `Agrees μ R W q S` says that for some high parts `H` the lanes
`enc(block u) + W_κ·H_u` agree with the word `W` on every lane at every column of `S` (`H = 0`:
the stack's encoding). `Candidates μ R A W` are the stacks that agree so with `W` on at least `A`
columns. Candidates are `K`-valued stacks by type, with `K`-polynomial high parts.

## Soundness by list decoding

`StackedOpeningSound` is the opening's knowledge soundness, round by round (`Spec`,
`Common.Statement.Verifier.RoundByRound`): there are a level-0 agreement threshold `thr μ R`, a list
bound `listMax μ R` and an extractor reading the opening's transcript such that

* at most `listMax μ R` stacks are candidates of any word at the threshold, few enough that the
  root's out-of-domain sample (`readOod`, read right after the root, outside the opening) leaves at
  most one (`ood_row`), and that the batching challenge, which shares the ring switch's grind, is
  within `2^-125` (`lambda_row`);
* from the pooled relation (`Pooled`: the root has level 0's shape and every bad candidate at the
  threshold violates one of the claims), every group of challenges of the opening escapes within
  `εmsg = 2^-125` after its grind, with lead `(J − 1)·L/|E|` for `J` claims (`eBatchOf`), and
  wherever the opening accepts in doom, the extractor returns a candidate at the threshold that is
  not bad (`ExtractsGood`).

The extractor sees the history `h₀` before the opening and the opening's own transcript `l`, the
local history the specification walks (the contract is stated for each start history `h₀`).

## Completeness

`StackedOpeningComplete`: for admissible sizes, a stack `q` and at most `maxStackedClaims` claims
with multilinear weights (`IsMultilinearFn`) that hold of `q`, the honest prover
(`honestStackedProver`: the statement prover's word `stackWordFast`, then `openingByWeights`,
`Pcs/Statement/Prover/Whir.lean`) makes `commitStack μ R` followed by
`verifyStackedOpening μ R claims` accept in the interactive run (`VerifierProgram.interact`,
`Common.Statement.Verifier.RoundByRound`) for every choice of the challenges; and the honest opening makes
`verifyStackedOpening μ R claims` accept after any history whose only commitment is the honest root
(`honestRoot`), which is how the opening follows a polynomial IOP's phases (the compiler of
`snark`, `Snark/Statement/Compiler/Iop.lean`, of which the scheme is an instance).

## Knowledge soundness as a game

The round-by-round contract is what the PIOP's proof composes. Its consequence for the scheme
alone, a knowledge-soundness game in which an adversary outputs sizes, evaluation claims and a
proof of the compiled `commitStack >>= verifyStackedOpening`, and an extractor reading the oracles'
answers and the proof returns a stack, is stated and proved proof-side, in the two-oracle
random-oracle model the end-to-end proof passes through (`Snark/PcsBridge/Game/Statement.lean`,
`Snark/PcsBridge/Game/Sound.lean`); no random-permutation form of it is stated.
-/

@[expose] public section

/-! ## The committed stack -/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly

/-- A column of height `2^n`: the values of a `K`-multilinear on the cube, low bit first. A
structure rather than an abbreviation so that its oracle interface (`Snark.Piop.Field`) does not
overlap ArkLib's position-query interface on `Vector`. -/
structure Column (n : ℕ) where
  /-- The value table, CompPoly's hypercube representation. -/
  values : CMlPolynomialEval K n

end LeanVM.Protocol

/-! ## The encoding -/

namespace LeanVM.Protocol.Whir

open LeanVM.Parameters Polynomial

/-- `⟨u⟩ = Σ_i u_i 2^i`, the integer whose bits are `u`, bit `0` first. -/
def bitsToNat {κ : ℕ} (u : Fin κ → Bool) : ℕ := ∑ i, (u i).toNat * 2 ^ (i : ℕ)

/-- `e_c = x^c`, the word with the single bit `c`. -/
def basisVec (c : ℕ) : K := K.ofBits (2 ^ c)

/-- `W_i(a)`, computed from the product `W_i(X) = ∏_{u ∈ U_i} (X + u)` over the words
`v < 2^i`. -/
def vanishingAt (i : ℕ) (a : K) : K := ∏ v ∈ Finset.range (2 ^ i), (a + K.ofBits v)

/-- `Ŵ_i(a) = W_i(a) / W_i(e_i)`, computed from the product. -/
def normVanishingAt (i : ℕ) (a : K) : K := vanishingAt i a * (vanishingAt i (basisVec i))⁻¹

/-- `X_j(a)`, computed from the products `X_j = ∏_i Ŵ_i^{j_i}` over the 64 bits a word can
have. -/
def novelAt (j : ℕ) (a : K) : K :=
  ∏ i ∈ Finset.range 64, if j.testBit i then normVanishingAt i a else 1

/-- `Enc_{κ,R}(g) = (Σ_u g(u)·X_⟨u⟩(x_v))_{v < 2^(κ+R)}`. -/
def enc (κ R : ℕ) : ((Fin κ → Bool) → E) →ₗ[E] (Fin (2 ^ (κ + R)) → E) where
  toFun g v := ∑ u, g u * ofK (novelAt (bitsToNat u) (K.ofBits v))
  map_add' g h := by
    funext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c g := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

end LeanVM.Protocol.Whir

/-! ## Claims -/

namespace LeanVM.Protocol

open LeanVM.Parameters

/-- `Φ` is affine in each coordinate on lists of length `n`. -/
def IsMultiaffine (n : ℕ) (Φ : List E → E) : Prop :=
  ∀ l : List E, l.length = n → ∀ k < n, ∀ X : E,
    Φ (l.set k X) = (1 - X) * Φ (l.set k 0) + X * Φ (l.set k 1)

end LeanVM.Protocol

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.Whir
  Polynomial

/-- The cube point of index `x` on `μ` coordinates, bit `0` first, with coordinates `0`/`1`
in `E`. -/
def boolPoint (μ x : ℕ) : List E :=
  (List.range μ).map fun i ↦ if x.testBit i then 1 else 0

/-- The meaning of a stack claim: the weight's values on the cube, paired with the stack, give
the value. -/
def StackClaim.Holds (μ : ℕ) (c : StackClaim) (q : Column μ) : Prop :=
  ∑ x : Fin (2 ^ μ), c.1 (boolPoint μ x) * ofK (q.values.getD x 0) = c.2

/-- A weight function is the multilinear extension of its values on the cube: at every point of
`μ` coordinates it is `Σ_x w(x) · eq(x, point)`. -/
def IsMultilinearFn (μ : ℕ) (w : List E → E) : Prop :=
  ∀ point : List E, point.length = μ →
    w point = ∑ x : Fin (2 ^ μ), w (boolPoint μ x) * eqEval (boolPoint μ x) point

/-! ## The candidates of a commitment -/

/-- The number of lanes of the level-0 commitment: `2^6`. -/
abbrev laneBits : ℕ := 6

/-- Lane `u` of column `v` of a committed level-0 word, as an element of `E`: word `63 − u` of the
leaf (the leaf stores the lanes reversed; a missing word reads `0`). -/
def laneOf (W : Word) (u : Fin (2 ^ laneBits)) (v : ℕ) : E :=
  ofK ((W v).reverse.getD u 0)

/-- Block `u` of the stack: cell `x + 2^(μ−6)·u`, the message the lane `u` encodes, indexed by the
`μ − 6` low bits `x` (bit `0` first). -/
def blockOf {μ : ℕ} (q : Column μ) (u : Fin (2 ^ laneBits)) :
    (Fin (μ - laneBits) → Bool) → E :=
  fun x ↦ ofK (q.values.getD (bitsToNat x + 2 ^ (μ - laneBits) * u) 0)

/-- Lane `u` at column `v` of the level-0 polynomial with low part block `u` of `q` and high part
`W_κ·H`: `enc(block u)(x_v) + W_κ(x_v)·H(x_v)`, `κ = μ − 6`. -/
def laneValue (μ R : ℕ) (q : Column μ) (H : K[X]) (u : Fin (2 ^ laneBits))
    (v : Fin (2 ^ (μ - laneBits + R))) : E :=
  enc (μ - laneBits) R (blockOf q u) v +
    ofK (vanishingAt (μ - laneBits) (K.ofBits v) * H.eval (K.ofBits v))

/-- For some high parts `H_u` of degree below `6`, the lanes `enc(block u) + W_κ·H_u` of the stack
`q` agree with the word `W` at every lane of every column of `S`. -/
def Agrees (μ R : ℕ) (W : Word) (q : Column μ) (S : Finset (Fin (2 ^ (μ - laneBits + R)))) :
    Prop :=
  ∃ H : Fin (2 ^ laneBits) → K[X], (∀ u, (H u).degree < laneBits) ∧
    ∀ v ∈ S, ∀ u, laneOf W u v = laneValue μ R q (H u) u v

/-- The **candidates** of a committed word: the stacks that agree with it, for some high parts,
on at least `A` columns. -/
def Candidates (μ R A : ℕ) (W : Word) : Set (Column μ) :=
  {q | ∃ S, A ≤ S.card ∧ Agrees μ R W q S}

end LeanVM.Protocol.EndToEnd

/-! ## The root -/

namespace LeanVM.Protocol.Whir.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd

/-- The level-0 commitment is the history's only one: `2^(μ−6+R)` leaves of `2^6` words. -/
def ShapeOK₀ (μ R : ℕ) (cs : List (ℕ × ℕ × Word)) : Prop :=
  cs.length = 1 ∧ ∃ W, cs[0]? = some (μ - laneBits + R, 2 ^ laneBits, W) ∧
    WellShaped (2 ^ laneBits) W

end LeanVM.Protocol.Whir.Sound

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Protocol.Compile

/-- The first word of a list of commitments. -/
def firstWordC (cs : List (ℕ × ℕ × Word)) : Option Word := cs.head?.map (·.2.2)

end LeanVM.Protocol.EndToEnd.Front

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters

/-- The batching challenge's error, `(J − 1)·L/|E|`. -/
noncomputable def eBatchOf (J L : ℕ) : ENNReal := (((J - 1) * L : ℕ) : ENNReal) / Fintype.card E

end LeanVM.Protocol.EndToEnd.Sound

/-! ## Soundness of the opening -/

namespace LeanVM.Protocol.Pcs

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Sound (ShapeOK₀)
open LeanVM.Protocol.EndToEnd.Front (firstWordC)
open LeanVM.Protocol.EndToEnd.Sound (eBatchOf)

/-- An **opening extractor**: from the stack's variable count `μ`, the rate `R`, the claims, the
history `h₀` before the opening and the opening's transcript `l` (the local history of its run
after `h₀`), a stack, or nothing. -/
abbrev OpeningExtractor : Type :=
  (μ R : ℕ) → List StackClaim → List Ev → List Ev → Option (Column μ)

/-- **The pooled relation** the opening starts from, relative to the bad stacks `Bad`: the
commitments are the stack's root alone, of level 0's shape, and every bad candidate of its word at
the threshold `A` violates one of the claims. -/
def Pooled (μ R A : ℕ) (claims : List StackClaim) (Bad : Column μ → Prop)
    (cs : List (ℕ × ℕ × Word)) : Prop :=
  ShapeOK₀ μ R cs ∧ ∀ W, firstWordC cs = some W →
    ∀ q ∈ Candidates μ R A W, Bad q → ∃ c ∈ claims, ¬ StackClaim.Holds μ c q

/-- **The extractor finds a good stack** on the history `h`: `h` is `h₀` followed by the opening's
transcript `l`, and `ext` reads from them a candidate of the root's word at the threshold `A` that
is not bad. -/
def ExtractsGood (ext : OpeningExtractor) (μ R A : ℕ) (claims : List StackClaim)
    (Bad : Column μ → Prop) (h₀ h : List Ev) : Prop :=
  ∃ l, h = h₀ ++ l ∧ ∃ W, firstWordC (commits h) = some W ∧
    ∃ q, ext μ R claims h₀ l = some q ∧ q ∈ Candidates μ R A W ∧ ¬ Bad q

/-- **The stacked opening is sound by list decoding**, at the level-0 agreement threshold
`thr μ R`, with the list bound `listMax μ R` and the extractor `ext`: the commitment
(`commitStack μ R`) binds the prover to the candidates of its word at the threshold, at most
`listMax μ R` of them, and the opening (`verifyStackedOpening μ R claims`) of at most
`maxStackedClaims` claims (`StackClaim`) is round-by-round knowledge sound for them. -/
structure StackedOpeningSoundWith (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor) : Prop where
  /-- Finitely many stacks are candidates of a word at the threshold. -/
  candidates_finite : ∀ {μ R : ℕ} (W : Word), Whir.Admissible μ R →
    (Candidates μ R (thr μ R) W).Finite
  /-- **The list bound**: at most `listMax μ R` stacks are candidates of a word at the
  threshold. -/
  card_candidates_le : ∀ {μ R : ℕ} (W : Word), Whir.Admissible μ R →
    (Candidates μ R (thr μ R) W).ncard ≤ listMax μ R
  /-- **The OOD row**: the root's out-of-domain sample (`readOod`, outside the opening) separates
  the list except with probability `C(L, 2)·μ/|E|`, within `2^-125` after its grind:
  `C(L, 2)·μ ≤ 2^(g + 3)`, `g = Whir.oodGrindingBits`. -/
  ood_row : ∀ {μ R : ℕ}, Whir.Admissible μ R →
    (listMax μ R).choose 2 * μ ≤ 2 ^ (Whir.oodGrindingBits + 3)
  /-- **The batching row**: the batching challenge, one group with the ring switch's map
  (`2/|E|`) under its grind, is within `2^-125`: `(maxStackedClaims + 1)·L ≤ 2^(g + 3)`,
  `g = Whir.batchGrindingBits`. -/
  lambda_row : ∀ {μ R : ℕ}, Whir.Admissible μ R →
    (maxStackedClaims + 1) * listMax μ R ≤ 2 ^ (Whir.batchGrindingBits + 3)
  /-- **The opening**, run after any history `h₀`, for multiaffine weights and any bad stacks
  `Bad`: from the pooled relation, every group of challenges escapes doom within `εmsg` after
  its grind, the batching challenge with lead `(J − 1)·L/|E|`, and wherever the opening accepts
  in doom the extractor, reading `h₀` and the opening's transcript, returns a candidate at the
  threshold that is not bad. -/
  opening : ∀ {μ R : ℕ}, Whir.Admissible μ R → ∀ (claims : List StackClaim),
    claims.length ≤ maxStackedClaims → (∀ c ∈ claims, IsMultiaffine μ c.1) →
    ∀ (Bad : Column μ → Prop) (h₀ : List Ev),
    Nonempty (Spec (verifyStackedOpening μ R claims)
      (fun h ↦ h = h₀ ∧ Pooled μ R (thr μ R) claims Bad (commits h))
      (fun _ h ↦ ExtractsGood ext μ R (thr μ R) claims Bad h₀ h) εmsg
      (eBatchOf claims.length (listMax μ R)) 0)

/-- **The stacked opening is sound**: some level-0 threshold, list bound and extractor satisfy
`StackedOpeningSoundWith`. -/
def StackedOpeningSound : Prop :=
  ∃ (thr listMax : ℕ → ℕ → ℕ) (ext : OpeningExtractor), StackedOpeningSoundWith thr listMax ext

/-! ## Completeness -/

open LeanVM.Prover (Script stackWordFast openingByWeights)

/-- **The honest prover of the scheme** on the stack `q`: commit the stack's level-0 word
(`stackWordFast`, the statement prover's), then open the claims (`openingByWeights`). -/
def honestStackedProver (μ R : ℕ) (q : Column μ) (claims : List StackClaim) : Script Unit := do
  Script.commitS (stackWordFast μ R q.values.toArray)
  openingByWeights μ R q.values.toArray claims

/-- **The honest root** of the stack `q`, as `commits` lists it: level 0's shape, `2^(μ−6+R)`
leaves of `2^6` words, and the word `stackWordFast`. -/
def honestRoot (μ R : ℕ) (q : Column μ) : ℕ × ℕ × Word :=
  (μ - laneBits + R, 2 ^ laneBits, stackWordFast μ R q.values.toArray)

/-- **The stacked opening is complete**: for admissible sizes `μ R`, a stack `q` and at most
`maxStackedClaims` claims with multilinear weights that all hold of `q`, whatever the challenges,
the honest prover makes the commitment (`commitStack μ R`) followed by the opening
(`verifyStackedOpening μ R claims`) accept in the interactive run, every committed word well
shaped; and the honest opening (`openingByWeights`) makes the opening accept after any history
whose only commitment is the honest root (`honestRoot`), so that the opening can follow other
phases. -/
def StackedOpeningComplete : Prop :=
  ∀ {μ R : ℕ}, Whir.Admissible μ R → ∀ (q : Column μ) (claims : List StackClaim),
    claims.length ≤ maxStackedClaims → (∀ c ∈ claims, StackClaim.Holds μ c q) →
    (∀ c ∈ claims, IsMultilinearFn μ c.1) → ∀ chal : List Ev → E,
    (commitStack μ R >>= fun _ ↦ verifyStackedOpening μ R claims).interact chal
      (honestStackedProver μ R q claims) [] = some () ∧
    ∀ h : List Ev, commits h = [honestRoot μ R q] →
      (verifyStackedOpening μ R claims).interact chal
        (openingByWeights μ R q.values.toArray claims) h = some ()

end LeanVM.Protocol.Pcs

end
