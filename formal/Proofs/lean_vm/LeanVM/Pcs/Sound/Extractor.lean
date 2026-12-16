module

public import Security.LeanPcsSoundness
public import LeanVM.Protocol.Extraction.Defs
public import LeanVM.Protocol.Compile.Rom.Extract
public import LeanVM.Pcs.Ladder
public import Common.FieldLaws

/-!
# leanPCS's commit-time extractor

The straight-line extractor of `LeanPcs.Extraction` (`Security/LeanPcsSoundness.lean`),
`pcsExtractor`, and its correctness given the static condition, `extract_of_static`.

## The extractor

From the queries asked before the commitment (`Rpm.Log`):

1. the Keccak-256 evaluations they hold (`commitEvals`, through leanVM's
   `keccakEvaluationsOfTranscript`);
2. the word level `0` commits to under the root (`committedWordC`, the Merkle tree inverted top
   down): `2^(d_0 + ν_0)` leaves of `2^(ℓ_0)` words, word `u` of leaf `x` the value at `x` of lane
   `u`;
3. the list (`list0`): the main cells (`mainCells`) of the tuples of `2^(ℓ_0)` lanes of `laneLen`
   cells over `E` whose lane polynomials (`lanePoly`: the cells in the coefficient order of
   `toCoefficientOrder`, in the novel basis) agree with the word on at least `A` leaves
   (`agreement`), `A` a parameter of the shape;
4. the out-of-domain points as far as the log answers them (`partialPoint`): a coordinate is
   known if its Keccak-256 input (`oodInput`) has an evaluation;
5. the survivors (`survivors`): the members whose multilinear extension, with the known
   coordinates of each point substituted, is constantly that point's value (`FitsOn`); with every
   coordinate known, this is the value at the point;
6. the words of the one survivor, if there is exactly one (`wordsOf`).

## The events

On the random oracles' ordered log (`Compile.Rom.Log`) of the extraction experiment, `k` the
length of its prefix at the commitment:

* `TreeSafe`: no fresh hash answer equals an earlier answer, a child digest of an earlier 64-byte
  input or the root inside an earlier out-of-domain input. The engine's `Fail` implies it when its
  offsets hold `13` (`treeSafe_of_not_fail`).
* `RootHit` (iii): a hash answer after the commitment is the committed root.
* `OodColl` (iv): a fresh answer to a coordinate of an out-of-domain point of some root makes two
  distinct members of the list of the word under that root, at that time, agree on every
  completion of the coordinates known.
* `NonConstFit` (v): a fresh answer after the commitment to a coordinate of one of the committed
  points makes a member of the committed list fit that point's value on every completion of the
  coordinates known, which it did not before.

`extract_of_static`: outside these events, if some member of the list of the final word
satisfies the claim and both out-of-domain claims (`Static`), the extractor returns words of
which the claim holds.
-/

@[expose] public section

set_option warningAsError false -- TODO(WP-X): remove

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Extraction

/-! ## The commit log's evaluations -/

/-- The permutation queries of a log with their answers, oldest first, its coins left out. -/
def commitQueries (log : Rpm.Log) : List (Common.PermutationQuery KeccakState × KeccakState) :=
  log.filterMap fun
    | ⟨.coin _, _⟩ => none
    | ⟨.permutation (.forward x), y⟩ => some (.forward x, y)
    | ⟨.permutation (.inverse y), x⟩ => some (.inverse y, x)

/-- **The Keccak-256 evaluations of a log**: the byte strings whose whole sponge path the log
holds as a chain of forward queries, with their digests (`keccakEvaluationsOfTranscript`). -/
def commitEvals (log : Rpm.Log) : List (Bytes × Digest256) :=
  keccakEvaluationsOfTranscript (commitQueries log)

/-- Level `0` of a shape: the first of its levels, `none` for an invalid shape. -/
def levelZero (shape : Shape) : Option Level :=
  (ladder shape.n shape.logInvRate).bind List.head?

/-! ## The list of level `0` -/

/-- A tuple of the `2^(ℓ_0)` lanes of a level, each of `laneLen` cells over `E` in the weight
order `[f_u | r_u | s_u | v_u]`. -/
abbrev LaneTuple (level : Level) : Type := Fin (2 ^ level.fold) → Fin level.laneLen → E

/-- **The lane polynomial at leaf `x`**: the lane's cells, in the coefficient order, as the
coefficients of a polynomial in the novel basis, at the domain point `K.ofBits x`. -/
def lanePoly (level : Level) (lane : Fin level.laneLen → E) (x : ℕ) : E :=
  novelEval (toCoefficientOrder level (List.ofFn lane)) (subspaceAtLeaf level x)

/-- Every lane polynomial of the tuple takes at leaf `x` the value the word has there: word `u`
of leaf `x` for lane `u`. -/
def AgreesAt (level : Level) (word : ℕ → List K) (U : LaneTuple level) (x : ℕ) : Prop :=
  ∀ u : Fin (2 ^ level.fold), lanePoly level (U u) x = ofK ((word x).getD u 0)

open Classical in
/-- The number of leaves at which the tuple agrees with the word. -/
noncomputable def agreement (level : Level) (word : ℕ → List K) (U : LaneTuple level) : ℕ :=
  ((Finset.range (2 ^ level.logDomain)).filter (AgreesAt level word U)).card

/-- **The main cells of a tuple**, as words of the message: word `t` is cell `t / 2^(ℓ_0)` of lane
`t mod 2^(ℓ_0)` (`Level.messageIndex`), for `t < 2^(d_0 + ℓ_0)`. -/
def mainCells (level : Level) (U : LaneTuple level) : List E :=
  (List.range (2 ^ (level.mainVars + level.fold))).map fun t ↦
    (List.ofFn (U ⟨t % 2 ^ level.fold, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)).getD
      (t / 2 ^ level.fold) 0

open Classical in
/-- **The list of a word**: the main cells of the tuples that agree with it on at least `A`
leaves. -/
noncomputable def list0 (level : Level) (A : ℕ) (word : ℕ → List K) : Finset (List E) :=
  (Finset.univ.filter fun U : LaneTuple level ↦ A ≤ agreement level word U).image
    (mainCells level)

/-! ## The out-of-domain points as far as known -/

/-- **The Keccak-256 input of coordinate `b` of out-of-domain point `index`** of a root
(`oodPointsWith`): `leanPCS-ood`, the version, `n`, the root, `index` and `b`. The root starts at
byte `13`. -/
def oodInput (shape : Shape) (root : Digest256) (index b : ℕ) : Bytes :=
  "leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8] ++ digestBytes root ++
    [index.toUInt8, b.toUInt8]

/-- The coordinate a digest gives: the element of its last 24 bytes (`oodPointsWith`). -/
def oodCoordinate (digest : Digest256) : E :=
  elementOfBytes ((digestBytes digest).drop (32 - 24))

/-- **Out-of-domain point `index` as far as the answers know it**: coordinate `b`, for `b < n`, if
its input has an answer. -/
def partialPoint (answers : Bytes → Option Digest256) (shape : Shape) (root : Digest256)
    (index : ℕ) : List (Option E) :=
  (List.range shape.n).map fun b ↦ (answers (oodInput shape root index b)).map oodCoordinate

/-- `z` completes the partial point `p`: it has its length and its known coordinates. -/
def Completes (p : List (Option E)) (z : List E) : Prop :=
  List.Forall₂ (fun (o : Option E) (c : E) ↦ ∀ a ∈ o, a = c) p z

/-- **The table `f` fits `v` on the partial point `p`**: its multilinear extension is `v` at every
completion of `p`. -/
def FitsOn (f : List E) (p : List (Option E)) (v : E) : Prop :=
  ∀ z, Completes p z → multilinearEval f z = v

/-- **Two tables agree on the partial point `p`**: their multilinear extensions are equal at every
completion of `p`. -/
def AgreeOn (f g : List E) (p : List (Option E)) : Prop :=
  ∀ z, Completes p z → multilinearEval f z = multilinearEval g z

/-! ## The extractor -/

open Classical in
/-- **The survivors**: the members of the list that fit each of the commitment's out-of-domain
values on its point, as far as the answers know it. -/
noncomputable def survivors (level : Level) (A : ℕ) (word : ℕ → List K)
    (answers : Bytes → Option Digest256) (shape : Shape) (commitment : Commitment) :
    Finset (List E) :=
  (list0 level A word).filter fun f ↦
    FitsOn f (partialPoint answers shape commitment.root 0) commitment.oodValues.1 ∧
      FitsOn f (partialPoint answers shape commitment.root 1) commitment.oodValues.2

/-- The `2^n` words of a table: the low limb of each entry. -/
def wordsOf (n : ℕ) (f : List E) : Vector K (2 ^ n) :=
  Vector.ofFn fun t ↦ (f.getD t 0).limb 0

open Classical in
/-- **leanPCS's extractor**, with the agreement threshold `A shape` of level `0`: the words of the
one survivor (`survivors`) of the word level `0` commits to under the commitment's root, read off
the Keccak-256 evaluations of the commit log, if there is exactly one; `none` otherwise. -/
noncomputable def pcsExtractor (A : Shape → ℕ) : CommitmentExtractor := fun shape commitment log ↦
  match levelZero shape with
  | none => none
  | some level =>
    let evals := commitEvals log
    let answers := lookupEvaluation evals
    let word := committedWordC answers (evals.map (·.1)) commitment.root level.logDomain shape.lanes
    let S := survivors level (A shape) word answers shape commitment
    if h : S.card = 1 then some (wordsOf shape.n (Finset.card_eq_one.mp h).choose) else none

/-! ## The members are over `K` -/

/-- **`K`-valuedness of a polynomial's novel-basis coefficients**: if the polynomial with the
coefficients `cs` takes values in `K` at as many points of `K` as it has coefficients, every
coefficient is in `K`. -/
theorem isInK_coeffs_of_agree {mu : ℕ} (hmu : mu < 64) {cs : List E}
    (hc : cs.length ≤ 2 ^ (mu + 1)) (S : Finset K) (hS : cs.length ≤ S.card)
    (hK : ∀ a ∈ S, IsInK (novelEval cs (subspaceAt mu a))) : ∀ c ∈ cs, IsInK c := by
  sorry

/-- The main cells of a tuple are `2^(d_0 + ℓ_0)` words. -/
theorem length_mainCells (level : Level) (U : LaneTuple level) :
    (mainCells level U).length = 2 ^ (level.mainVars + level.fold) := by
  simp [mainCells]

/-- **The main cells of a tuple agreeing with a word of `K` on at least `laneLen` leaves are in
`K`**, for a code of at most `2^64` points longer than a lane. -/
theorem isInK_mainCells {level : Level} (hdom : level.logDomain ≤ 64)
    (hlane : level.laneLen < 2 ^ level.logDomain) {word : ℕ → List K} {U : LaneTuple level}
    (hag : level.laneLen ≤ agreement level word U) : ∀ e ∈ mainCells level U, IsInK e := by
  sorry

/-- The words of a table of `2^n` entries in `K`, read back in `E`, are the table. -/
theorem map_ofK_wordsOf {n : ℕ} {f : List E} (hf : f.length = 2 ^ n) (hK : ∀ e ∈ f, IsInK e) :
    (wordsOf n f).toList.map ofK = f := by
  sorry

/-! ## The events -/

section Events

open LeanVM.Protocol.Compile.Rom

/-- The word under a root at level `0`, read off the hash answers of a log (the engine's
`extract`, as `committedWord`). -/
noncomputable def wordAt (ℓ : Log) (level : Level) (shape : Shape) (root : Digest256) :
    ℕ → List K :=
  committedWord (lookH ℓ) root level.logDomain shape.lanes

/-- A fresh hash answer `u` would change a tree read off the log `ℓ`: it is an earlier answer, a
child digest (offset `0` or `32`) of an earlier 64-byte input, or the root (offset `13`) of an
earlier 47-byte input. -/
def PredictsTree (ℓ : Log) (u : Digest256) : Prop :=
  u ∈ hOuts ℓ ∨ ∃ y ∈ hIns ℓ,
    (y.length = 64 ∧ (chunkAt 0 y = digestBytes u ∨ chunkAt 32 y = digestBytes u)) ∨
      (y.length = 47 ∧ chunkAt 13 y = digestBytes u)

/-- **No fresh hash answer predicts a tree**: no entry's answer `PredictsTree` the entries
before it. -/
def TreeSafe (ℓ : Log) : Prop :=
  ∀ (j : ℕ) (hj : j < ℓ.length) (x : Bytes) (u : Digest256), ℓ[j] = .inl (x, u) →
    ¬ PredictsTree (ℓ.take j) u

/-- **(iii) The root is hit**: an entry from position `k` on is a hash answer equal to `root`. -/
def RootHit (root : Digest256) (k : ℕ) (ℓ : Log) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧ ∃ x, ℓ[j] = .inl (x, root)

/-- A fresh entry appended to `ℓ` makes two members of a list collide on a point: it answers
coordinate `b` of point `index` of a root at a valid `n`, and two distinct members of the list of
the word under that root (at `ℓ`) that did not agree on the point as far as `ℓ` knows it agree on
it as far as `ℓ` and the entry know it. -/
def CollStep (logInvRate : ℕ) (A : Shape → ℕ) (ℓ : Log) : Entry → Prop
  | .inl (x, u) => ∃ (n : ℕ) (level : Level) (root : Digest256) (index b : ℕ),
      levelZero ⟨n, logInvRate⟩ = some level ∧ index < 2 ∧ b < n ∧
      x = oodInput ⟨n, logInvRate⟩ root index b ∧
      ∃ f ∈ list0 level (A ⟨n, logInvRate⟩) (wordAt ℓ level ⟨n, logInvRate⟩ root),
      ∃ g ∈ list0 level (A ⟨n, logInvRate⟩) (wordAt ℓ level ⟨n, logInvRate⟩ root), f ≠ g ∧
        ¬ AgreeOn f g (partialPoint (lookH ℓ) ⟨n, logInvRate⟩ root index) ∧
        AgreeOn f g (partialPoint (lookH (ℓ ++ [.inl (x, u)])) ⟨n, logInvRate⟩ root index)
  | .inr _ => False

/-- **(iv) An out-of-domain collision**: some entry `CollStep`s the entries before it. -/
def OodColl (logInvRate : ℕ) (A : Shape → ℕ) (ℓ : Log) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), CollStep logInvRate A (ℓ.take j) ℓ[j]

/-- A fresh entry appended to `ℓ` makes a member of the list `list` fit a committed value: it
answers coordinate `b` of point `index` of `root`, and some member of `list` that did not fit the
point's value on the point as far as `ℓ` knows it fits it as far as `ℓ` and the entry know it. -/
def FitStep (shape : Shape) (root : Digest256) (values : E × E) (list : Finset (List E))
    (ℓ : Log) : Entry → Prop
  | .inl (x, u) => ∃ index b, index < 2 ∧ b < shape.n ∧ x = oodInput shape root index b ∧
      ∃ f ∈ list,
        ¬ FitsOn f (partialPoint (lookH ℓ) shape root index)
          (if index = 0 then values.1 else values.2) ∧
        FitsOn f (partialPoint (lookH (ℓ ++ [.inl (x, u)])) shape root index)
          (if index = 0 then values.1 else values.2)
  | .inr _ => False

/-- **(v) A non-constant fit**: an entry from position `k` on `FitStep`s the entries before it,
for the commitment and the list of the word under its root at `k`. -/
def NonConstFit (A : Shape → ℕ) (shape : Shape) (commitment : Commitment) (k : ℕ) (ℓ : Log) :
    Prop :=
  ∃ level, levelZero shape = some level ∧
    ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧
      FitStep shape commitment.root commitment.oodValues
        (list0 level (A shape) (wordAt (ℓ.take k) level shape commitment.root)) (ℓ.take j) ℓ[j]

/-- **The static condition** at a word and the out-of-domain points `o₀`, `o₁`: some member of
the list satisfies the claim and both out-of-domain claims. -/
def Static (level : Level) (A : ℕ) (word : ℕ → List K) {n : ℕ} (commitment : Commitment)
    (claim : PcsClaim n) (o₀ o₁ : List E) : Prop :=
  ∃ f ∈ list0 level A word, multilinearEval f claim.point.toList = claim.value ∧
    multilinearEval f o₀ = commitment.oodValues.1 ∧ multilinearEval f o₁ = commitment.oodValues.2

/-- The engine's `Fail` with the offset `13` among its seeding offsets gives `TreeSafe`. -/
theorem treeSafe_of_not_fail {X : Type} {σ : Seeds X} (h13 : 13 ∈ σ.offs) {ℓ : Log}
    (h : ¬ Fail σ ℓ) : TreeSafe ℓ := by
  sorry

/-- **Correctness of the extractor given the static condition.** On a log `ℓ` whose prefix of
length `k` holds the commit log's evaluations, with no tree prediction, no root hit after `k`
(iii), no out-of-domain collision (iv) and no non-constant fit after `k` (v), if the log answers
both out-of-domain points of the root (`o₀`, `o₁`) and the static condition holds at the word
under the root, the extractor returns words of which the claim holds. `A` must be at least the
lane length of level `0`, as the Johnson bound makes it. -/
theorem extract_of_static {A : Shape → ℕ} {shape : Shape} {level : Level}
    (h0 : levelZero shape = some level) (hA : level.laneLen ≤ A shape)
    {commitment : Commitment} {claim : PcsClaim shape.n} {commitLog : Rpm.Log} {ℓ : Log} {k : ℕ}
    (hpre : lookupEvaluation (commitEvals commitLog) = lookH (ℓ.take k))
    (hsafe : TreeSafe ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hcoll : ¬ OodColl shape.logInvRate A ℓ) (hfit : ¬ NonConstFit A shape commitment k ℓ)
    {o₀ o₁ : List E} (hp₀ : partialPoint (lookH ℓ) shape commitment.root 0 = o₀.map some)
    (hp₁ : partialPoint (lookH ℓ) shape commitment.root 1 = o₁.map some)
    (hst : Static level (A shape) (wordAt ℓ level shape commitment.root) commitment claim o₀ o₁) :
    ∃ words, pcsExtractor A shape commitment commitLog = some words ∧ claim.Holds words := by
  sorry

end Events

end LeanPcs

end
