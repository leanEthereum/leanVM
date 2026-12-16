module

public import Security.LeanPcsSoundness
public import LeanVM.Protocol.Extraction.Defs
public import LeanVM.Protocol.Compile.Rom.Extract
public import LeanVM.Pcs.Ladder
public import Common.FieldLaws
public import LeanVM.Pcs.Params.Deployed
import LeanVM.Protocol.Whir.Sound.Novel
import LeanVM.Protocol.Whir.Sound.Candidates
public import LeanVM.Protocol.Extraction.Merkle
import LeanVM.Protocol.Extraction.Extract
import LeanVM.Protocol.EndToEnd.Complete.TableMath
import Common.Log2Ceil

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
3. the list (`list0`): the main cells (`mainCells`, novel-basis coefficients `seedMaskLen` on of
   each lane, the coefficient order of `toCoefficientOrder`) of the tuples of `2^(ℓ_0)` lane
   polynomials of degree at most `D` agreeing with the word on at least `A` leaves (`tlist`, the
   list of the round-by-round invariant), `A` and `D` level `0`'s certified threshold and degree
   (`pcsCodes`); their main cells are in `K` (`isInK_mainCells`);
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
which the claim holds; `extract_of_static_deployed` at the certified parameters. Their
probabilities are `Pcs/Sound/OodBind.lean`'s.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Extraction
open LeanVM.Protocol.Whir.Sound (tlist mem_tlist agreeT mem_agreeT)
open scoped Polynomial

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

/-- **The domain of level `0`**: leaf `x` is the point `K.ofBits x` (`Whir.domain`), for a code of
at most `2^64` points. -/
def dom0 (level : Level) (h : level.logDomain ≤ 64) : Fin (2 ^ level.logDomain) ↪ E :=
  Whir.domain level.mainVars level.logInvRate h

/-- **The committed word as lanes on the domain**: lane `u` at leaf `x` is word `u` of the leaf,
the lane's bits read lowest first. -/
def wordQ (level : Level) (word : ℕ → List K) :
    (Fin level.fold → Bool) → Fin (2 ^ level.logDomain) → E :=
  fun u x ↦ ofK ((word x).getD (Whir.bitsToNat u) 0)

/-- The `κ` bits of `j`, lowest first. -/
def bitsOf (κ j : ℕ) : Fin κ → Bool := fun i ↦ j.testBit i

/-- **The main cells of a tuple of lane polynomials**, as words of the message: word `t` is main
cell `t / 2^(ℓ_0)` of lane `t mod 2^(ℓ_0)` (`Level.messageIndex`), the novel-basis coefficient of
index `seedMaskLen + t / 2^(ℓ_0)` of the lane's polynomial (the coefficient order `[r | s | f | v]`
of `toCoefficientOrder`), for `t < 2^(d_0 + ℓ_0)`. -/
noncomputable def mainCells (level : Level) (U : (Fin level.fold → Bool) → E[X]) : List E :=
  (List.range (2 ^ (level.mainVars + level.fold))).map fun t ↦
    Whir.Sound.lowMsg level.logLaneLen (U (bitsOf level.fold (t % 2 ^ level.fold)))
      (bitsOf level.logLaneLen (level.seedMaskLen + t / 2 ^ level.fold))

open Classical in
/-- **The list of a word** at level `0`, threshold `A` and degree `D`: the main cells of the tuples
of lane polynomials of degree at most `D` agreeing with it on at least `A` leaves (`tlist`); empty
for a code of more than `2^64` points. -/
noncomputable def list0 (level : Level) (A D : ℕ) (word : ℕ → List K) : Finset (List E) :=
  if h : level.logDomain ≤ 64 then
    (tlist (dom0 level h) (wordQ level word) A D).image (mainCells level)
  else ∅

theorem list0_eq {level : Level} (h : level.logDomain ≤ 64) (A D : ℕ) (word : ℕ → List K) :
    list0 level A D word = (tlist (dom0 level h) (wordQ level word) A D).image (mainCells level) :=
  by simp [list0, h]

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
  z.length = p.length ∧ ∀ (b : ℕ) (a : E), p[b]? = some (some a) → z[b]? = some a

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
noncomputable def survivors (level : Level) (A D : ℕ) (word : ℕ → List K)
    (answers : Bytes → Option Digest256) (shape : Shape) (commitment : Commitment) :
    Finset (List E) :=
  (list0 level A D word).filter fun f ↦
    FitsOn f (partialPoint answers shape commitment.root 0) commitment.oodValues.1 ∧
      FitsOn f (partialPoint answers shape commitment.root 1) commitment.oodValues.2

/-- The `2^n` words of a table: the low limb of each entry. -/
def wordsOf (n : ℕ) (f : List E) : Vector K (2 ^ n) :=
  Vector.ofFn fun t ↦ (f.getD t 0).limb 0

open Classical in
/-- **leanPCS's extractor at the threshold `A shape` and degree `D shape` of level `0`**: the words
of the one survivor (`survivors`) of the word level `0` commits to under the commitment's root,
read off the Keccak-256 evaluations of the commit log, if there is exactly one; `none`
otherwise. -/
noncomputable def pcsExtractorWith (A D : Shape → ℕ) : CommitmentExtractor :=
  fun shape commitment log ↦
  match levelZero shape with
  | none => none
  | some level =>
    let evals := commitEvals log
    let answers := lookupEvaluation evals
    let word := committedWordC answers (evals.map (·.1)) commitment.root level.logDomain shape.lanes
    let S := survivors level (A shape) (D shape) word answers shape commitment
    if h : S.card = 1 then some (wordsOf shape.n (Finset.card_eq_one.mp h).choose) else none

/-- **leanPCS's extractor**: `pcsExtractorWith` at level `0`'s certified threshold and degree
(`pcsCodes`). -/
noncomputable def pcsExtractor : CommitmentExtractor :=
  pcsExtractorWith (fun shape ↦ (pcsCodes shape 0).A) (fun shape ↦ (pcsCodes shape 0).D)

/-! ## The members are over `K` -/

/-- Limb `i` of a word, as an additive map. -/
def limbHom (i : Fin 3) : E →+ K where
  toFun x := x.limb i
  map_zero' := limb_zero i
  map_add' x z := limb_add x z i

/-- Limb `i` of a product with an element of `K`. -/
theorem limb_mul_ofK (e : E) (a : K) (i : Fin 3) : (e * ofK a).limb i = e.limb i * a := by
  conv_lhs => rw [← ofLimbs_limb e, ofK_eq_ofLimbs, mul_limbs]
  fin_cases i <;> simp

open Polynomial in
/-- The polynomial over `K` of limb `i` of a message has the limbs `i` of the message polynomial's
coefficients. -/
theorem coeff_limbPoly {κ : ℕ} (g : (Fin κ → Bool) → E) (i : Fin 3) (m : ℕ) :
    (∑ u, C ((g u).limb i) * Whir.novel (Whir.bitsToNat u)).coeff m =
      ((Whir.msgPoly κ g).coeff m).limb i := by
  simp only [Whir.msgPoly, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul,
    Polynomial.smul_eq_C_mul, Whir.novelE, coeff_map]
  change _ = limbHom i _
  rw [map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ (limb_mul_ofK _ _ _).symm

open Polynomial in
/-- **The novel-basis coefficients of a polynomial over `K` are in `K`**, for a polynomial of
degree below `2^κ`. -/
theorem isInK_lowMsg {κ : ℕ} (hκ : κ ≤ 64) {P₀ : K[X]} (hdeg : P₀.natDegree < 2 ^ κ)
    (c : Fin κ → Bool) : IsInK (Whir.Sound.lowMsg κ (P₀.map (algebraMap K E)) c) := by
  set g := Whir.Sound.lowMsg κ (P₀.map (algebraMap K E))
  have hmsg : Whir.msgPoly κ g = P₀.map (algebraMap K E) := by
    rw [Whir.Sound.msgPoly_lowMsg hκ, (modByMonic_eq_self_iff (Whir.Sound.vanE_monic κ)).mpr]
    rw [degree_eq_natDegree (Whir.Sound.vanE_monic κ).ne_zero, Whir.Sound.natDegree_vanE]
    refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_map]
    exact_mod_cast hdeg
  have hlimb : ∀ i : Fin 3, i ≠ 0 → (g c).limb i = 0 := by
    intro i hi
    have hR : (∑ u, C ((g u).limb i) * Whir.novel (Whir.bitsToNat u)) = 0 := by
      ext m
      rw [coeff_limbPoly, hmsg, coeff_map, coeff_zero]
      change (ofK _).limb i = 0
      rw [limb_ofK]
      simp [show (i : ℕ) ≠ 0 from fun h ↦ hi (Fin.ext h)]
    have hm : Whir.msgPoly κ (fun u ↦ ofK ((g u).limb i)) = 0 := by
      have := congrArg (Polynomial.map (algebraMap K E)) hR
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_zero] at this
      rw [← this]
      simp only [Whir.msgPoly, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.smul_eq_C_mul]
      rfl
    have h0 := Whir.msgPoly_injective hκ (hm.trans (map_zero _).symm)
    exact ofK_injective ((congrFun h0 c).trans ofK_zero.symm)
  exact ⟨hlimb 1 (by decide), hlimb 2 (by decide)⟩

/-- The main cells of a tuple are `2^(d_0 + ℓ_0)` words. -/
theorem length_mainCells (level : Level) (U : (Fin level.fold → Bool) → E[X]) :
    (mainCells level U).length = 2 ^ (level.mainVars + level.fold) := by
  simp [mainCells]

/-- **The main cells of a member of the list are in `K`**: the lane polynomials take values in
`K` at more leaves than their degree, so they are over `K`, and so are their coefficients. -/
theorem isInK_mainCells {level : Level} (h : level.logDomain ≤ 64)
    (hκ : level.logLaneLen ≤ 64) {A D : ℕ} (hDA : D < A) (hD : D < 2 ^ level.logLaneLen)
    {word : ℕ → List K} {U : (Fin level.fold → Bool) → E[X]}
    (hU : U ∈ tlist (dom0 level h) (wordQ level word) A D) :
    ∀ e ∈ mainCells level U, IsInK e := by
  classical
  obtain ⟨hdeg, hag⟩ := (mem_tlist _ _ _ _ _).mp hU
  have hK : ∀ r, ∃ P₀ : K[X], U r = P₀.map (algebraMap K E) := by
    intro r
    refine Whir.Sound.exists_map_of_isInK (hdeg r)
      ((agreeT (dom0 level h) U (wordQ level word)).image fun x ↦ K.ofBits x.val) ?_ ?_
    · rw [Finset.card_image_of_injOn]
      · omega
      · intro x _ y _ hxy
        have h64 : 2 ^ level.logDomain ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) h
        exact Fin.ext (K.ofBits_injOn (show x.val < 2 ^ 64 by omega)
          (show y.val < 2 ^ 64 by omega) hxy)
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have hx' := (mem_agreeT _ _ _ x).mp hx r
      change (U r).eval (ofK (K.ofBits x.val)) = _ at hx'
      rw [hx']
      exact (isInK_iff _).mpr ⟨_, rfl⟩
  intro e he
  simp only [mainCells, List.mem_map, List.mem_range] at he
  obtain ⟨t, -, rfl⟩ := he
  obtain ⟨P₀, hP⟩ := hK (bitsOf level.fold (t % 2 ^ level.fold))
  rw [hP]
  refine isInK_lowMsg hκ ?_ _
  have := hdeg (bitsOf level.fold (t % 2 ^ level.fold))
  rw [hP, Polynomial.natDegree_map] at this
  omega

/-- The words of a table of `2^n` entries in `K`, read back in `E`, are the table. -/
theorem map_ofK_wordsOf {n : ℕ} {f : List E} (hf : f.length = 2 ^ n) (hK : ∀ e ∈ f, IsInK e) :
    (wordsOf n f).toList.map ofK = f := by
  refine List.ext_getElem (by simp [wordsOf, hf]) fun t h₁ h₂ ↦ ?_
  simp only [wordsOf, Vector.toList_ofFn, List.getElem_map, List.getElem_ofFn]
  obtain ⟨a, ha⟩ := (isInK_iff _).mp (hK _ (List.getElem_mem h₂))
  rw [List.getD_eq_getElem _ _ h₂, ha, limb_ofK]
  rfl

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
def CollStep (logInvRate : ℕ) (A D : Shape → ℕ) (ℓ : Log) : Entry → Prop
  | .inl (x, u) => ∃ (n : ℕ) (level : Level) (root : Digest256) (index b : ℕ),
      levelZero ⟨n, logInvRate⟩ = some level ∧ index < 2 ∧ b < n ∧
      x = oodInput ⟨n, logInvRate⟩ root index b ∧
      ∃ f ∈ list0 level (A ⟨n, logInvRate⟩) (D ⟨n, logInvRate⟩) (wordAt ℓ level ⟨n, logInvRate⟩ root),
      ∃ g ∈ list0 level (A ⟨n, logInvRate⟩) (D ⟨n, logInvRate⟩) (wordAt ℓ level ⟨n, logInvRate⟩ root), f ≠ g ∧
        ¬ AgreeOn f g (partialPoint (lookH ℓ) ⟨n, logInvRate⟩ root index) ∧
        AgreeOn f g (partialPoint (lookH (ℓ ++ [.inl (x, u)])) ⟨n, logInvRate⟩ root index)
  | .inr _ => False

/-- **(iv) An out-of-domain collision**: some entry `CollStep`s the entries before it. -/
def OodColl (logInvRate : ℕ) (A D : Shape → ℕ) (ℓ : Log) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), CollStep logInvRate A D (ℓ.take j) ℓ[j]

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
def NonConstFit (A D : Shape → ℕ) (shape : Shape) (commitment : Commitment) (k : ℕ) (ℓ : Log) :
    Prop :=
  ∃ level, levelZero shape = some level ∧
    ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧
      FitStep shape commitment.root commitment.oodValues
        (list0 level (A shape) (D shape) (wordAt (ℓ.take k) level shape commitment.root)) (ℓ.take j) ℓ[j]

/-- **The static condition** at a word and the out-of-domain points `o₀`, `o₁`: some member of
the list satisfies the claim and both out-of-domain claims. -/
def Static (level : Level) (A D : ℕ) (word : ℕ → List K) {n : ℕ} (commitment : Commitment)
    (claim : PcsClaim n) (o₀ o₁ : List E) : Prop :=
  ∃ f ∈ list0 level A D word, multilinearEval f claim.point.toList = claim.value ∧
    multilinearEval f o₀ = commitment.oodValues.1 ∧ multilinearEval f o₁ = commitment.oodValues.2

end Events

/-! ## Proofs: the trees are stable -/

section Stability

open LeanVM.Extraction.MerkleProofs

/-- With covering keys, the preimage of `d` of length `len` is the same under the answers `H` and
under answers `H'` extending them that answer `d` at that length only where `H` does. -/
theorem preimage_stable {H H' : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : KeysCover H keys) (hc' : KeysCover H' keys')
    (hsub : ∀ x v, H x = some v → H' x = some v) {d : Digest256} {len : ℕ}
    (hd : ∀ x, x.length = len → H' x = some d → H x = some d) :
    preimage (answerPairs H keys) d len = preimage (answerPairs H' keys') d len := by
  apply Option.ext
  intro x
  rw [preimage_eq_some_iff hc, preimage_eq_some_iff hc']
  constructor
  · rintro ⟨hx, hl, hu⟩
    exact ⟨hsub _ _ hx, hl, fun y hy hyl ↦ hu y (hd y hyl hy) hyl⟩
  · rintro ⟨hx, hl, hu⟩
    exact ⟨hd x hl hx, hl, fun y hy hyl ↦ hu y (hsub _ _ hy) hyl⟩

/-- **A tree is stable** under extended answers that add no preimage to its digests: none to the
top, at the lengths of a node or a leaf, and none to a child of an answered node. -/
theorem subtreeLeaves_stable {H H' : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : KeysCover H keys) (hc' : KeysCover H' keys')
    (hsub : ∀ x v, H x = some v → H' x = some v) (w : ℕ)
    (hchild : ∀ y v, H y = some v → y.length = 64 → ∀ x d,
      (d = (splitNode y).1 ∨ d = (splitNode y).2) → H' x = some d → H x = some d) :
    ∀ (h : ℕ) (d : Digest256),
      (∀ x, (x.length = 64 ∨ x.length = 8 * w) → H' x = some d → H x = some d) →
      subtreeLeaves (answerPairs H keys) w h d = subtreeLeaves (answerPairs H' keys') w h d
  | 0, d, hd => by
    simp only [subtreeLeaves, leafOf]
    rw [preimage_stable hc hc' hsub fun x hl ↦ hd x (Or.inr hl)]
  | h + 1, d, hd => by
    simp only [subtreeLeaves]
    rw [preimage_stable hc hc' hsub fun x hl ↦ hd x (Or.inl hl)]
    cases hp : preimage (answerPairs H' keys') d 64 with
    | none => rfl
    | some x =>
      obtain ⟨hx, hlen, -⟩ := (preimage_eq_some_iff hc').mp hp
      have hHx := hd x (Or.inl hlen) hx
      simp only
      rw [subtreeLeaves_stable hc hc' hsub w hchild h _
          fun x' _ ↦ hchild x d hHx hlen x' _ (Or.inl rfl),
        subtreeLeaves_stable hc hc' hsub w hchild h _
          fun x' _ ↦ hchild x d hHx hlen x' _ (Or.inr rfl)]

/-- **The committed word is stable** under extended answers, without collisions, that add no
preimage to the root (but at 47 bytes) and none to a child of an answered 64-byte input. -/
theorem committedWord_stable {H H' : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hinj : AnswersInj H) (hinj' : AnswersInj H') (hc : KeysCover H keys)
    (hc' : KeysCover H' keys') (hsub : ∀ x v, H x = some v → H' x = some v)
    (hchild : ∀ y v, H y = some v → y.length = 64 → ∀ x d,
      (d = (splitNode y).1 ∨ d = (splitNode y).2) → H' x = some d → H x = some d)
    {root : Digest256} (hroot : ∀ x, x.length ≠ 47 → H' x = some root → H x = some root)
    (height w : ℕ) : committedWord H root height w = committedWord H' root height w := by
  rw [← committedWordC_eq hinj hc, ← committedWordC_eq hinj' hc']
  unfold committedWordC committedLeaves
  rw [subtreeLeaves_stable hc hc' hsub w hchild height root fun x hx ↦ hroot x (by omega)]

/-- The two children of a 64-byte input are its chunks at `0` and `32`. -/
theorem chunkAt_splitNode {y : Bytes} (hy : y.length = 64) :
    Compile.Rom.chunkAt 0 y = digestBytes (splitNode y).1 ∧
      Compile.Rom.chunkAt 32 y = digestBytes (splitNode y).2 := by
  constructor
  · rw [Compile.Rom.chunkAt, List.drop_zero, splitNode, digestBytes_bytesDigest _ (by omega)]
  · rw [Compile.Rom.chunkAt, splitNode, digestBytes_bytesDigest _ (by simp; omega)]

end Stability

section LogFacts

open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-- The header of an out-of-domain input is 13 bytes. -/
theorem length_oodHeader (shape : Shape) :
    ("leanPCS-ood".toUTF8.toList ++ [version.toUInt8, shape.n.toUInt8]).length = 13 := by
  have h : "leanPCS-ood".toUTF8.toList.length = 11 := by decide +kernel
  simp only [List.length_append, List.length_cons, List.length_nil, h]

/-- An out-of-domain input is 47 bytes. -/
theorem length_oodInput (shape : Shape) (root : Digest256) (index b : ℕ) :
    (oodInput shape root index b).length = 47 := by
  rw [oodInput, List.length_append, List.length_append, length_oodHeader,
    LeanVM.Extraction.MerkleProofs.length_digestBytes]
  rfl

/-- The root sits at byte `13` of an out-of-domain input. -/
theorem chunkAt_oodInput (shape : Shape) (root : Digest256) (index b : ℕ) :
    chunkAt 13 (oodInput shape root index b) = digestBytes root := by
  rw [chunkAt, oodInput, List.append_assoc, List.drop_left' (length_oodHeader shape),
    List.take_left' (LeanVM.Extraction.MerkleProofs.length_digestBytes root)]

/-- A prefix of a log without tree predictions has none. -/
theorem TreeSafe.take {ℓ : Log} (hs : TreeSafe ℓ) (m : ℕ) : TreeSafe (ℓ.take m) := by
  intro j hj x u he
  have hjm : j < m := by simp at hj; omega
  have hjl : j < ℓ.length := by simp at hj; omega
  rw [List.take_take, min_eq_left hjm.le]
  exact hs j hjl x u (by simpa using he)

/-- The inputs of a log cover its hash answers. -/
theorem keysCover_lookH (ℓ : Log) : LeanVM.Extraction.MerkleProofs.KeysCover (lookH ℓ) (hIns ℓ) := by
  intro x d h
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ x d).mp h
  exact mem_hIns_of_getElem hi hei

/-- Without tree predictions, the hash answers of a log have no collision. -/
theorem answersInj_lookH {ℓ : Log} (hs : TreeSafe ℓ) :
    LeanVM.Extraction.MerkleProofs.AnswersInj (lookH ℓ) := by
  have key : ∀ x y v i j (hi : i < ℓ.length) (hj : j < ℓ.length), i < j →
      ℓ[i] = .inl (x, v) → ℓ[j] = .inl (y, v) → False := by
    intro x y v i j hi hj hij hei hej
    exact hs j hj y v hej
      (Or.inl (mem_hOuts_of_getElem (ℓ := ℓ.take j) (i := i) (by simp; omega) (by simpa using hei)))
  intro x y v hx hy
  obtain ⟨i, hi, hei, -⟩ := (lookH_eq_some_iff ℓ x v).mp hx
  obtain ⟨j, hj, hej, -⟩ := (lookH_eq_some_iff ℓ y v).mp hy
  rcases lt_trichotomy i j with h | rfl | h
  · exact (key x y v i j hi hj h hei hej).elim
  · rw [hei] at hej
    simpa using hej
  · exact (key y x v j i hj hi h hej hei).elim

/-- Without tree predictions, an answer that is a child of a 64-byte input the prefix of length
`j` answers is answered in that prefix. -/
theorem child_old {ℓ : Log} (hs : TreeSafe ℓ) (j : ℕ) {y : Bytes} {v : Digest256}
    (hy : lookH (ℓ.take j) y = some v) (hl : y.length = 64) {x : Bytes} {d : Digest256}
    (hd : d = (splitNode y).1 ∨ d = (splitNode y).2) (hx : lookH ℓ x = some d) :
    lookH (ℓ.take j) x = some d := by
  obtain ⟨i, hi, hei, hfirst⟩ := (lookH_eq_some_iff ℓ x d).mp hx
  by_cases hij : i < j
  · exact lookH_take_of_first hi hei hfirst hij
  · exfalso
    obtain ⟨i', hi', hei', -⟩ := (lookH_eq_some_iff _ y v).mp hy
    have hi'j : i' < j := by simp at hi'; omega
    obtain ⟨h0, h32⟩ := chunkAt_splitNode hl
    refine hs i hi x d hei (Or.inr ⟨y, mem_hIns_of_getElem (ℓ := ℓ.take i) (i := i')
      (by simp; omega) (by simpa using hei'), Or.inl ⟨hl, ?_⟩⟩)
    rcases hd with rfl | rfl
    · exact Or.inl h0
    · exact Or.inr h32

/-- Without a root hit from `k` on, the root's answers are in the prefix of length `k`. -/
theorem root_old_of_not_rootHit {ℓ : Log} {root : Digest256} {k : ℕ} (h : ¬ RootHit root k ℓ)
    {x : Bytes} (hx : lookH ℓ x = some root) : lookH (ℓ.take k) x = some root := by
  obtain ⟨i, hi, hei, hfirst⟩ := (lookH_eq_some_iff ℓ x root).mp hx
  by_cases hik : i < k
  · exact lookH_take_of_first hi hei hfirst hik
  · exact (h ⟨i, hi, by omega, x, hei⟩).elim

/-- Without tree predictions, the root's answers (but at 47 bytes) are in the prefix before an
entry that answers one of its out-of-domain coordinates. -/
theorem root_old_of_ood {ℓ : Log} (hs : TreeSafe ℓ) {j : ℕ} (hj : j < ℓ.length) {shape : Shape}
    {root : Digest256} {index b : ℕ} {u : Digest256}
    (hej : ℓ[j] = .inl (oodInput shape root index b, u)) {x : Bytes} (hxl : x.length ≠ 47)
    (hx : lookH ℓ x = some root) : lookH (ℓ.take j) x = some root := by
  obtain ⟨i, hi, hei, hfirst⟩ := (lookH_eq_some_iff ℓ x root).mp hx
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact lookH_take_of_first hi hei hfirst hij
  · rw [hei] at hej
    have hxe : x = oodInput shape root index b := (Prod.mk.inj (Sum.inl.inj hej)).1
    exact absurd (hxe ▸ length_oodInput shape root index b) hxl
  · exact (hs i hi x root hei (Or.inr ⟨_, mem_hIns_of_getElem (ℓ := ℓ.take i) (i := j)
      (by simp; omega) (by simpa using hej),
      Or.inr ⟨length_oodInput shape root index b, chunkAt_oodInput shape root index b⟩⟩)).elim

/-- **The word under a root is stable** from a prefix on, without tree predictions, if the
root's answers (but at 47 bytes) are in the prefix. -/
theorem wordAt_take_eq {ℓ : Log} (hs : TreeSafe ℓ) (j : ℕ) (level : Level) (shape : Shape)
    {root : Digest256}
    (hroot : ∀ x, x.length ≠ 47 → lookH ℓ x = some root → lookH (ℓ.take j) x = some root) :
    wordAt (ℓ.take j) level shape root = wordAt ℓ level shape root :=
  committedWord_stable (keys := hIns (ℓ.take j)) (keys' := hIns ℓ) (answersInj_lookH (hs.take j)) (answersInj_lookH hs) (keysCover_lookH _)
    (keysCover_lookH _) (fun _ _ h ↦ lookH_of_prefix (List.take_prefix j ℓ) h)
    (fun _ _ hy hl _ _ hd hx ↦ child_old hs j hy hl hd hx) hroot _ _

/-- A hash lookup after appending a hash entry. -/
theorem lookH_append_inl (ℓ : Log) (x : Bytes) (u : Digest256) (y : Bytes) :
    lookH (ℓ ++ [.inl (x, u)]) y = (lookH ℓ y).or (if x = y then some u else none) := by
  show lookL _ _ = _
  rw [lookL_append, lookL_inl]

/-- A hash lookup after appending a permutation entry. -/
theorem lookH_append_inr (ℓ : Log) (p : KeccakState × KeccakState) (y : Bytes) :
    lookH (ℓ ++ [.inr p]) y = lookH ℓ y := by
  show lookL _ _ = _
  rw [lookL_append, lookL_inr, Option.or_none]

/-- **The partial point changes only at an answer to one of its coordinates.** -/
theorem partialPoint_take_succ {ℓ : Log} {shape : Shape} {root : Digest256} {index t : ℕ}
    (hne : partialPoint (lookH (ℓ.take (t + 1))) shape root index ≠
      partialPoint (lookH (ℓ.take t)) shape root index) :
    ∃ (ht : t < ℓ.length) (u : Digest256) (b : ℕ),
      b < shape.n ∧ ℓ[t] = .inl (oodInput shape root index b, u) := by
  by_cases ht : t < ℓ.length
  · refine ⟨ht, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some] at hne
    by_contra hno
    apply hne
    rcases he : ℓ[t] with ⟨x, u⟩ | p
    · simp only [partialPoint]
      refine List.map_congr_left fun b hb ↦ ?_
      rw [lookH_append_inl]
      have hx : x ≠ oodInput shape root index b :=
        fun hx ↦ hno ⟨u, b, List.mem_range.mp hb, by rw [he, hx]⟩
      simp [hx]
    · simp only [partialPoint, lookH_append_inr]
  · exact absurd (by rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)])
      hne

/-- The prefix of length `t + 1` is the prefix of length `t` and entry `t`. -/
theorem take_succ_eq {ℓ : Log} {t : ℕ} (ht : t < ℓ.length) : ℓ.take (t + 1) = ℓ.take t ++ [ℓ[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]

end LogFacts

/-- **A transition**: a property false at `a` and true at `c ≥ a` turns true between some `t` and
`t + 1`. -/
theorem exists_transition {P : ℕ → Prop} {a : ℕ} (ha : ¬ P a) :
    ∀ c, a ≤ c → P c → ∃ t, a ≤ t ∧ t < c ∧ ¬ P t ∧ P (t + 1)
  | 0, hac, hc => by
    obtain rfl : a = 0 := by omega
    exact absurd hc ha
  | c + 1, hac, hc => by
    rcases Nat.eq_or_lt_of_le hac with rfl | hlt
    · exact absurd hc ha
    by_cases hP : P c
    · obtain ⟨t, h1, h2, h3, h4⟩ := exists_transition ha c (by omega) hP
      exact ⟨t, h1, by omega, h3, h4⟩
    · exact ⟨c, by omega, by omega, hP, hc⟩

/-- A completion of a full point is the point. -/
theorem completes_map_some {o z : List E} : Completes (o.map some) z ↔ z = o := by
  constructor
  · rintro ⟨hl, hz⟩
    rw [List.length_map] at hl
    refine List.ext_getElem hl fun b h1 h2 ↦ ?_
    have := hz b o[b] (by simp [h2])
    rw [List.getElem?_eq_getElem h1] at this
    exact Option.some.inj this
  · rintro rfl
    exact ⟨by simp, fun b a h ↦ by simpa using h⟩

/-- A completion of the unknown point is any point of its length. -/
theorem completes_replicate_none {n : ℕ} {z : List E} :
    Completes (List.replicate n none) z ↔ z.length = n := by
  constructor
  · rintro ⟨hl, -⟩
    simpa using hl
  · intro hl
    refine ⟨by simpa using hl, fun b a h ↦ ?_⟩
    rw [List.getElem?_replicate] at h
    split at h <;> simp at h

/-- **Distinct tables of `2^n` entries differ at some point of `E^n`.** -/
theorem not_agreeOn_replicate {n : ℕ} {f g : List E} (hf : f.length = 2 ^ n)
    (hg : g.length = 2 ^ n) (hne : f ≠ g) : ¬ AgreeOn f g (List.replicate n none) := by
  intro h
  apply hne
  refine List.ext_getElem (hf.trans hg.symm) fun t h1 h2 ↦ ?_
  have := h (EndToEnd.boolPoint n t) (completes_replicate_none.mpr (by simp [EndToEnd.boolPoint]))
  rw [EndToEnd.Complete.multilinearEval_boolPoint_getD n f t hf (by omega),
    EndToEnd.Complete.multilinearEval_boolPoint_getD n g t hg (by omega),
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact this

/-- The point no answer knows. -/
theorem partialPoint_nil (shape : Shape) (root : Digest256) (index : ℕ) :
    partialPoint (fun _ ↦ none) shape root index = List.replicate shape.n none := by
  refine List.ext_getElem (by simp [partialPoint]) fun b h1 h2 ↦ ?_
  simp [partialPoint]

/-- **The facts of level `0`**: a code of at most `2^64` points longer than a lane, and
`d_0 + ℓ_0 = n`. -/
theorem levelZero_facts {shape : Shape} {level : Level} (h0 : levelZero shape = some level) :
    level.logDomain ≤ 64 ∧ level.laneLen < 2 ^ level.logDomain ∧
      level.mainVars + level.fold = shape.n ∧ level.logLaneLen ≤ 64 := by
  unfold levelZero at h0
  cases hl : ladder shape.n shape.logInvRate with
  | none => simp [hl] at h0
  | some levels =>
    rw [hl] at h0
    have hv : shape.Valid := by
      by_contra hv
      unfold ladder at hl
      simp only [show ¬ Shape.Valid ⟨shape.n, shape.logInvRate⟩ from hv, ↓reduceIte,
        reduceCtorEq] at hl
    obtain ⟨levels', hl', hf⟩ := ladder_facts hv
    rw [hl, Option.some.injEq] at hl'
    subst hl'
    have hmem : level ∈ levels.head? := by simpa using h0
    obtain ⟨-, -, -, -, hd, hlane, -⟩ := hf.level_bounds level (List.mem_of_mem_head? hmem)
    refine ⟨hd, hlane, (hf.first level hmem).2.2.2.2, ?_⟩
    have : level.logLaneLen ≤ level.logDomain := by
      rw [show level.logLaneLen = Nat.clog 2 level.laneLen from log2Ceil_eq_clog _]
      exact Nat.clog_le_of_le_pow hlane.le
    omega

section Events'

open LeanVM.Protocol.Compile.Rom

/-- The engine's `Fail` with the offset `13` among its seeding offsets gives `TreeSafe`. -/
theorem treeSafe_of_not_fail {X : Type} {σ : Seeds X} (h13 : 13 ∈ σ.offs) {ℓ : Log}
    (h : ¬ Fail σ ℓ) : TreeSafe ℓ := by
  intro j hj x u he hp
  apply h
  refine ⟨j, hj, ?_⟩
  rw [he]
  refine ⟨not_false, ?_⟩
  rcases hp with hout | ⟨y, hy, (⟨-, hc | hc⟩ | ⟨-, hc⟩)⟩
  · exact Or.inl hout
  · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, 0, List.mem_cons_self, hc⟩)
  · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, 32,
      List.mem_cons_of_mem _ List.mem_cons_self, hc⟩)
  · exact Or.inr (Or.inl ⟨y, List.mem_cons_of_mem _ hy, 13,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h13), hc⟩)

/-- **Correctness of the extractor given the static condition.** On a log `ℓ` whose prefix of
length `k` holds the commit log's evaluations, with no tree prediction, no root hit after `k`
(iii), no out-of-domain collision (iv) and no non-constant fit after `k` (v), if the log answers
both out-of-domain points of the root (`o₀`, `o₁`) and the static condition holds at the word
under the root, the extractor returns words of which the claim holds. `A` must be at least the
lane length of level `0`, as the Johnson bound makes it. -/
theorem extract_of_static {A D : Shape → ℕ} {shape : Shape} {level : Level}
    (h0 : levelZero shape = some level) (hDA : D shape < A shape)
    (hD : D shape < 2 ^ level.logLaneLen)
    {commitment : Commitment} {claim : PcsClaim shape.n} {commitLog : Rpm.Log} {ℓ : Log} {k : ℕ}
    (hpre : lookupEvaluation (commitEvals commitLog) = lookH (ℓ.take k))
    (hsafe : TreeSafe ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hcoll : ¬ OodColl shape.logInvRate A D ℓ) (hfit : ¬ NonConstFit A D shape commitment k ℓ)
    {o₀ o₁ : List E} (hp₀ : partialPoint (lookH ℓ) shape commitment.root 0 = o₀.map some)
    (hp₁ : partialPoint (lookH ℓ) shape commitment.root 1 = o₁.map some)
    (hst : Static level (A shape) (D shape) (wordAt ℓ level shape commitment.root) commitment claim o₀ o₁) :
    ∃ words, pcsExtractorWith A D shape commitment commitLog = some words ∧ claim.Holds words := by
  classical
  obtain ⟨hdom, -, hn, hκ⟩ := levelZero_facts h0
  obtain ⟨fs, hfs, hclaim, hv₀, hv₁⟩ := hst
  have hWk : wordAt (ℓ.take k) level shape commitment.root =
      wordAt ℓ level shape commitment.root :=
    wordAt_take_eq hsafe k level shape fun _ _ hx ↦ root_old_of_not_rootHit hroot hx
  have hmem : ∀ {W : ℕ → List K} {f : List E}, f ∈ list0 level (A shape) (D shape) W →
      f.length = 2 ^ shape.n ∧ ∀ e ∈ f, IsInK e := by
    intro W f hf
    rw [list0_eq hdom] at hf
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨by rw [length_mainCells, hn], isInK_mainCells hdom hκ hDA hD hU⟩
  -- (v): the static member fits each value on the point as far as the commitment knows it
  have hfit_k : ∀ index, index < 2 →
      FitsOn fs (partialPoint (lookH (ℓ.take k)) shape commitment.root index)
        (if index = 0 then commitment.oodValues.1 else commitment.oodValues.2) := by
    intro index hidx
    have hfinal : FitsOn fs (partialPoint (lookH (ℓ.take ℓ.length)) shape commitment.root index)
        (if index = 0 then commitment.oodValues.1 else commitment.oodValues.2) := by
      rw [List.take_length]
      interval_cases index
      · rw [hp₀]; intro z hz; rw [completes_map_some.mp hz]; exact hv₀
      · rw [hp₁]; intro z hz; rw [completes_map_some.mp hz]; exact hv₁
    by_contra hnot
    rcases le_or_gt ℓ.length k with hkl | hkl
    · rw [List.take_length] at hfinal
      rw [List.take_of_length_le hkl] at hnot
      exact hnot hfinal
    obtain ⟨t, hkt, -, hnt, ht⟩ := exists_transition (P := fun t ↦
      FitsOn fs (partialPoint (lookH (ℓ.take t)) shape commitment.root index)
        (if index = 0 then commitment.oodValues.1 else commitment.oodValues.2))
      hnot ℓ.length hkl.le hfinal
    obtain ⟨htl, u, b, hb, het⟩ := partialPoint_take_succ (fun he ↦ hnt (he ▸ ht))
    apply hfit
    refine ⟨level, h0, t, htl, hkt, ?_⟩
    rw [het]
    refine ⟨index, b, hidx, hb, rfl, fs, by rw [hWk]; exact hfs, hnt, ?_⟩
    rw [take_succ_eq htl, het] at ht
    exact ht
  have hsurv : fs ∈ survivors level (A shape) (D shape) (wordAt ℓ level shape commitment.root)
      (lookH (ℓ.take k)) shape commitment := by
    simp only [survivors, Finset.mem_filter]
    refine ⟨hfs, ?_, ?_⟩
    · simpa using hfit_k 0 (by norm_num)
    · simpa using hfit_k 1 (by norm_num)
  -- (iv): no other survivor
  have huniq : ∀ g ∈ survivors level (A shape) (D shape) (wordAt ℓ level shape commitment.root)
      (lookH (ℓ.take k)) shape commitment, g = fs := by
    intro g hg
    simp only [survivors, Finset.mem_filter] at hg
    obtain ⟨hgl, hg0, -⟩ := hg
    by_contra hne
    have hagree : AgreeOn g fs (partialPoint (lookH (ℓ.take k)) shape commitment.root 0) :=
      fun z hz ↦ (hg0 z hz).trans (by
        have h := hfit_k 0 (by norm_num) z hz
        simp only [↓reduceIte] at h
        exact h.symm)
    have hnot0 : ¬ AgreeOn g fs (partialPoint (lookH (ℓ.take 0)) shape commitment.root 0) := by
      rw [List.take_zero]
      exact (partialPoint_nil shape commitment.root 0) ▸
        not_agreeOn_replicate (hmem hgl).1 (hmem hfs).1 hne
    obtain ⟨t, -, -, hnt, ht⟩ := exists_transition (P := fun t ↦
      AgreeOn g fs (partialPoint (lookH (ℓ.take t)) shape commitment.root 0))
      hnot0 k (Nat.zero_le _) hagree
    obtain ⟨htl, u, b, hb, het⟩ := partialPoint_take_succ (fun he ↦ hnt (he ▸ ht))
    have hWt : wordAt (ℓ.take t) level shape commitment.root =
        wordAt ℓ level shape commitment.root :=
      wordAt_take_eq hsafe t level shape fun _ hx47 hx ↦ root_old_of_ood hsafe htl het hx47 hx
    apply hcoll
    refine ⟨t, htl, ?_⟩
    rw [het]
    refine ⟨shape.n, level, commitment.root, 0, b, h0, by norm_num, hb, rfl, g, ?_, fs, ?_, hne,
      hnt, ?_⟩
    · show g ∈ list0 level (A shape) (D shape) (wordAt (ℓ.take t) level shape commitment.root)
      rw [hWt]; exact hgl
    · show fs ∈ list0 level (A shape) (D shape) (wordAt (ℓ.take t) level shape commitment.root)
      rw [hWt]; exact hfs
    · rw [take_succ_eq htl, het] at ht
      exact ht
  have hword : committedWordC (lookupEvaluation (commitEvals commitLog))
      ((commitEvals commitLog).map (·.1)) commitment.root level.logDomain shape.lanes =
      wordAt ℓ level shape commitment.root := by
    rw [LeanVM.Extraction.MerkleProofs.committedWordC_eq (hpre ▸ answersInj_lookH (hsafe.take k))
      (LeanVM.Extraction.ExtractProofs.keysCover_hashesOf _), hpre]
    exact hWk
  have hS : survivors level (A shape) (D shape) (committedWordC (lookupEvaluation (commitEvals commitLog))
      ((commitEvals commitLog).map (·.1)) commitment.root level.logDomain shape.lanes)
      (lookupEvaluation (commitEvals commitLog)) shape commitment = {fs} := by
    rw [hword, hpre]
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hsurv, huniq⟩
  have key : ∀ S : Finset (List E), S = {fs} →
      (if h : S.card = 1 then some (wordsOf shape.n (Finset.card_eq_one.mp h).choose) else none) =
        some (wordsOf shape.n fs) := by
    rintro S rfl
    simp only [Finset.card_singleton, ↓reduceDIte]
    have hspec := (Finset.card_eq_one.mp (Finset.card_singleton fs)).choose_spec
    rw [Finset.singleton_inj] at hspec
    rw [← hspec]
  refine ⟨wordsOf shape.n fs, ?_, ?_⟩
  · simp only [pcsExtractorWith, h0]
    exact key _ hS
  · unfold PcsClaim.Holds
    rw [map_ofK_wordsOf (hmem hfs).1 (hmem hfs).2]
    exact hclaim

/-- A shape with a level `0` is valid. -/
theorem valid_of_levelZero {shape : Shape} {level : Level} (h0 : levelZero shape = some level) :
    shape.Valid := by
  unfold levelZero at h0
  cases hl : ladder shape.n shape.logInvRate with
  | none => simp [hl] at h0
  | some levels =>
    by_contra hv
    unfold ladder at hl
    simp only [show ¬ Shape.Valid ⟨shape.n, shape.logInvRate⟩ from hv, ↓reduceIte,
      reduceCtorEq] at hl

/-- Level `0` of the deployed codes is the shape's level `0`. -/
theorem pcsCodes_zero {shape : Shape} {level : Level} (h0 : levelZero shape = some level) :
    (pcsCodes shape 0).level = level ∧ 0 < (pcsLevels shape).length := by
  unfold levelZero at h0
  unfold pcsCodes pcsLevels
  cases hl : ladder shape.n shape.logInvRate with
  | none => simp [hl] at h0
  | some levels =>
    rw [hl] at h0
    cases levels with
    | nil => simp at h0
    | cons l rest =>
      simp only [Option.bind_some, List.head?_cons, Option.some.injEq] at h0
      subst h0
      simp

/-- **Correctness of the deployed extractor given the static condition**: `extract_of_static` at
level `0`'s certified threshold and degree (`pcsCodes`). -/
theorem extract_of_static_deployed {shape : Shape} {level : Level}
    (h0 : levelZero shape = some level) {commitment : Commitment} {claim : PcsClaim shape.n}
    {commitLog : Rpm.Log} {ℓ : Log} {k : ℕ}
    (hpre : lookupEvaluation (commitEvals commitLog) = lookH (ℓ.take k))
    (hsafe : TreeSafe ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hcoll : ¬ OodColl shape.logInvRate (fun s ↦ (pcsCodes s 0).A) (fun s ↦ (pcsCodes s 0).D) ℓ)
    (hfit : ¬ NonConstFit (fun s ↦ (pcsCodes s 0).A) (fun s ↦ (pcsCodes s 0).D) shape commitment
      k ℓ)
    {o₀ o₁ : List E} (hp₀ : partialPoint (lookH ℓ) shape commitment.root 0 = o₀.map some)
    (hp₁ : partialPoint (lookH ℓ) shape commitment.root 1 = o₁.map some)
    (hst : Static level (pcsCodes shape 0).A (pcsCodes shape 0).D
      (wordAt ℓ level shape commitment.root) commitment claim o₀ o₁) :
    ∃ words, pcsExtractor shape commitment commitLog = some words ∧ claim.Holds words := by
  have hv := valid_of_levelZero h0
  obtain ⟨hlev, hi⟩ := pcsCodes_zero h0
  have hDA := D_lt_A hv hi
  have hD : (pcsCodes shape 0).D < 2 ^ level.logLaneLen := by
    rw [D_eq hv hi, hlev, show level.logLaneLen = Nat.clog 2 level.laneLen from
      log2Ceil_eq_clog _]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) level.laneLen
    have := Nat.two_pow_pos (Nat.clog 2 level.laneLen)
    omega
  exact extract_of_static (A := fun s ↦ (pcsCodes s 0).A) (D := fun s ↦ (pcsCodes s 0).D) h0
    hDA hD hpre hsafe hroot hcoll hfit hp₀ hp₁ hst

end Events'

end LeanPcs

end
