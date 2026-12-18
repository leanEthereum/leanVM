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
`pcsExtractor`, and the events outside which it is correct given the static condition
(`extract_of_static`, `Pcs/Sound/ExtractStatic.lean`).

## The extractor

From the queries asked before the commitment (`Rpm.Log`):

1. the Keccak-256 evaluations they hold (`commitEvals`, through leanVM's
   `keccakEvaluationsOfTranscript`); the rest reads them alone (`pcsExtract`);
2. the word level `0` commits to under the root (`committedWordC`, the Merkle tree inverted top
   down, on the evaluations at inputs that are not of 47 bytes, `treeEvals`): `2^(d_0 + ν_0)`
   leaves of `2^(ℓ_0)` words, word `u` of leaf `x` the value at `x` of lane `u`;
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

* `PredictsTree`: a fresh hash answer equals an earlier answer, a child digest of an earlier
  64-byte input or the root inside an earlier out-of-domain input. The engine's failure condition
  (`Compile.Rom.Fail`) holds of a log where an answer at an input that is not of 47 bytes does
  (`Pcs/Sound/TreeSafeOff.lean`).
* `RootHit` (iii): a hash answer after the commitment is the committed root.
* `OodColl` (iv): a fresh answer to a coordinate of an out-of-domain point of some root makes two
  distinct members of the list of the word under that root, at that time, agree on every
  completion of the coordinates known.
* `NonConstFit` (v): a fresh answer after the commitment to a coordinate of one of the committed
  points makes a member of the committed list fit that point's value on every completion of the
  coordinates known, which it did not before.

Outside these events and the engine's failure, if some member of the list of the final word
satisfies the claim and both out-of-domain claims (`Static`), the extractor returns words of
which the claim holds (`extract_of_static`, `Pcs/Sound/ExtractStatic.lean`). The events'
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

/-- **The evaluations a tree is read off**: those at inputs that are not of 47 bytes. No node
(64 bytes) or leaf (a multiple of 8) is left out, and the out-of-domain inputs (`oodInput`, 47
bytes) are: their answers are the coordinates of the points and no part of a tree. -/
def treeEvals (evals : List (Bytes × Digest256)) : List (Bytes × Digest256) :=
  evals.filter fun e ↦ e.1.length ≠ 47

open Classical in
/-- **The extractor on Keccak-256 evaluations**, at the threshold `A shape` and degree `D shape`
of level `0`: the words of the one survivor (`survivors`) of the word level `0` commits to under
the commitment's root, read off the evaluations (`treeEvals`), if there is exactly one; `none`
otherwise. -/
noncomputable def extractWith (A D : Shape → ℕ) (shape : Shape) (commitment : Commitment)
    (evals : List (Bytes × Digest256)) : Option (Vector K (2 ^ shape.n)) :=
  match levelZero shape with
  | none => none
  | some level =>
    let answers := lookupEvaluation evals
    let tree := treeEvals evals
    let word := committedWordC (lookupEvaluation tree) (tree.map (·.1)) commitment.root
      level.logDomain shape.lanes
    let S := survivors level (A shape) (D shape) word answers shape commitment
    if h : S.card = 1 then some (wordsOf shape.n (Finset.card_eq_one.mp h).choose) else none

/-- **The extractor on Keccak-256 evaluations**, at level `0`'s certified threshold and degree
(`pcsCodes`). -/
noncomputable def pcsExtract (shape : Shape) (commitment : Commitment)
    (evals : List (Bytes × Digest256)) : Option (Vector K (2 ^ shape.n)) :=
  extractWith (fun shape ↦ (pcsCodes shape 0).A) (fun shape ↦ (pcsCodes shape 0).D) shape
    commitment evals

/-- **leanPCS's extractor**: `pcsExtract` on the Keccak-256 evaluations of the commit log
(`commitEvals`). -/
noncomputable def pcsExtractor : CommitmentExtractor :=
  fun shape commitment log ↦ pcsExtract shape commitment (commitEvals log)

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

end LeanPcs

end
