module

public import LeanVM.Pcs.Sound.PartialPoint
public import LeanVM.Pcs.Sound.Cert
public import LeanVM.Pcs.Kit
public import LeanVM.Protocol.Compile.Rom.Extract

/-!
# leanPCS's commit-time extractor

The straight-line extractor of `LeanPcs.Extraction` (`Security/LeanPcsSoundness.lean`) and the
events outside which it is correct given the static condition (`Static`, `Pcs/Sound/Cert.lean`).

## The extractor

From the hash answers known when the commitment is output, a partial function on the hash oracle's
inputs (a message, then the suffix byte of its padding):

1. the word level `0` commits to under the root, read off the answers by a reading `rd`: for
   leanPCS `wordUnder`, the Merkle tree inverted on the SHAKE256-320 answers (the engine's
   `Compile.Rom.extract`);
2. its candidates at level `0`'s threshold (`Candidates … (thr0 shape) W`, finitely many);
3. the out-of-domain point as far as the answers know it (`pointOf`): a coordinate is known if its
   Keccak-256 input (`oodInput`) has an answer;
4. the survivors (`survivors`): the candidates that fit the commitment's out-of-domain value on
   the point as far as known (`FitsOn`); with every coordinate known, those whose extension takes
   the value at the point;
5. the words of the one survivor, if there is exactly one (`extractAt`).

`extractAt` is the part that reads the word and the partial point alone, `extractOn` the extractor
on hash answers, and leanPCS's extractor (`pcsExtractor`, `Pcs/Sound/PcsExtractor.lean`) is
`extractOn` at `wordUnder`, on the hash evaluations of the commit log. `extractAt_of_static` is
its correctness along a sequence of partial points (`unique_fit_of_chain`).

## The events

On the ordered log of the hash oracle and the permutation (`Rom.Log 5`, the engine's log at
digests of five words), `k` the length of its prefix at the commitment:

* `RootHit` (iii): a hash answer after the commitment is the committed root.
* `OodColl` (iv): a fresh answer to a coordinate of the out-of-domain point of some root makes two
  candidates of the word under that root, at that time, agree on every completion of the
  coordinates known, which they did not before.
* `NonConstFit` (v): a fresh answer after the commitment to a coordinate of the committed point
  makes a candidate of the committed word fit the committed value on every completion of the
  coordinates known, which it did not before.

Outside these events and the engine's failure the extractor is correct given the static condition
(`Pcs/Sound/ExtractStatic.lean`); their probabilities are `Pcs/Sound/OodBind.lean`'s.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (stackAt)

/-! ## The extractor on a word and a partial point -/

/-- **The survivors**: the candidates of the word `W` at the threshold `A` that fit `v` on the
partial point `p`. -/
def survivors (μ R A : ℕ) (W : Word) (p : List (Option E)) (v : E) : Set (Column μ) :=
  {q | q ∈ Candidates μ R A W ∧ FitsOn q p v}

open Classical in
/-- **The extractor on a word and a partial point**: the words of the one survivor, if there is
exactly one; `none` otherwise. -/
noncomputable def extractAt (μ R A : ℕ) (W : Word) (p : List (Option E)) (v : E) :
    Option (Vector K (2 ^ μ)) :=
  if h : ∃ q, survivors μ R A W p v = {q} then some h.choose.values else none

/-- The extractor returns the words of the one survivor. -/
theorem extractAt_eq_some {μ R A : ℕ} {W : Word} {p : List (Option E)} {v : E} {q : Column μ}
    (h : survivors μ R A W p v = {q}) : extractAt μ R A W p v = some q.values := by
  unfold extractAt
  split
  · rename_i hex
    rw [Set.singleton_eq_singleton_iff.mp (hex.choose_spec.symm.trans h)]
  · rename_i hne
    exact absurd ⟨q, h⟩ hne

/-- **The extractor along a sequence of partial points.** Along partial points `p 0, …, p T` from
the unknown point to the point `o`, if no step makes two candidates agree that did not and no step
from `k` on makes a candidate fit `v` that did not, the extractor at step `k` returns the words of
any candidate whose extension is `v` at `o`. -/
theorem extractAt_of_chain {μ R A : ℕ} {W : Word} {p : ℕ → List (Option E)} {k T : ℕ}
    {o : List E} {v : E} (hk : k ≤ T) (h0 : p 0 = List.replicate μ none)
    (hT : p T = o.map some)
    (hcoll : ∀ t < k, ∀ q ∈ Candidates μ R A W, ∀ q' ∈ Candidates μ R A W,
      ¬ AgreeOn q q' (p t) → ¬ AgreeOn q q' (p (t + 1)))
    (hfit : ∀ t, k ≤ t → t < T → ∀ q ∈ Candidates μ R A W,
      ¬ FitsOn q (p t) v → ¬ FitsOn q (p (t + 1)) v)
    {q : Column μ} (hq : q ∈ Candidates μ R A W) (hv : stackAt q o = v) :
    extractAt μ R A W (p k) v = some q.values := by
  obtain ⟨hqk, huniq⟩ := unique_fit_of_chain hk h0 hT hcoll hfit hq hv
  exact extractAt_eq_some (Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨hq, hqk⟩, fun q' hq' ↦ huniq q' hq'.1 hq'.2⟩)

/-- **The extractor is correct given the static condition**, along a sequence of partial points:
along `p 0, …, p T` from the unknown point to the out-of-domain point `o`, if no step makes two
candidates of `W` agree that did not and no step from `k` on makes a candidate fit `oodValue` that
did not, and some candidate satisfies the claim and the out-of-domain claim, the extractor at
step `k` returns words of which the claim holds. -/
theorem extractAt_of_static {shape : Shape} {W : Word} {claim : PcsClaim shape.n}
    {p : ℕ → List (Option E)} {k T : ℕ} {o : List E} {oodValue : E} (hk : k ≤ T)
    (h0 : p 0 = List.replicate shape.n none) (hT : p T = o.map some)
    (hcoll : ∀ t < k, ∀ q ∈ Candidates shape.n shape.logInvRate (thr0 shape) W,
      ∀ q' ∈ Candidates shape.n shape.logInvRate (thr0 shape) W,
        ¬ AgreeOn q q' (p t) → ¬ AgreeOn q q' (p (t + 1)))
    (hfit : ∀ t, k ≤ t → t < T → ∀ q ∈ Candidates shape.n shape.logInvRate (thr0 shape) W,
      ¬ FitsOn q (p t) oodValue → ¬ FitsOn q (p (t + 1)) oodValue)
    (hst : Static shape W claim.point.toList o claim.value oodValue) :
    ∃ words, extractAt shape.n shape.logInvRate (thr0 shape) W (p k) oodValue = some words ∧
      claim.Holds words := by
  obtain ⟨q, hq, hclaim, hood⟩ := hst
  exact ⟨q.values, extractAt_of_chain hk h0 hT hcoll hfit hq hood,
    PcsClaim.holds_of_stackClaim hclaim⟩

/-! ## The extractor on hash answers -/

/-- The Keccak-256 answers among hash answers: at a message, the first 256 bits of the answer at
the message followed by Keccak-256's suffix byte. -/
def keccakOf (answers : Bytes → Option Digest320) : Bytes → Option Digest256 :=
  fun x ↦ (answers (x ++ [keccakTag])).map truncate256

/-- **The out-of-domain point of a root as far as hash answers know it.** -/
def pointOf (answers : Bytes → Option Digest320) (n : ℕ) (root : Digest320) : List (Option E) :=
  partialPoint (keccakOf answers) n root

/-- **A reading of the committed word**: the word of a shape under a root, read off hash
answers. -/
abbrev WordReading : Type := (Bytes → Option Digest320) → Shape → Digest320 → Word

variable (rd : WordReading)

/-- **The extractor on hash answers**, for a reading `rd` of the committed word: `extractAt` on
the word under the commitment's root, at level `0`'s threshold, and on the out-of-domain point as
far as the answers know it. -/
noncomputable def extractOn (shape : Shape) (commitment : Commitment)
    (answers : Bytes → Option Digest320) : Option (Vector K (2 ^ shape.n)) :=
  extractAt shape.n shape.logInvRate (thr0 shape) (rd answers shape commitment.root)
    (pointOf answers shape.n commitment.root) commitment.oodValue

/-- **The word under a root**: the word the Merkle tree of level `0` commits to under the
SHAKE256-320 answers (the engine's `Compile.Rom.extract`), `2^(n - 6 + ν_0)` leaves of `2^6`
words. -/
noncomputable def wordUnder : WordReading := fun answers shape root ↦
  Rom.extract (fun x ↦ answers (x ++ [shakeTag])) root (rootHeight shape) (2 ^ laneBits)

/-! ## The events -/

/-- The out-of-domain point of a root as far as a log answers it. -/
abbrev pointAt (ℓ : Rom.Log 5) (n : ℕ) (root : Digest320) : List (Option E) :=
  pointOf (Rom.lookL ℓ) n root

/-- The candidates, at level `0`'s threshold, of the word of a shape under a root at a log. -/
noncomputable abbrev candsAt (ℓ : Rom.Log 5) (shape : Shape) (root : Digest320) :
    Set (Column shape.n) :=
  Candidates shape.n shape.logInvRate (thr0 shape) (rd (Rom.lookL ℓ) shape root)

/-- **(iii) The root is hit**: an entry from position `k` on is a hash answer equal to `root`. -/
def RootHit (root : Digest320) (k : ℕ) (ℓ : Rom.Log 5) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧ ∃ x, ℓ[j] = .inl (x, root)

/-- A fresh entry appended to `ℓ` makes two candidates collide: it answers coordinate `b` of the
out-of-domain point of a root at a valid `n`, and two candidates of the word under that root (at
`ℓ`) that did not agree on the point as far as `ℓ` knows it agree on it as far as `ℓ` and the
entry know it. -/
def CollStep (logInvRate : ℕ) (ℓ : Rom.Log 5) : Rom.Entry 5 → Prop
  | .inl (x, u) => ∃ (n : ℕ) (root : Digest320) (b : ℕ),
      Shape.Valid ⟨n, logInvRate⟩ ∧ b < n ∧ x = oodInput n root b ++ [keccakTag] ∧
      ∃ q ∈ candsAt rd ℓ ⟨n, logInvRate⟩ root, ∃ q' ∈ candsAt rd ℓ ⟨n, logInvRate⟩ root,
        ¬ AgreeOn q q' (pointAt ℓ n root) ∧ AgreeOn q q' (pointAt (ℓ ++ [.inl (x, u)]) n root)
  | .inr _ => False

/-- **(iv) An out-of-domain collision**: some entry `CollStep`s the entries before it. -/
def OodColl (logInvRate : ℕ) (ℓ : Rom.Log 5) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), CollStep rd logInvRate (ℓ.take j) ℓ[j]

/-- A fresh entry appended to `ℓ` makes a stack of `S` fit the committed value: it answers
coordinate `b` of the commitment's out-of-domain point, and some stack of `S` that did not fit the
value on the point as far as `ℓ` knows it fits it as far as `ℓ` and the entry know it. -/
def FitStep (shape : Shape) (commitment : Commitment) (S : Set (Column shape.n)) (ℓ : Rom.Log 5) :
    Rom.Entry 5 → Prop
  | .inl (x, u) => ∃ b, b < shape.n ∧ x = oodInput shape.n commitment.root b ++ [keccakTag] ∧
      ∃ q ∈ S, ¬ FitsOn q (pointAt ℓ shape.n commitment.root) commitment.oodValue ∧
        FitsOn q (pointAt (ℓ ++ [.inl (x, u)]) shape.n commitment.root) commitment.oodValue
  | .inr _ => False

/-- **(v) A non-constant fit**, at a valid shape: an entry from position `k` on `FitStep`s the
entries before it, for the candidates of the word under the commitment's root at `k`. -/
def NonConstFit (shape : Shape) (commitment : Commitment) (k : ℕ) (ℓ : Rom.Log 5) : Prop :=
  shape.Valid ∧ ∃ (j : ℕ) (hj : j < ℓ.length), k ≤ j ∧
    FitStep shape commitment (candsAt rd (ℓ.take k) shape commitment.root) (ℓ.take j) ℓ[j]

/-! ## The point along a log -/

/-- The Keccak-256 answers after a hash entry. -/
theorem keccakOf_append_inl (ℓ : Rom.Log 5) (x : Bytes) (u : Digest320) (y : Bytes) :
    keccakOf (Rom.lookL (ℓ ++ [.inl (x, u)])) y =
      (keccakOf (Rom.lookL ℓ) y).or
        (if x = y ++ [keccakTag] then some (truncate256 u) else none) := by
  simp only [keccakOf, Rom.lookL_append, Rom.lookL_inl]
  cases Rom.lookL ℓ (y ++ [keccakTag]) <;> split <;> rfl

/-- The Keccak-256 answers after a permutation entry. -/
theorem keccakOf_append_inr (ℓ : Rom.Log 5) (e : KeccakState × KeccakState) :
    keccakOf (Rom.lookL (ℓ ++ [.inr e])) = keccakOf (Rom.lookL ℓ) := by
  funext y
  simp only [keccakOf, Rom.lookL_append, Rom.lookL_inr, Option.or_none]

/-- The point no entry answers. -/
theorem pointAt_nil (n : ℕ) (root : Digest320) :
    pointAt [] n root = List.replicate n none :=
  partialPoint_none n root

/-- The prefix of length `t + 1` is the prefix of length `t` and entry `t`. -/
theorem take_succ_eq {ℓ : Rom.Log 5} {t : ℕ} (ht : t < ℓ.length) :
    ℓ.take (t + 1) = ℓ.take t ++ [ℓ[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some]

/-- **The partial point changes only at an answer to one of its coordinates.** -/
theorem pointAt_take_succ {ℓ : Rom.Log 5} {n : ℕ} {root : Digest320} {t : ℕ}
    (hne : pointAt (ℓ.take (t + 1)) n root ≠ pointAt (ℓ.take t) n root) :
    ∃ (ht : t < ℓ.length) (u : Digest320) (b : ℕ),
      b < n ∧ ℓ[t] = .inl (oodInput n root b ++ [keccakTag], u) := by
  by_cases ht : t < ℓ.length
  · refine ⟨ht, ?_⟩
    rw [take_succ_eq ht] at hne
    by_contra hno
    apply hne
    rcases he : ℓ[t] with ⟨x, u⟩ | e
    · simp only [pointAt, pointOf, partialPoint]
      refine List.map_congr_left fun b hb ↦ ?_
      rw [keccakOf_append_inl]
      have hx : x ≠ oodInput n root b ++ [keccakTag] :=
        fun hx ↦ hno ⟨u, b, List.mem_range.mp hb, by rw [he, hx]⟩
      simp [hx]
    · simp only [pointAt, pointOf, keccakOf_append_inr]
  · exact absurd (by rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)])
      hne

/-- **A fresh coordinate answer sets that coordinate of the partial point**, for `n < 256`. -/
theorem pointAt_append_fresh {ℓ : Rom.Log 5} {n : ℕ} {root : Digest320} {b : ℕ} (hn : n < 256)
    (hb : b < n) (hfresh : Rom.lookL ℓ (oodInput n root b ++ [keccakTag]) = none)
    (u : Digest320) :
    pointAt (ℓ ++ [.inl (oodInput n root b ++ [keccakTag], u)]) n root =
      (pointAt ℓ n root).set b (some (coordinateOf u)) := by
  show partialPoint _ n root =
    (partialPoint (keccakOf (Rom.lookL ℓ)) n root).set b (some (oodCoordinate (truncate256 u)))
  rw [← partialPoint_update hn hb (truncate256 u)]
  congr 1
  funext y
  rw [keccakOf_append_inl]
  by_cases hy : y = oodInput n root b
  · subst hy
    simp [keccakOf, hfresh]
  · have hne : oodInput n root b ++ [keccakTag] ≠ y ++ [keccakTag] :=
      fun h ↦ hy (List.append_cancel_right h).symm
    simp [hy, hne]

/-- An unanswered coordinate is unknown at the log. -/
theorem pointAt_getElem?_fresh {ℓ : Rom.Log 5} {n : ℕ} {root : Digest320} {b : ℕ} (hb : b < n)
    (hfresh : Rom.lookL ℓ (oodInput n root b ++ [keccakTag]) = none) :
    (pointAt ℓ n root)[b]? = some none :=
  partialPoint_getElem?_fresh hb (by simp [keccakOf, hfresh])

/-- A valid shape has fewer than `256` variables. -/
theorem Shape.Valid.n_lt {shape : Shape} (h : shape.Valid) : shape.n < 256 := by
  have := h.2.1
  simp only [maxVariables] at this
  omega

end LeanPcs

end
