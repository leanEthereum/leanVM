/-
  Snark.FiatShamir.Rpm.Cost

  The permutation calls of the leanVM verifier and of the honest prover: every Keccak-256 input
  has at most `2^37 + 9` bytes, so every query costs at most `2^30` permutation calls.
-/

module

public import Common.RoundByRound.Prog
public import Common.RoundByRound.Strategy
public import Common.Statement.Field
public import Common.Statement.Sumcheck
public import Common.Statement.Verifier.RoundByRound
public import Common.Statement.Verifier.Script
public import Common.Statement.Verifier.Transcript
public import Snark.FiatShamir.Compile.Rom.Extract
public import Snark.FiatShamir.Compile.Rom.Prover
public import Snark.FiatShamir.KeccakHash
public import Snark.Statement.Prover.Run
import Common.Transfer
import Common.Statement.Fast.Keccak
import FastFields.QuadExt
import FastFields.FieldWords
import Common.Prob
public import Snark.FiatShamir.WithHash
import Common.ByteArray
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.Polynomial.FrobeniusContraction
public import ArkLib.Data.Polynomial.ResultantDegree
public import ArkLib.Data.Polynomial.UniversalHenselNumerator
public import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

@[expose] public section

/-!
# The permutation calls of the verifier and the honest prover

In the random-permutation model a Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1` calls of the
permutation, one per block of the padded message, and a direct permutation call costs one
(`hashBlocks`). Every hash the verifier and the honest prover compute has at most `2^37 + 9`
bytes (`Short`): the IV's preimage (the `9`-byte version tag, then the bytecode, `16 · 2^logSize`
words of `8` bytes, `logSize ≤ 30`), Merkle nodes (`64` bytes) and Merkle leaves (`8 · width`
bytes, every commitment of the leanVM verifier program having width at most `192`, `WidthsLE`).
So every query costs at most `⌊(2^37 + 9) / 136⌋ + 1 ≤ 2^30` calls, and a computation of `N`
queries at most `N · 2^30` (`isWeightBound_of_isTotalQueryBound`). For leanVM the honest prover of
any strategy committing well-shaped words, then the verifier, make at most
`completenessPermCalls fuel` permutation calls (`isWeightBound_romHonest`).
-/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd
open LeanVM.Prover (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash searchM findNonceM)
open OracleComp OracleSpec

/-- The permutation calls of a query: a Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1`
(one per block of the padded message), a permutation one. -/
def hashBlocks : KeccakCalls.Domain → ℕ
  | .inl x => x.length / 136 + 1
  | .inr _ => 1

/-- A short query: a hash of at most `2^37 + 9` bytes, or a permutation. -/
def Short : KeccakCalls.Domain → Prop
  | .inl x => x.length ≤ 2 ^ 37 + 9
  | .inr _ => True

/-- A short query costs at most `2^30` permutation calls. -/
theorem hashBlocks_le_of_short {t : KeccakCalls.Domain} (h : Short t) : hashBlocks t ≤ 2 ^ 30 := by
  rcases t with x | s
  · simp only [Short] at h
    simp only [hashBlocks]
    omega
  · simp [hashBlocks]

/-! ## Weights from counts -/

/-- **A count bound and a per-query weight bound give a weight bound.** -/
theorem isWeightBound_of_isTotalQueryBound {ι : Type} {spec : OracleSpec ι} {α : Type}
    (w : ι → ℕ) (B : ℕ) {X : OracleComp spec α} {N : ℕ} (hN : IsTotalQueryBound X N)
    (hX : AllQueriesSatisfy X fun t ↦ w t ≤ B) : Common.QueryCostAtMost X w (N * B) := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at hN
    rw [allQueriesSatisfy_query_bind_iff] at hX
    rw [Common.isWeightBound_query_bind_iff]
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 := hX.1
    refine ⟨by rw [Nat.succ_mul]; omega, fun u ↦ (ih u (hN.2 u) (hX.2 u)).mono ?_⟩
    rw [Nat.succ_mul, Nat.add_sub_cancel]
    omega

/-! ## Short queries -/

theorem allQ_queryF (s : KeccakState) : AllQueriesSatisfy (callKeccakF1600 s) Short :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inr s) Short).mpr trivial

theorem allQ_queryH {x : Bytes} (hx : x.length ≤ 2 ^ 37 + 9) :
    AllQueriesSatisfy (callKeccak256 x) Short :=
  (allQueriesSatisfy_query_iff (spec := KeccakCalls) (.inl x) Short).mpr hx

theorem allQ_queryH₀ {x : Bytes} (hx : x.length ≤ 2 ^ 37) : AllQueriesSatisfy (callKeccak256 x) Short :=
  allQ_queryH (hx.trans (Nat.le_add_right _ _))

theorem allQ_pure {α : Type} (a : α) : AllQueriesSatisfy (pure a : OracleComp KeccakCalls α) Short :=
  allQueriesSatisfy_pure _ _

theorem flatMap_kBytes_length (l : List K) : (l.flatMap K.toBytes).length = 8 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, kBytes_length, ih]; ring

theorem pair_length (a b : Digest256) : (digestBytes a ++ digestBytes b).length ≤ 2 ^ 37 := by
  simp [digestBytes_length]

/-! ## The widths of the commitments -/

/-- Every commitment of a program has width at most `W`. -/
def WidthsLE (W : ℕ) {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, WidthsLE W (k x)
  | .sample k => ∀ x, WidthsLE W (k x)
  | .grind _ k => WidthsLE W k
  | .commit _ w k => w ≤ W ∧ WidthsLE W k
  | .query _ _ k => ∀ rows, WidthsLE W (k rows)

namespace WidthsLE

variable {W : ℕ} {α β : Type}

theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : WidthsLE W p) (hf : ∀ a,
    WidthsLE W (f a)) :
    WidthsLE W (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

theorem seq {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : WidthsLE W p) (hf : ∀ a,
    WidthsLE W (f a)) :
    WidthsLE W (p >>= f) :=
  bind hp hf

theorem fail : WidthsLE W (VerifierProgram.fail : VerifierProgram α) := trivial

/-- An opening commits nothing. -/
theorem queryP (i : ℕ) (ps : List ℕ) : WidthsLE W (VerifierProgram.queryOpenings i ps) :=
  fun _ ↦ trivial

theorem commitP {ht w : ℕ} (hw : w ≤ W) : WidthsLE W (VerifierProgram.readCommitment ht w) := ⟨hw,
    trivial⟩

/-- A pure step that may fail, then a continuation at its value. -/
theorem liftOption_seq {o : Option α} {f : α → VerifierProgram β} (hf : ∀ a, o = some a → WidthsLE W
    (f a)) :
    WidthsLE W (liftOption o >>= f) := by
  cases o with
  | none => trivial
  | some a => exact hf a rfl

end WidthsLE

/-- The width bound of the leanVM verifier program's commitments: `2 · 2^6`, the two limbs of a
level's folded lanes. -/
def maxWidth : ℕ := 128

theorem two_pow_le {f : ℕ} (h : f ≤ 6) : 2 * 2 ^ f ≤ maxWidth := by
  have : 2 ^ f ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h
  unfold maxWidth; omega

theorem pow_le {f : ℕ} (h : f ≤ 6) : 2 ^ f ≤ maxWidth := by
  have : 2 ^ f ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) h
  unfold maxWidth; omega

/-! ## The verifier's queries -/

section Verifier

theorem allQ_duplex (sp : Sponge) : AllQueriesSatisfy (duplex callKeccakF1600 sp) Short :=
  allQueriesSatisfy_bind (allQ_queryF _) fun _ ↦ allQ_pure _

theorem allQ_absorb (sp : Sponge) (x : E) (tag : ℕ) :
    AllQueriesSatisfy (Compile.absorb callKeccakF1600 sp x tag) Short := by
  unfold Compile.absorb
  split
  · exact allQueriesSatisfy_bind (allQ_duplex sp) fun _ ↦ allQ_pure _
  · exact allQueriesSatisfy_bind (allQ_pure _) fun _ ↦ allQ_pure _

theorem allQ_squeeze (sp : Sponge) : AllQueriesSatisfy (squeeze callKeccakF1600 sp) Short := by
  unfold squeeze
  split
  · exact allQ_pure _
  · exact allQueriesSatisfy_bind (allQ_duplex sp) fun _ ↦ allQ_pure _

theorem allQ_absorbNonce (sp : Sponge) (n : E) :
    AllQueriesSatisfy (absorbNonce callKeccakF1600 sp n) Short :=
  allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
    allQueriesSatisfy_bind (allQ_duplex _) fun _ ↦ allQ_pure _

theorem allQ_climb : ∀ (node : Digest256) (q : ℕ) (ss : List Digest256),
    AllQueriesSatisfy (climbWithHash callKeccak256 node q ss) Short
  | _, _, [] => allQueriesSatisfy_pure _ _
  | node, q, s :: ss => by
    simp only [climbWithHash]
    split <;>
      exact allQueriesSatisfy_bind (allQ_queryH₀ (pair_length _ _)) fun _ ↦ allQ_climb _ _ ss

theorem allQ_openOne (root : Digest256) (height width q : ℕ) (o : Opening)
    (hw : width ≤ maxWidth) : AllQueriesSatisfy (openOneWithHash callKeccak256 root height width q o) Short := by
  unfold openOneWithHash
  split
  · rename_i h
    refine allQueriesSatisfy_bind (allQ_queryH ?_) fun _ ↦
      allQueriesSatisfy_bind (allQ_climb _ _ _) fun _ ↦ allQueriesSatisfy_pure _ _
    rw [flatMap_kBytes_length, h.1]
    unfold maxWidth at hw
    omega
  · exact allQueriesSatisfy_pure _ _

theorem allQ_openAll (root : Digest256) (height width : ℕ) (hw : width ≤ maxWidth) :
    ∀ (ps : List ℕ) (os : List Opening),
      AllQueriesSatisfy (openAllWithHash callKeccak256 root height width ps os) Short
  | [], _ => allQueriesSatisfy_pure _ _
  | _ :: _, [] => allQueriesSatisfy_pure _ _
  | q :: qs, o :: os => by
    simp only [openAllWithHash]
    refine allQueriesSatisfy_bind (allQ_openOne _ _ _ _ _ hw) fun b ↦ ?_
    split
    · exact allQueriesSatisfy_bind (allQ_openAll root height width hw qs os) fun _ ↦ allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

theorem allQ_openPhase (root : Digest256) (height width : ℕ) (hw : width ≤ maxWidth) (ps : List ℕ)
    (phase : List Opening) :
    AllQueriesSatisfy (openPhaseWithHash callKeccak256 root height width ps phase) Short := by
  unfold openPhaseWithHash
  split
  · exact allQueriesSatisfy_bind (allQ_openAll root height width hw ps phase) fun _ ↦ by
      split <;> exact allQueriesSatisfy_pure _ _
  · exact allQueriesSatisfy_pure _ _

theorem allQ_run {α : Type} : ∀ (P : VerifierProgram α) (s : VerifierProgramState), WidthsLE
    maxWidth P →
    (∀ r ∈ s.roots, r.2.2 ≤ maxWidth) → AllQueriesSatisfy (Compile.runWithHash callKeccak256 callKeccakF1600 P s) Short
  | .ret _, _, _, _ => allQueriesSatisfy_pure _ _
  | .fail, _, _, _ => allQueriesSatisfy_pure _ _
  | .read k, s, hP, hr => by
    simp only [Compile.runWithHash]
    split
    · exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp ↦ allQ_run _ _ (hP _) hr
    · exact allQueriesSatisfy_pure _ _
  | .sample k, s, hP, hr => by
    simp only [Compile.runWithHash]
    refine allQueriesSatisfy_bind (allQ_squeeze _) fun r ↦ ?_
    obtain ⟨c, sp⟩ := r
    exact allQ_run _ _ (hP _) hr
  | .grind bits k, s, hP, hr => by
    simp only [Compile.runWithHash]
    split
    · refine allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦ ?_
      obtain ⟨c, sp'⟩ := r
      split
      · exact allQ_run _ _ hP hr
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | .commit height width k, s, hP, hr => by
    simp only [Compile.runWithHash]
    split
    · refine allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp ↦
        allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp' ↦ ?_
      refine allQ_run _ _ hP.2 fun r hr' ↦ ?_
      rcases List.mem_append.mp hr' with h | h
      · exact hr r h
      · simp only [List.mem_singleton] at h
        subst h
        exact hP.1
    · exact allQueriesSatisfy_pure _ _
  | .query i ps k, s, hP, hr => by
    simp only [Compile.runWithHash]
    split
    · rename_i root height width phase rest hi _
      refine allQueriesSatisfy_bind (allQ_openPhase root height width
        (hr _ (List.mem_of_getElem? hi)) ps phase) fun o ↦ ?_
      split
      · exact allQ_run _ _ (hP _) hr
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

theorem allQ_runProof (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) (hP : WidthsLE
    maxWidth P) :
    AllQueriesSatisfy (runProofWithHash callKeccak256 callKeccakF1600 P seed π) Short := by
  unfold runProofWithHash
  refine allQueriesSatisfy_bind (allQ_run P _ hP fun r hr ↦ by simp at hr) fun o ↦ ?_
  split <;> exact allQueriesSatisfy_pure _ _

theorem allQ_hsRun : ∀ (fs : List (List Digest256 → Bytes)) (ds : List Digest256),
    (∀ f ∈ fs, ∀ ds, (f ds).length ≤ 2 ^ 37 + 9) →
      AllQueriesSatisfy (Seed.hsRun callKeccak256 fs ds) Short
  | [], _, _ => allQueriesSatisfy_pure _ _
  | f :: fs, ds, h => by
    simp only [Seed.hsRun]
    exact allQueriesSatisfy_bind (allQ_queryH (h f (by simp) ds)) fun d ↦
      allQ_hsRun fs _ fun g hg ↦ h g (List.mem_cons_of_mem _ hg)

end Verifier

/-! ## The honest prover's queries -/

section Prover

theorem allQ_mapM {β γ : Type} (f : β → OracleComp KeccakCalls γ) :
    ∀ l : List β, (∀ a ∈ l, AllQueriesSatisfy (f a) Short) →
      AllQueriesSatisfy (l.mapM f) Short
  | [], _ => by rw [List.mapM_nil]; exact allQ_pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (h a (by simp)) fun b ↦
      allQueriesSatisfy_bind (allQ_mapM f l fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha'))
        fun _ ↦ allQ_pure _

theorem allQ_arrayMapM {β γ : Type} (f : β → OracleComp KeccakCalls γ) (xs : Array β)
    (h : ∀ a ∈ xs.toList, AllQueriesSatisfy (f a) Short) :
    AllQueriesSatisfy (xs.mapM f) Short := by
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind (allQ_mapM f _ h) fun _ ↦ allQ_pure _

theorem allQ_parentsM (level : Array Digest256) (n : ℕ) :
    AllQueriesSatisfy (parentsWithHash callKeccak256 level n) Short :=
  allQ_arrayMapM _ _ fun _ _ ↦ allQ_queryH₀ (pair_length _ _)

theorem allQ_levelsM : ∀ (k : ℕ) (level : Array Digest256),
    AllQueriesSatisfy (levelsWithHash callKeccak256 k level) Short
  | 0, _ => allQ_pure _
  | k + 1, level => by
    simp only [levelsWithHash]
    exact allQueriesSatisfy_bind (allQ_parentsM _ _) fun _ ↦
      allQueriesSatisfy_bind (allQ_levelsM k _) fun _ ↦ allQ_pure _

/-- Rows of at most `maxWidth` words. -/
def RowsLE (word : Word) : Prop := ∀ p, (word p).length ≤ maxWidth

theorem row_length {word : Word} (hw : RowsLE word) (p : ℕ) :
    ((word p).flatMap K.toBytes).length ≤ 2 ^ 37 := by
  rw [flatMap_kBytes_length]
  have := hw p
  unfold maxWidth at this
  omega

theorem allQ_leafDigestsM (height : ℕ) {word : Word} (hw : RowsLE word) :
    AllQueriesSatisfy (leafDigestsWithHash callKeccak256 height word) Short :=
  allQ_arrayMapM _ _ fun i _ ↦ allQ_queryH₀ (row_length hw i)

theorem allQ_searchM (bits : ℕ) (o : Bool) (sp : Sponge) :
    ∀ (count n : ℕ), AllQueriesSatisfy (searchM callKeccakF1600 bits o sp n count) Short
  | 0, _ => allQ_pure _
  | count + 1, n => by
    simp only [searchM]
    refine allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦ ?_
    split
    · exact allQ_pure _
    · exact allQ_searchM bits o sp count (n + 1)

theorem allQ_findNonceM (bits : ℕ) (o : Bool) (sp : Sponge) (fuel : ℕ) :
    AllQueriesSatisfy (findNonceM callKeccakF1600 bits o sp fuel) Short := by
  unfold findNonceM
  exact allQ_searchM _ _ _ _ _

/-- **Locality**: the words a strategy commits along the run from `h` depend on the challenges
only at the histories extending `h`. -/
theorem shapedFrom_congr (S : Strategy) {chal₁ chal₂ : List Ev → E} {α : Type} :
    ∀ (P : VerifierProgram α) (h : List Ev), (∀ h', h <+: h' → chal₁ h' = chal₂ h') →
      (S.ShapedFrom chal₁ P h ↔ S.ShapedFrom chal₂ P h)
  | .ret _, _, _ => Iff.rfl
  | .fail, _, _ => Iff.rfl
  | .read k, h, hc => by
    simp only [Strategy.ShapedFrom]
    exact shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
  | .sample k, h, hc => by
    simp only [Strategy.ShapedFrom]
    rw [hc h (List.prefix_refl h)]
    exact shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
  | .grind _ k, h, hc => by
    simp only [Strategy.ShapedFrom]
    exact shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
  | .commit _ _ k, h, hc => by
    simp only [Strategy.ShapedFrom]
    exact and_congr_right fun _ ↦
      shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
  | .query i ps k, h, hc => by
    simp only [Strategy.ShapedFrom]
    split
    · exact shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
    · exact Iff.rfl

/-- After a sample, the run from the extended history is shaped for every challenge. -/
theorem shaped_sample (S : Strategy) {α : Type} {k : E → VerifierProgram α} {h : List Ev}
    (hG : ∀ chal, S.ShapedFrom chal (.sample k) h) (c : E) (chal : List Ev → E) :
    S.ShapedFrom chal (k c) (h ++ [Ev.sample c]) := by
  classical
  let chal' : List Ev → E := fun h' ↦ if h' = h then c else chal h'
  have h1 := hG chal'
  simp only [Strategy.ShapedFrom] at h1
  have hc : chal' h = c := by simp [chal']
  rw [hc] at h1
  refine (shapedFrom_congr S _ _ fun h' hh' ↦ ?_).mp h1
  have hne : h' ≠ h := by
    rintro rfl
    have := hh'.length_le
    simp at this
  simp [chal', hne]

/-- Every word committed in a history has rows of at most `maxWidth` words. -/
def HistOK (h : List Ev) : Prop := ∀ c ∈ commits h, RowsLE c.2.2

theorem histOK_append_of_nil {h : List Ev} (e : Ev) (he : commits [e] = []) (hh : HistOK h) :
    HistOK (h ++ [e]) := by
  intro c hc
  rw [commits_append, he, List.append_nil] at hc
  exact hh c hc

/-- The trees the prover carries are those of the history's commitments: the same heights and
words, in order. -/
def TreesOK (cs : List Tree) (h : List Ev) : Prop :=
  cs.map (fun t ↦ (t.height, t.word)) = (commits h).map fun c ↦ (c.1, c.2.2)

theorem treesOK_append_of_nil {cs : List Tree} {h : List Ev} (e : Ev) (he : commits [e] = [])
    (hT : TreesOK cs h) : TreesOK cs (h ++ [e]) := by
  unfold TreesOK
  rw [commits_append, he, List.append_nil]
  exact hT

theorem treesOK_commit {cs : List Tree} {h : List Ev} (hT : TreesOK cs h) (ht w : ℕ) (W : Word)
    (lv : Array (Array Digest256)) : TreesOK (cs ++ [⟨ht, W, lv⟩]) (h ++ [Ev.commit ht w W]) := by
  unfold TreesOK at hT ⊢
  rw [commits_append, List.map_append, List.map_append, hT]
  rfl

/-- An opening the prover reads off a tree is the history's answer. -/
theorem answer_of_treesOK {cs : List Tree} {h : List Ev} (hT : TreesOK cs h) {i : ℕ}
    {tree : Tree} (hc : cs[i]? = some tree) (ps : List ℕ) :
    answer h i ps = some (ps.map fun q ↦ tree.word (q % 2 ^ tree.height)) := by
  have e := congrArg (·[i]?) hT
  simp only [List.getElem?_map, hc, Option.map_some] at e
  unfold answer
  rcases hci : (commits h)[i]? with _ | ⟨a, b, c⟩
  · rw [hci] at e
    cases e
  · rw [hci] at e
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rfl

theorem allQ_proveFromM (S : Strategy) (fuel : ℕ) {α : Type} :
    ∀ (P : VerifierProgram α) (sp : Sponge) (h : List Ev) (cs : List Tree), WidthsLE maxWidth P →
      (∀ chal, S.ShapedFrom chal P h) → HistOK h → TreesOK cs h →
      AllQueriesSatisfy (proveFromM callKeccak256 callKeccakF1600 S fuel P sp h cs) Short
  | .ret _, _, _, _, _, _, _, _ => allQ_pure _
  | .fail, _, _, _, _, _, _, _ => allQ_pure _
  | .read k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM]
    exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp' ↦
      allQueriesSatisfy_bind (allQ_proveFromM S fuel _ sp' _ cs (hP _) (fun chal ↦ hG chal)
        (histOK_append_of_nil _ rfl hh) (treesOK_append_of_nil _ rfl hT)) fun _ ↦ allQ_pure _
  | .sample k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM]
    exact allQueriesSatisfy_bind (allQ_squeeze _) fun r ↦
      allQ_proveFromM S fuel _ r.2 _ cs (hP _) (shaped_sample S hG r.1)
        (histOK_append_of_nil _ rfl hh) (treesOK_append_of_nil _ rfl hT)
  | .grind bits k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM]
    refine allQueriesSatisfy_bind (allQ_findNonceM _ _ _ _) fun o ↦ ?_
    split
    · exact allQ_pure _
    · exact allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦
        allQueriesSatisfy_bind (allQ_proveFromM S fuel k r.2 _ cs hP (fun chal ↦ hG chal)
          (histOK_append_of_nil _ rfl hh) (treesOK_append_of_nil _ rfl hT)) fun _ ↦ allQ_pure _
  | .commit ht w k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM, buildTreeWithHash, bind_assoc, pure_bind]
    have hs : WellShaped w (S.word h) := (hG fun _ ↦ 0).1
    have hrows : RowsLE (S.word h) := fun p ↦ (hs p).symm ▸ hP.1
    have hh' : HistOK (h ++ [Ev.commit ht w (S.word h)]) := by
      intro c hc
      rw [commits_append] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hh c hc
      · simp only [commits, List.mem_singleton] at hc
        subst hc
        exact hrows
    exact allQueriesSatisfy_bind (allQ_leafDigestsM _ hrows) fun _ ↦
      allQueriesSatisfy_bind (allQ_levelsM _ _) fun lv ↦
      allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
        allQueriesSatisfy_bind (allQ_absorb _ _ _) fun _ ↦
          allQueriesSatisfy_bind (allQ_proveFromM S fuel k _ _ _ hP.2 (fun chal ↦ (hG chal).2)
            hh' (treesOK_commit hT ht w (S.word h) lv.toArray)) fun _ ↦ allQ_pure _
  | .query i ps k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM]
    split
    · exact allQ_pure _
    · rename_i tree hi
      have ha := answer_of_treesOK hT hi ps
      have hG' : ∀ chal, S.ShapedFrom chal (k (ps.map fun q ↦ tree.word (q % 2 ^ tree.height)))
          (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) := fun chal ↦ by
        have := hG chal
        simp only [Strategy.ShapedFrom, ha] at this
        exact this
      exact allQueriesSatisfy_bind (allQ_proveFromM S fuel _ sp _ cs (hP _) hG'
          (histOK_append_of_nil _ rfl hh) (treesOK_append_of_nil _ rfl hT)) fun _ ↦ allQ_pure _

theorem allQ_proveM (P : VerifierProgram Bool) (S : Strategy) (seed : KeccakState) (fuel : ℕ)
    (hP : WidthsLE maxWidth P) (hs : ∀ chal, shapedI P S chal) :
    AllQueriesSatisfy (proveM callKeccak256 callKeccakF1600 P S seed fuel) Short :=
  allQueriesSatisfy_bind (allQ_proveFromM S fuel P _ [] [] hP hs
    (fun _ hc ↦ by simp [commits] at hc) rfl) fun _ ↦ allQ_pure _

end Prover

end LeanVM.Rpm

end
