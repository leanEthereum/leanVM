/-
  Snark.RpmVcv.Cost

  The permutation calls of the compiled verifier and of the honest prover: every Keccak-256 input
  has at most `2^37 + 9` bytes, so every query costs at most `2^30` permutation calls.
-/

module

public import Iop.RoundByRound.Prog
public import Iop.RoundByRound.Strategy
public import Spec.Common.Field
public import Spec.Iop.Sumcheck
public import Spec.Iop.Verifier.Interact
public import Theory.Iop.Verifier.RoundByRound
public import Spec.Iop.Verifier.Script
public import Spec.Iop.Verifier.Program
public import Snark.Rom.Extract
public import Snark.Rom.Prover
public import Snark.Sponge.KeccakHash
public import Spec.Snark.Prover.Run
public import Snark.Sponge.WithHash
import Common.ByteArray
public import Snark.Rom.Complete
import Mathlib.Tactic.Basify
import Common.QueryCost
import Mathlib.Tactic.ReduceModChar
import VCVio.EvalDist.Monad.Basic

@[expose] public section

/-!
# The permutation calls of the verifier and the honest prover

In the random-permutation model a Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1` calls of the
permutation, one per block of the padded message, and a direct permutation call costs one
(`hashBlocks`). Every hash the verifier and the honest prover compute has at most `2^37 + 9`
bytes (`Short`): the IV's preimage (the `9`-byte version tag, then the bytecode, `16 · 2^logSize`
words of `8` bytes, `logSize ≤ 30`), Merkle nodes (`64` bytes) and Merkle leaves (at most
`8 · (width + row)` bytes, every commitment of the verifier program having width at most
`maxWidth`, `WidthsLE`, and rows of at most `64` words, `VerifierProgram.Costs`).
So every query costs at most `⌊(2^37 + 9) / 136⌋ + 1 ≤ 2^30` calls, and a computation of `N`
queries at most `N · 2^30` (`isWeightBound_of_isTotalQueryBound`). The honest prover of any
strategy committing well-shaped words, then the verifier, make at most
`fsCompletenessCalls height n fuel · 2^30` permutation calls (`isWeightBound_honestVerifier`).
-/

namespace Snark.RpmVcv

open Common.Parameters Common Common.Transcript Iop
open Snark.Rom Common.KeccakHash Snark.KeccakHash
open Snark.Prover (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash searchM findNonceM)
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
  | .commit _ w _ k => w ≤ W ∧ WidthsLE W k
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
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

theorem seq {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : WidthsLE W p) (hf : ∀ a,
    WidthsLE W (f a)) :
    WidthsLE W (p >>= f) :=
  bind hp hf

theorem fail : WidthsLE W (VerifierProgram.fail : VerifierProgram α) := trivial

/-- An opening commits nothing. -/
theorem queryP (i : ℕ) (ps : List ℕ) : WidthsLE W (VerifierProgram.queryOpenings i ps) :=
  fun _ ↦ trivial

theorem commitP {ht w r : ℕ} (hw : w ≤ W) :
    WidthsLE W (VerifierProgram.readCommitment ht w r) := ⟨hw, trivial⟩

/-- A pure step that may fail, then a continuation at its value. -/
theorem liftOption_seq {o : Option α} {f : α → VerifierProgram β} (hf : ∀ a, o = some a → WidthsLE W
    (f a)) :
    WidthsLE W (liftOption o >>= f) := by
  cases o with
  | none => trivial
  | some a => exact hf a rfl

end WidthsLE

/-- The width bound of the verifier program's commitments: `2 · 2^6`, the two limbs of a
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
    AllQueriesSatisfy (Common.Transcript.absorb callKeccakF1600 sp x tag) Short := by
  unfold Common.Transcript.absorb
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

/-- An opening of leaves of at most `maxWidth` words and rows of at most `64` hashes short
inputs: its leaves and pairs of digests. -/
theorem allQ_open (root : Digest256) (height : ℕ) {width row : ℕ} (hw : width ≤ maxWidth)
    (hr : row ≤ 64) (ps : List ℕ) (bytes : Bytes) :
    AllQueriesSatisfy (openWithHash callKeccak256 root height width row ps bytes) Short :=
  openWithHash_induction callKeccak256 (fun {_} c (_ : ℕ) ↦ AllQueriesSatisfy c Short)
    (fun a ↦ allQ_pure a) (fun _ _ _ _ hx hf ↦ allQueriesSatisfy_bind hx hf)
    (fun _ _ _ _ h ↦ h) root height width row ps bytes
    (fun leaf hl ↦ allQ_queryH₀ (by
      rw [flatMap_kBytes_length, hl]
      unfold maxWidth at hw
      omega))
    (fun l r ↦ allQ_queryH₀ (pair_length l r))

/-- The compiled run of a program whose commitments have leaves of at most `maxWidth` words and
rows of at most `64` queries short inputs. -/
theorem allQ_run {α : Type} {height : ℕ} :
    ∀ (P : VerifierProgram α) (s : VerifierProgramState) (n : ℕ) (Q : α → Prop),
      WidthsLE maxWidth P → P.Costs height n Q →
      (∀ r ∈ s.roots, r.2.2.1 ≤ maxWidth ∧ r.2.2.2 ≤ 64) →
      AllQueriesSatisfy (Snark.runWithHash callKeccak256 callKeccakF1600 P s) Short
  | .ret _, _, _, _, _, _, _ => allQueriesSatisfy_pure _ _
  | .fail, _, _, _, _, _, _ => allQueriesSatisfy_pure _ _
  | .read k, s, n, Q, hP, hC, hr => by
    simp only [Snark.runWithHash]
    split
    · exact allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp ↦
        allQ_run _ _ _ Q (hP _) (hC.2 _) hr
    · exact allQueriesSatisfy_pure _ _
  | .sample k, s, n, Q, hP, hC, hr => by
    simp only [Snark.runWithHash]
    refine allQueriesSatisfy_bind (allQ_squeeze _) fun r ↦ ?_
    obtain ⟨c, sp⟩ := r
    exact allQ_run _ _ _ Q (hP _) (hC.2 _) hr
  | .grind bits k, s, n, Q, hP, hC, hr => by
    simp only [Snark.runWithHash]
    split
    · refine allQueriesSatisfy_bind (allQ_absorbNonce _ _) fun r ↦ ?_
      obtain ⟨c, sp'⟩ := r
      split
      · exact allQ_run _ _ _ Q hP hC.2 hr
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | .commit ht width row k, s, n, Q, hP, hC, hr => by
    simp only [Snark.runWithHash]
    split
    · split
      · refine allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp ↦
          allQueriesSatisfy_bind (allQ_absorb _ _ _) fun sp' ↦ ?_
        refine allQ_run _ _ _ Q hP.2 hC.2.2.2 fun r hr' ↦ ?_
        rcases List.mem_append.mp hr' with h | h
        · exact hr r h
        · simp only [List.mem_singleton] at h
          subst h
          exact ⟨hP.1, hC.2.1⟩
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _
  | .query i ps k, s, n, Q, hP, hC, hr => by
    simp only [Snark.runWithHash]
    split
    · rename_i root ht width row hi
      have hroot := hr _ (List.mem_of_getElem? hi)
      refine allQueriesSatisfy_bind (allQ_open root ht hroot.1 hroot.2 ps s.proof) fun o ↦ ?_
      split
      · exact allQ_run _ _ _ Q (hP _) (hC.2 _) hr
      · exact allQueriesSatisfy_pure _ _
    · exact allQueriesSatisfy_pure _ _

theorem allQ_runProof (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof)
    (hP : WidthsLE maxWidth P) {height n : ℕ} (hC : P.CostLE height n) :
    AllQueriesSatisfy (runProofWithHash callKeccak256 callKeccakF1600 P seed π) Short := by
  unfold runProofWithHash
  refine allQueriesSatisfy_bind (allQ_run P _ n _ hP hC fun r hr ↦ by simp at hr) fun o ↦ ?_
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
  | .commit _ _ _ k, h, hc => by
    simp only [Strategy.ShapedFrom]
    exact and_congr_right fun _ ↦
      shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
  | .query i ps k, h, hc => by
    simp only [Strategy.ShapedFrom]
    split
    · exact and_congr_right fun _ ↦
        shapedFrom_congr S _ _ fun h' hh' ↦ hc h' ((List.prefix_append _ _).trans hh')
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
def TreesOK (cs : List (Tree × ℕ)) (h : List Ev) : Prop :=
  cs.map (fun t ↦ (t.1.height, t.1.word)) = (commits h).map fun c ↦ (c.1, c.2.2)

theorem treesOK_append_of_nil {cs : List (Tree × ℕ)} {h : List Ev} (e : Ev) (he : commits [e] = [])
    (hT : TreesOK cs h) : TreesOK cs (h ++ [e]) := by
  unfold TreesOK
  rw [commits_append, he, List.append_nil]
  exact hT

theorem treesOK_commit {cs : List (Tree × ℕ)} {h : List Ev} (hT : TreesOK cs h) (ht w : ℕ)
    (W : Word) (lv : Array (Array Digest256)) (row : ℕ) :
    TreesOK (cs ++ [(⟨ht, W, lv⟩, row)]) (h ++ [Ev.commit ht w W]) := by
  unfold TreesOK at hT ⊢
  rw [commits_append, List.map_append, List.map_append, hT]
  rfl

/-- An opening the prover reads off a tree is the history's answer. -/
theorem answer_of_treesOK {cs : List (Tree × ℕ)} {h : List Ev} (hT : TreesOK cs h) {i : ℕ}
    {tree : Tree} {row : ℕ} (hc : cs[i]? = some (tree, row)) (ps : List ℕ) :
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
    ∀ (P : VerifierProgram α) (sp : Sponge) (h : List Ev) (cs : List (Tree × ℕ)),
      WidthsLE maxWidth P → (∀ chal, S.ShapedFrom chal P h) → HistOK h → TreesOK cs h →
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
  | .commit ht w row k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM, buildTreeWithHash, bind_assoc, pure_bind]
    have hs : WellShaped w (S.word h) := (hG fun _ ↦ 0).1.wellShaped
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
            hh' (treesOK_commit hT ht w (S.word h) lv.toArray row)) fun _ ↦ allQ_pure _
  | .query i ps k, sp, h, cs, hP, hG, hh, hT => by
    simp only [proveFromM]
    split
    · exact allQ_pure _
    · rename_i tree row hi
      have ha := answer_of_treesOK hT hi ps
      have hG' : ∀ chal, S.ShapedFrom chal (k (ps.map fun q ↦ tree.word (q % 2 ^ tree.height)))
          (h ++ [Ev.query (ps.map fun q ↦ tree.word (q % 2 ^ tree.height))]) := fun chal ↦ by
        have := hG chal
        simp only [Strategy.ShapedFrom, ha] at this
        exact this.2
      exact allQueriesSatisfy_bind (allQ_proveFromM S fuel _ sp _ cs (hP _) hG'
          (histOK_append_of_nil _ rfl hh) (treesOK_append_of_nil _ rfl hT)) fun _ ↦ allQ_pure _

theorem allQ_proveM (P : VerifierProgram Bool) (S : Strategy) (seed : KeccakState) (fuel : ℕ)
    (hP : WidthsLE maxWidth P) (hs : ∀ chal, shapedI P S chal) :
    AllQueriesSatisfy (proveM callKeccak256 callKeccakF1600 P S seed fuel) Short :=
  allQ_proveFromM S fuel P _ [] [] hP hs (fun _ hc ↦ by simp [commits] at hc) rfl

end Prover

end Snark.RpmVcv

end
