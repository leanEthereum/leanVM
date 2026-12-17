module

public import LeanVM.Privacy.Native.FsTree
public import LeanVM.Privacy.Stopped
public import LeanVM.Privacy.FastSelection
public import LeanVM.Protocol.Verifier.Cost
public import LeanVM.Protocol.Compile.Prog
public import LeanVM.Protocol.WithHashBridge
public import LeanVM.Protocol.OpenWithHash
public import Common.FieldLaws
import LeanVM.Protocol.OpenPruned
import LeanVM.Protocol.KeccakHash
import Common.ByteArray
import Mathlib.Tactic.NormNum

/-!
# The permutation calls of one attempt

The fast route compares the experiment with a world of independent replies at a transition
count of at most `2^58` (`fastCharge_le`), and one attempt with its memoized querier answered
independently at an error quadratic in the attempt's queries (`Wrapper.tv_attempt_observe_memo`).
Both need the queries of one attempt: the prover's (`Wrapper.ProverBudget`), the verifier's
(`Wrapper.VerifierBudget`) and the private tests' (`Wrapper.KeepBudget`). This module counts
them, every query of a branch counted, repeated ones included (`Querier.AtMost`).

* **Keccak-256 and the sponge.** Keccak-256 of `n` bytes calls the permutation once per block of
  its padded message (`hashCalls n = n / 136 + 1`); an absorption and a squeeze call it at most
  once, a nonce's absorption at most twice, a nonce search of `fuel` candidates at most
  `2 · fuel` times, a Merkle tree of height `ht` once per block of each of its `2^ht` leaves and
  once per internal node (`commitCalls`).
* **The prover's tree.** `FsTree.cost fuel t` charges each node of an interaction tree the calls
  its run can make, and a sample the largest cost among its branches, a supremum over the
  finite field `E`; `FsTree.run_atMost` proves every run of `t` within it, from every sponge
  and every list of committed trees. So the prover is within the seed's calls and its honest
  tree's cost (`prove_atMost`), and `Wrapper.TreeCost g M`, a bound on the honest trees of the
  wrapper's executions, gives `Wrapper.ProverBudget` (`Wrapper.proverBudget_of_treeCost`).
* **The verifier.** `VerifierProgram.Costs` counts a program's queries in quarters, a hash
  query as one. Every leaf the leanVM verifier hashes has at most `192` words, so twelve
  blocks, and three calls per quarter bound every run (`runWithHash_atMost`); with the seed,
  the verifier makes at most `seedCalls + 3 · leanVmCost` calls
  (`Wrapper.verifierBudget_of_widths`), fewer than `2^24` at the wrapper's bytecode of
  `2^24` instructions (`Wrapper.verifierBudget_of_logSize`). The width of the commitments is the
  hypothesis `LeanVmCommitWidths`.
* **The fast route.** Under the three budgets with `2^26 (np + nv + k) + 2^32 ≤ 2^58`, the
  retry loop of `2^26` attempts and the observer's `2^32` queries make at most that many calls,
  which `fastCharge_le` takes (`Wrapper.fast_transitions_le`), and one attempt with the
  observer is within `2^-1535` of its memoized querier answered independently
  (`Wrapper.tv_attempt_observe_memo_le`).
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## Lists of queriers -/

namespace Querier

universe u

variable {α β γ : Type u}

/-- The queriers of a list in sequence make at most the sum of their budgets. -/
theorem atMost_mapM (f : β → Querier α γ) (c : β → ℕ) (hf : ∀ b, (f b).AtMost (c b)) :
    ∀ l : List β, (l.mapM f).AtMost (l.map c).sum
  | [] => by rw [List.mapM_nil]; exact atMost_pure _ _
  | b :: l => by
    rw [List.mapM_cons, List.map_cons, List.sum_cons, ← Nat.add_zero (_ + _)]
    exact (hf b).bind fun _ ↦ (atMost_mapM f c hf l).bind fun _ ↦ atMost_pure _ 0

end Querier

/-! ## Keccak-256 and the sponge -/

/-- The permutation calls of Keccak-256 on `n` bytes: one per block of its padded message, the
last block holding the remaining `0` to `135` bytes. -/
def hashCalls (n : ℕ) : ℕ := n / rate + 1

/-- Absorbing `n` whole blocks and the padded last one makes `n + 1` calls. -/
theorem absorbWith_atMost : ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
    (absorbWith (m := Querier KeccakState) Querier.ask n state data).AtMost (n + 1)
  | 0, _, _ => Querier.atMost_ask _
  | n + 1, state, data => by
    rw [absorbWith, Nat.add_comm n 1]
    exact (Querier.atMost_ask _).bind fun s ↦ absorbWith_atMost n s _

/-- **Keccak-256 of `data` makes `hashCalls |data|` calls.** -/
theorem keccak256With_atMost (data : List UInt8) :
    (keccak256With (m := Querier KeccakState) Querier.ask data).AtMost
      (hashCalls data.length) :=
  (absorbWith_atMost _ _ _).bind fun _ ↦ Querier.atMost_pure _ 0

/-- A duplex permutation makes one call. -/
theorem duplex_atMost (sp : Sponge) :
    (duplex (m := Querier KeccakState) Querier.ask sp).AtMost 1 :=
  (Querier.atMost_ask _).bind fun _ ↦ Querier.atMost_pure _ 0

/-- An absorption makes at most one call, when four scalars wait. -/
theorem absorb_atMost (sp : Sponge) (x : E) (tag : ℕ) :
    (Compile.absorb (m := Querier KeccakState) Querier.ask sp x tag).AtMost 1 := by
  unfold Compile.absorb
  split
  · exact (duplex_atMost sp).bind fun _ ↦ Querier.atMost_pure _ 0
  · exact (Querier.atMost_pure _ 0).bind (m := 1) fun _ ↦ Querier.atMost_pure _ 1

/-- A squeeze makes at most one call, none when a grind's challenge waits. -/
theorem squeeze_atMost (sp : Sponge) :
    (squeeze (m := Querier KeccakState) Querier.ask sp).AtMost 1 := by
  unfold squeeze
  split
  · exact Querier.atMost_pure _ 1
  · exact (duplex_atMost sp).bind fun _ ↦ Querier.atMost_pure _ 0

/-- A nonce's absorption makes at most two calls: the absorption, then the permutation. -/
theorem absorbNonce_atMost (sp : Sponge) (n : E) :
    (absorbNonce (m := Querier KeccakState) Querier.ask sp n).AtMost 2 :=
  (absorb_atMost sp n _).bind fun _ ↦ (duplex_atMost _).bind fun _ ↦ Querier.atMost_pure _ 0

/-- A nonce search of `count` candidates makes at most two calls per candidate. -/
theorem searchM_atMost (bits : ℕ) (sp : Sponge) : ∀ n count : ℕ,
    (searchM (m := Querier KeccakState) Querier.ask bits sp n count).AtMost (2 * count)
  | _, 0 => Querier.atMost_pure _ _
  | n, count + 1 => by
    rw [searchM, show 2 * (count + 1) = 2 + 2 * count by omega]
    refine (absorbNonce_atMost sp _).bind fun r ↦ ?_
    split
    · exact Querier.atMost_pure _ _
    · exact searchM_atMost bits sp (n + 1) count

/-- **The proof-of-work search makes at most `2 · fuel` calls.** -/
theorem findNonceM_atMost (bits : ℕ) (sp : Sponge) (fuel : ℕ) :
    (findNonceM (m := Querier KeccakState) Querier.ask bits sp fuel).AtMost (2 * fuel) :=
  searchM_atMost bits sp 0 fuel

/-! ## Merkle trees -/

/-- The calls of the leaf digests of a matrix of `2^height` rows: Keccak-256 of each row's
bytes. -/
def leafCalls (height : ℕ) (word : Word) : ℕ :=
  ((List.range (2 ^ height)).map fun i ↦ hashCalls ((word i).flatMap K.toBytes).length).sum

/-- **The calls of a commitment** to a matrix of `2^height` rows: its leaves, its `2^height - 1`
internal nodes, one block each, and the two absorptions of its root. -/
def commitCalls (height : ℕ) (word : Word) : ℕ := leafCalls height word + (2 ^ height - 1) + 2

/-- The leaf digests make `leafCalls` calls. -/
theorem leafDigestsM_atMost (height : ℕ) (word : Word) :
    (leafDigestsM (m := Querier KeccakState) Querier.ask height word).AtMost
      (leafCalls height word) := by
  unfold leafDigestsM leafCalls
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  exact (Querier.atMost_mapM _ _ (fun i ↦ keccak256With_atMost _) _).map _

/-- A pair of digests is one block. -/
private theorem hashCalls_pair (l r : Digest256) :
    hashCalls (digestBytes l ++ digestBytes r).length = 1 := by
  rw [hashCalls, List.length_append, digestBytes_length, digestBytes_length]
  rfl

/-- The first `n` parents of a level make `n` calls. -/
theorem parentsM_atMost (level : Array Digest256) (n : ℕ) :
    (parentsM (m := Querier KeccakState) Querier.ask level n).AtMost n := by
  unfold parentsM
  rw [Array.mapM_eq_mapM_toList, Array.toList_range]
  have h := Querier.atMost_mapM (fun j ↦ keccak256With (m := Querier KeccakState) Querier.ask
      (digestBytes (level.getD (2 * j) default) ++ digestBytes (level.getD (2 * j + 1) default)))
    (fun _ ↦ 1) (fun _ ↦ (keccak256With_atMost _).mono (hashCalls_pair _ _).le) (List.range n)
  simpa using h.map List.toArray

/-- The levels above a level of `2^k` nodes make `2^k - 1` calls. -/
theorem levelsM_atMost : ∀ (k : ℕ) (level : Array Digest256),
    (levelsM (m := Querier KeccakState) Querier.ask k level).AtMost (2 ^ k - 1)
  | 0, _ => Querier.atMost_pure _ _
  | k + 1, level => by
    rw [levelsM]
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ((parentsM_atMost level (2 ^ k)).bind fun up ↦ (levelsM_atMost k up).bind fun _ ↦
      Querier.atMost_pure _ 0).mono ?_
    rw [Nat.pow_succ]
    omega

/-- **A Merkle tree of height `height` makes `leafCalls height word + 2^height - 1` calls.** -/
theorem buildTreeM_atMost (height : ℕ) (word : Word) :
    (buildTreeM (m := Querier KeccakState) Querier.ask height word).AtMost
      (leafCalls height word + (2 ^ height - 1)) :=
  (leafDigestsM_atMost height word).bind fun _ ↦ (levelsM_atMost height _).bind fun _ ↦
    Querier.atMost_pure _ 0

/-! ## The cost of an interaction tree -/

namespace FsTree

/-- **The permutation calls of a tree's runs**, with proof-of-work searches of at most `fuel`
candidates: an absorption at most one, a sample at most one and the largest cost among its
branches (`E` is finite), a grind at most two per candidate and two for the nonce's absorption,
a commitment its tree's blocks and the two absorptions of its root (`commitCalls`), an opening
none: it is read off a tree already built. -/
noncomputable def cost (fuel : ℕ) : FsTree → ℕ
  | .done => 0
  | .absorb _ k => 1 + cost fuel k
  | .sample k => 1 + Finset.univ.sup fun c ↦ cost fuel (k c)
  | .grind _ k => 2 * fuel + 2 + cost fuel k
  | .commit ht _ w k => commitCalls ht w + cost fuel k
  | .query _ _ _ k => cost fuel k

/-- **Every run of a tree is within its cost**, from every sponge and every list of committed
trees: each node's run makes at most the calls `cost` charges it, and a sample's continuation
at the challenge drawn costs at most the largest of its branches. -/
theorem run_atMost (fuel : ℕ) (t : FsTree) : ∀ (sp : Sponge) (cs : List (Tree × ℕ)),
    (t.run (m := Querier KeccakState) Querier.ask fuel sp cs).AtMost (t.cost fuel) := by
  induction t with
  | done => intro sp cs; exact Querier.atMost_pure _ _
  | absorb x k ih =>
    intro sp cs
    rw [run, cost, ← Nat.add_zero (cost fuel k)]
    exact (absorb_atMost sp x _).bind fun sp' ↦ (ih sp' cs).bind fun _ ↦
      Querier.atMost_pure _ 0
  | sample k ih =>
    intro sp cs
    rw [run, cost]
    exact (squeeze_atMost sp).bind fun r ↦ (ih r.1 r.2 cs).mono
      (Finset.le_sup (f := fun c ↦ cost fuel (k c)) (Finset.mem_univ r.1))
  | grind bits k ih =>
    intro sp cs
    rw [run, cost, show 2 * fuel + 2 + cost fuel k = 2 * fuel + (2 + (cost fuel k + 0)) by
      omega]
    refine (findNonceM_atMost bits sp fuel).bind fun o ↦ ?_
    cases o with
    | none => exact Querier.atMost_pure _ _
    | some n =>
      exact (absorbNonce_atMost sp n).bind fun r ↦ (ih r.2 cs).bind fun _ ↦
        Querier.atMost_pure _ 0
  | commit ht row w k ih =>
    intro sp cs
    rw [run, cost, commitCalls, show leafCalls ht w + (2 ^ ht - 1) + 2 + cost fuel k =
      leafCalls ht w + (2 ^ ht - 1) + (1 + (1 + (cost fuel k + 0))) by omega]
    exact (buildTreeM_atMost ht w).bind fun tree ↦ (absorb_atMost sp _ _).bind fun sp0 ↦
      (absorb_atMost sp0 _ _).bind fun sp1 ↦ (ih sp1 _).bind fun _ ↦ Querier.atMost_pure _ 0
  | query i ps rows k ih =>
    intro sp cs
    rw [run, cost]
    split
    · exact Querier.atMost_pure _ _
    · rw [← Nat.add_zero (cost fuel k)]
      exact (ih sp cs).bind fun _ ↦ Querier.atMost_pure _ 0

end FsTree

/-! ## The prover's budget -/

/-- **The calls of the seed**: Keccak-256 of the version tag and the bytecode, the IV, then one
permutation of the IV and the public input (`spongeSeedWith`). -/
def seedCalls (bytecode : List K) : ℕ :=
  hashCalls (versionTag ++ bytecode.flatMap K.toBytes).length + 1

/-- The seed makes `seedCalls` calls. -/
theorem spongeSeedWith_atMost (bytecode : List K) (publicInput : Digest256) :
    (spongeSeedWith (m := Querier KeccakState) Querier.ask bytecode publicInput).AtMost
      (seedCalls bytecode) :=
  (keccak256With_atMost _).bind fun _ ↦ Querier.atMost_ask _

/-- **The honest prover makes at most the seed's calls and its tree's cost**: on a valid
execution with the witness `W` and a valid rate, the prover's querier is within
`seedCalls + M` whenever the honest tree costs at most `M`. -/
theorem prove_atMost (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) {W : Witness} (hW : witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4)
    {M : ℕ} (hM : (FsTree.honestTree prog input W ρ).cost fuel ≤ M) :
    (prove (m := Querier KeccakState) Querier.ask prog input t ρ fuel).AtMost
      (seedCalls (bytecodeWords prog) + M) := by
  rw [FsTree.prove_eq_honestTree Querier.ask prog input t ρ fuel hW hρ]
  exact (spongeSeedWith_atMost _ _).bind fun _ ↦ (FsTree.run_atMost fuel _ _ _).mono hM

variable {s : ChildStatement} {R : Type}

/-- **The honest trees of the wrapper cost at most `M`**: at every child and coins, the honest
tree of the wrapper's execution, at inverse rate `16` and with nonce searches of `nonceLimit`
candidates, costs at most `M` calls (`FsTree.cost`). -/
def Wrapper.TreeCost (g : Wrapper s R) (M : ℕ) : Prop :=
  ∀ (w : Child s) (r : R) (W : Witness),
    witness? g.program s.input (g.execute w r) = some W →
      (FsTree.honestTree g.program s.input W 4).cost nonceLimit ≤ M

/-- **The prover's budget from its trees**: if the wrapper's honest trees cost at most `M`, its
prover makes at most `seedCalls + M` calls on every execution. -/
theorem Wrapper.proverBudget_of_treeCost {g : Wrapper s R} {M : ℕ} (h : g.TreeCost M) :
    g.ProverBudget (seedCalls (bytecodeWords g.program) + M) := by
  intro w r
  cases hW : witness? g.program s.input (g.execute w r) with
  | none =>
    simp only [prove, hW]
    exact Querier.atMost_pure _ _
  | some W => exact prove_atMost _ _ _ 4 nonceLimit hW (by decide) (h w r W hW)

/-! ## The verifier's budget -/

/-- The calls of a leaf of at most `192` words: twelve blocks. -/
private theorem leaf_atMost (leaf : List K) (hl : leaf.length ≤ 192) :
    (keccak256With (m := Querier KeccakState) Querier.ask (leaf.flatMap K.toBytes)).AtMost 12 :=
  (keccak256With_atMost _).mono (by
    rw [hashCalls, length_flatMap_toBytes, rate]
    omega)

/-- **An opening makes at most twelve calls per hash it counts**: each leaf, of at most `192`
words, twelve; each pair of digests one. -/
theorem openWithHash_atMost (root : Digest256) (height width row : ℕ) (ps : List ℕ)
    (bytes : Bytes) (hw : width ≤ 192) (hr : row ≤ 64) :
    (openWithHash (keccak256With (m := Querier KeccakState) Querier.ask) root height width row ps
      bytes).AtMost (12 * (ps.length * (1 + height))) :=
  openWithHash_induction (keccak256With Querier.ask) (fun {_} c n ↦ c.AtMost (12 * n))
    (fun _ ↦ Querier.atMost_pure _ _)
    (fun _ _ a b hx hf ↦ (hx.bind hf).mono (by rw [Nat.mul_add]))
    (fun _ a b hab h ↦ h.mono (Nat.mul_le_mul_left 12 hab)) root height width row ps bytes
    (fun leaf hl ↦ leaf_atMost leaf (by omega))
    (fun l r ↦ (keccak256With_atMost _).mono (by rw [hashCalls_pair]; omega))

/-- An absorption, then a continuation of `3 (n - 1 + k')` calls from the sponge it leaves with
`k'` scalars waiting, makes at most `3 (n + k)` calls from a sponge with `k ≤ 4` waiting: the
permutation forced by a full queue is paid by the four scalars it empties. -/
private theorem absorb_bind_atMost {β : Type} (sp : Sponge) (hk : sp.pending.length ≤ 4)
    (x : E) (tag : ℕ) (g : Sponge → Querier KeccakState β) (n : ℕ) (hn : 1 ≤ n)
    (hg : ∀ sp' : Sponge, sp'.pending.length ≤ 4 →
      (g sp').AtMost (3 * (n - 1 + sp'.pending.length))) :
    (Compile.absorb Querier.ask sp x tag >>= g).AtMost (3 * (n + sp.pending.length)) := by
  unfold Compile.absorb duplex
  split
  · rename_i h4
    simp only [rateScalars] at h4
    simp only [bind_assoc, pure_bind]
    refine ((Querier.atMost_ask _).bind (m := 3 * (n - 1 + 1)) fun st ↦
      (hg ⟨st, [] ++ [(x, tag)], sp.ground⟩ (by simp)).mono (by simp)).mono ?_
    omega
  · rename_i h4
    simp only [rateScalars] at h4
    simp only [pure_bind]
    refine (hg _ (by simp; omega)).mono ?_
    simp only [List.length_append, List.length_singleton]
    omega

/-- A commitment of `p` reached after any history has leaves of at most `W` words. -/
def WidthsAfter {α : Type} (W : ℕ) (p : VerifierProgram α) : Prop :=
  ∀ (h : List Ev) (ht w r : ℕ) (k : VerifierProgram α),
    p.after h = some (.commit ht w r k) → w ≤ W

/-- **The verifier's run makes at most three calls per quarter.** A program of cost `n` at
`height` (`VerifierProgram.Costs`) whose commitments have leaves of at most `192` words, run from
a state whose commitments have height at most `height`, leaves of at most `192` words and rows
of at most `64`, and whose sponge has `k ≤ 4` scalars waiting, makes at most `3 (n + k)` calls:
a read, a quarter, at most one; a sample, four quarters, one; a proof of work, five, two; a
commitment, two, two absorptions; an opening of `m` positions, `4 m (1 + height)`, at most
`12 m (1 + height)`. -/
theorem runWithHash_atMost {α : Type} (height : ℕ) :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (n : ℕ) (Q : α → Prop),
      p.Costs height n Q → WidthsAfter 192 p →
      (∀ r ∈ s.roots, r.2.1 ≤ height ∧ r.2.2.1 ≤ 192 ∧ r.2.2.2 ≤ 64) →
      s.sponge.pending.length ≤ 4 →
      (runWithHash (keccak256With Querier.ask) Querier.ask p s).AtMost
        (3 * (n + s.sponge.pending.length))
  | .ret _, _, _, _, _, _, _, _ => Querier.atMost_pure _ _
  | .fail, _, _, _, _, _, _, _ => Querier.atMost_pure _ _
  | .read k, s, n, Q, hp, hw, hs, hk => by
    rw [runWithHash]
    split
    · rename_i x xs _ _
      exact absorb_bind_atMost _ hk _ _ _ n hp.1 fun sp' hsp' ↦
        runWithHash_atMost height (k x) _ (n - 1) Q (hp.2 x)
          (fun h ↦ hw (.read x :: h)) hs hsp'
    · exact Querier.atMost_pure _ _
  | .sample k, s, n, Q, hp, hw, hs, hk => by
    rw [runWithHash]
    unfold squeeze duplex
    have h4 := hp.1
    split
    · rename_i c hg
      simp only [pure_bind]
      exact (runWithHash_atMost height (k c) { s with sponge := { s.sponge with ground := none } }
        (n - 4) Q (hp.2 c) (fun h ↦ hw (.sample c :: h)) hs hk).mono (by dsimp only; omega)
    · simp only [bind_assoc, pure_bind]
      refine ((Querier.atMost_ask _).bind (m := 3 * (n - 4)) fun st ↦ ?_).mono (by omega)
      exact runWithHash_atMost height (k (challengeOf st)) _ (n - 4) Q (hp.2 _)
        (fun h ↦ hw (.sample _ :: h)) hs (by simp)
  | .grind bits k, s, n, Q, hp, hw, hs, hk => by
    rw [runWithHash]
    split
    · rename_i nn xs _ _
      have h5 := hp.1
      unfold absorbNonce
      simp only [bind_assoc]
      refine absorb_bind_atMost _ hk _ _ _ n (by omega) fun sp' hsp' ↦ ?_
      unfold duplex
      simp only [bind_assoc, pure_bind]
      refine ((Querier.atMost_ask _).bind (m := 3 * (n - 5)) fun st ↦ ?_).mono (by omega)
      split
      · exact runWithHash_atMost height k _ (n - 5) Q hp.2
          (fun h ↦ by simpa [VerifierProgram.after] using hw (.grind bits :: h)) hs (by simp)
      · exact Querier.atMost_pure _ _
    · exact Querier.atMost_pure _ _
  | .commit ht w row k, s, n, Q, hp, hw, hs, hk => by
    rw [runWithHash]
    split
    · have h2 := hp.2.2.1
      have hw0 : w ≤ 192 := hw [] ht w row k rfl
      refine absorb_bind_atMost _ hk _ _ _ n (by omega) fun sp0 hsp0 ↦ ?_
      refine absorb_bind_atMost _ hsp0 _ _ _ (n - 1) (by omega) fun sp1 hsp1 ↦ ?_
      refine (runWithHash_atMost height k _ (n - 2) Q hp.2.2.2
        (fun h ↦ by simpa [VerifierProgram.after] using hw (.commit ht w (fun _ ↦ []) :: h))
        ?_ hsp1).mono (by dsimp only; omega)
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hs r hr
      · rw [List.mem_singleton.mp hr]
        exact ⟨hp.1, hw0, hp.2.1⟩
    · exact Querier.atMost_pure _ _
  | .query i ps k, s, n, Q, hp, hw, hs, hk => by
    rw [runWithHash]
    split
    · next root ht wd row hroot =>
      obtain ⟨hht, hwd, hrow⟩ : ht ≤ height ∧ wd ≤ 192 ∧ row ≤ 64 :=
        hs _ (List.mem_of_getElem? hroot)
      have hle : VerifierProgram.openCost height ps.length ≤ n := hp.1
      have hmul : ps.length * (1 + ht) ≤ ps.length * (1 + height) :=
        Nat.mul_le_mul_left _ (by omega)
      refine ((openWithHash_atMost root ht wd row ps s.proof hwd hrow).bind
        (m := 3 * (n - VerifierProgram.openCost height ps.length + s.sponge.pending.length))
        fun o ↦ ?_).mono ?_
      · split
        · exact runWithHash_atMost height _ _ _ Q (hp.2 _) (fun h ↦ hw (.query _ :: h)) hs hk
        · exact Querier.atMost_pure _ _
      · unfold VerifierProgram.openCost at hle ⊢
        generalize ps.length * (1 + ht) = a at hmul ⊢
        generalize ps.length * (1 + height) = b at hmul hle ⊢
        omega
    · exact Querier.atMost_pure _ _

/-- **Every commitment of the leanVM verifier program has leaves of at most `192` words**, at
every bytecode and public input and after every history: the three limbs of a WHIR level's
`2^6` folded lanes at most. -/
def LeanVmCommitWidths : Prop :=
  ∀ (bytecode : List K) (publicInput : Digest256),
    WidthsAfter 192 (leanVmVerifierProgram bytecode publicInput)

/-- **The verifier makes at most `seedCalls + 3 · leanVmCost` calls** on every proof, for every
program and public input, when the leanVM verifier program's commitments have leaves of at most
`192` words. -/
theorem leanVmVerifier_atMost (hW : LeanVmCommitWidths) (prog : LeanIsaProgram)
    (input : PublicInput) (proof : Proof) :
    (leanVmVerifier (m := Querier KeccakState) Querier.ask prog input proof).AtMost
      (seedCalls (bytecodeWords prog) + 3 * leanVmCost) := by
  unfold leanVmVerifier verifyWith
  refine (spongeSeedWith_atMost _ _).bind fun seed ↦ ?_
  rw [runProof_eq_withHash, runProofWithHash, ← Nat.add_zero (3 * leanVmCost)]
  have hP : (verifyExecution computedBytecodeValue (bytecodeWords prog)
      (publicInputDigest input)).bind (fun _ ↦ .ret true) =
      leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input) := rfl
  have hC := costLE_leanVmProgram (bytecodeWords prog) (publicInputDigest input)
  rw [hP]
  generalize leanVmCost = c at hC ⊢
  refine (runWithHash_atMost costHeight _ _ c _ hC (hW _ _)
    (fun r hr ↦ by simp at hr) (by simp)).bind fun o ↦ ?_
  split <;> exact Querier.atMost_pure _ _

/-- **The verifier's budget from the widths**: on every proof, the wrapper's verifier makes at
most `seedCalls + 3 · leanVmCost` calls. -/
theorem Wrapper.verifierBudget_of_widths (g : Wrapper s R) (hW : LeanVmCommitWidths) :
    g.VerifierBudget (seedCalls (bytecodeWords g.program) + 3 * leanVmCost) :=
  fun p ↦ leanVmVerifier_atMost hW g.program s.input p

/-- The version tag is nine bytes. -/
private theorem versionTag_length' : versionTag.length = 9 := by
  rw [versionTag, String.length_toList_toUTF8]
  decide

/-- The bytecode has sixteen words per instruction. -/
private theorem bytecodeWords_length' (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
  simp only [bytecodeWords, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

/-- **The seed of a bytecode of `2^24` instructions** makes `15790323` calls: the IV's
`(9 + 8 · 16 · 2^24) / 136 + 1` blocks and the seed's permutation. -/
theorem seedCalls_of_logSize {prog : LeanIsaProgram} (h : prog.logSize = 24) :
    seedCalls (bytecodeWords prog) = 15790323 := by
  rw [seedCalls, hashCalls, List.length_append, length_flatMap_toBytes, bytecodeWords_length',
    versionTag_length', h]
  rfl

/-- The quarters of the leanVM verifier program: `leanVmQueryBound = 2 + leanVmCost / 4`. -/
private theorem leanVmCost_le : leanVmCost ≤ 51075 := by
  have h := leanVmQueryBound_eq
  unfold leanVmQueryBound at h
  omega

/-- **The verifier's budget at the wrapper's bytecode**: with a bytecode of `2^24` instructions,
the wrapper's verifier makes fewer than `2^24` calls on every proof. -/
theorem Wrapper.verifierBudget_of_logSize (g : Wrapper s R) (hW : LeanVmCommitWidths)
    (h : g.program.logSize = 24) : g.VerifierBudget (2 ^ 24) := by
  have hle : seedCalls (bytecodeWords g.program) + 3 * leanVmCost ≤ 2 ^ 24 := by
    rw [seedCalls_of_logSize h]
    have := leanVmCost_le
    norm_num
    omega
  exact fun p ↦ (g.verifierBudget_of_widths hW p).mono hle

/-! ## The fast route's transitions and one attempt -/

section Fast

-- The retry loop's querier reads `2^26` coins through `List.ofFn`, which the elaborator would
-- evaluate when it reduces the loop at the fast cap: its budget is read off its lemma alone.
attribute [local irreducible] Wrapper.publishQ

/-- **The fast route's transition count.** Under the prover's, the verifier's and the private
tests' budgets with `2^26 (np + nv + k) + 2^32 ≤ 2^58`, the retry loop of `2^26` attempts then an
observer of `nq ≤ 2^32` queries make at most `2^26 (np + nv + k) + nq` calls, a count that
`fastCharge_le` takes: its charge is within `fastNative`. -/
theorem Wrapper.fast_transitions_le (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv nq : ℕ}
    (hk : g.KeepBudget keepQ k) (hp : g.ProverBudget np) (hv : g.VerifierBudget nv)
    (hsum : 2 ^ 26 * (np + nv + k) + 2 ^ 32 ≤ 2 ^ 58) (hq : nq ≤ 2 ^ 32) (w : Child s)
    (a : Observer nq) (draws : Fin (cap true) → R) :
    (g.publishQ keepQ w true draws >>= fun p ↦ (a p).toQuerier).AtMost
        (2 ^ 26 * (np + nv + k) + nq) ∧
      fastCharge (2 ^ 26 * (np + nv + k) + nq) ≤ fastNative := by
  have hcap : cap true = 2 ^ 26 := rfl
  refine ⟨((g.publishQ_atMost hk hp hv w true draws).bind fun p ↦
    (a p).atMost_toQuerier).mono (le_of_eq ?_), fastCharge_le (by omega)⟩
  rw [hcap, Nat.add_assoc np]

/-- **One attempt and the observer against independent replies, at the budgets.** Under the
prover's, the verifier's and the private tests' budgets with `2^26 (np + nv + k) + 2^32 ≤ 2^58`,
one attempt followed by an observer of `nq ≤ 2^32` queries, at a uniform permutation, is within
`2^-1535` of the memoized querier of the two answered independently: they make at most `2^33`
queries, and `2^33 · 2^33 / 2^1601 = 2^-1535`. -/
theorem Wrapper.tv_attempt_observe_memo_le (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k np nv nq : ℕ}
    (hk : g.KeepBudget keepQ k) (hp : g.ProverBudget np) (hv : g.VerifierBudget nv)
    (hsum : 2 ^ 26 * (np + nv + k) + 2 ^ 32 ≤ 2 ^ 58) (hq : nq ≤ 2 ^ 32) (w : Child s)
    (fast : Bool) (a : Observer nq) (r : R) :
    tv (step permutationLaw fun π ↦ observe a π (g.attempt w fast π r))
        (g.attemptQ keepQ w fast r >>= fun p ↦ (a p).toQuerier).memo.indep ≤
      (1 / 2 : ℝ) ^ 1535 := by
  refine (g.tv_attempt_observe_memo hk hp hv w fast a r).trans ?_
  have hm : np + nv + k + nq ≤ 2 ^ 33 := by
    norm_num at hsum hq ⊢
    omega
  have h0 : (0 : ℝ) ≤ ((np + nv + k + nq : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : ((np + nv + k + nq : ℕ) : ℝ) ≤ 2 ^ 33 := by exact_mod_cast hm
  have hsq : ((np + nv + k + nq : ℕ) : ℝ) * (((np + nv + k + nq : ℕ) : ℝ) - 1) ≤
      2 ^ 33 * 2 ^ 33 :=
    (mul_le_mul_of_nonneg_left (by linarith) h0).trans (mul_le_mul h2 h2 h0 (by positivity))
  have h1601 : (2 : ℝ) * 2 ^ 1600 = 2 ^ 33 * 2 ^ 33 * 2 ^ 1535 := by
    rw [← pow_succ', ← pow_add, ← pow_add]
  refine (div_le_div_of_nonneg_right hsq (by positivity)).trans (le_of_eq ?_)
  rw [h1601, one_div_pow, div_mul_eq_div_div, div_self (by positivity)]

/-- **The fast route's transitions from the honest trees.** With the honest trees within `M`
(`Wrapper.TreeCost`), the verifier within `nv` and the private tests within `k`, and
`2^26 (seedCalls + M + nv + k) + 2^32 ≤ 2^58`, the retry loop and an observer of `nq ≤ 2^32`
queries make at most `2^26 (seedCalls + M + nv + k) + nq` calls, within `fastNative`. -/
theorem Wrapper.fast_transitions_of_treeCost (g : Wrapper s R)
    {keepQ : Bool → Proof → Querier KeccakState Bool} {k M nv : ℕ} (hk : g.KeepBudget keepQ k)
    (hM : g.TreeCost M) (hv : g.VerifierBudget nv)
    (hsum : 2 ^ 26 * (seedCalls (bytecodeWords g.program) + M + nv + k) + 2 ^ 32 ≤ 2 ^ 58)
    {nq : ℕ} (hq : nq ≤ 2 ^ 32) (w : Child s) (a : Observer nq) (draws : Fin (cap true) → R) :
    (g.publishQ keepQ w true draws >>= fun p ↦ (a p).toQuerier).AtMost
        (2 ^ 26 * (seedCalls (bytecodeWords g.program) + M + nv + k) + nq) ∧
      fastCharge (2 ^ 26 * (seedCalls (bytecodeWords g.program) + M + nv + k) + nq) ≤
        fastNative :=
  g.fast_transitions_le hk (g.proverBudget_of_treeCost hM) hv hsum hq w a draws

end Fast

end LeanVM.Privacy

end
