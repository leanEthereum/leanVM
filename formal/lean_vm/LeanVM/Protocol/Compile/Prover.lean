/-
  LeanVM.Protocol.Compile.Prover

  The honest prover of a compiled verifier program and the completeness of the compilation: an
  interactive strategy that wins with probability one, run through the Fiat-Shamir sponge with
  Merkle-committed words and a proof-of-work search, gives a proof the compiled verifier accepts,
  for every hash function and permutation.
-/

module

public import Statement.Verifier.Lib
import LeanVM.Facts.Verifier
import Statement.Fast.Keccak
import FastFields.QuadExt
import FastFields.FieldWords
public import LeanVM.Protocol.Compile.Prog
public import Statement.Prover.Run
public import LeanVM.Protocol.KeccakHash
import LeanVM.Parameters.Field
public import LeanVM.Protocol.ToArkLib.Merkle
public import LeanVM.Protocol.OpenPruned
public import CompPoly.Univariate.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost

/-!
# The honest prover and the completeness of the compilation

The prover is transcribed from leanVM:

* the Fiat-Shamir sponge is the one `run` checks (`crates/fiat_shamir_prover/src/lib.rs`, `observe`,
  `sample`): a scalar sent is absorbed with tag `1`, a challenge squeezed by a permutation;
* the proof of work is `grind`: the smallest `u64` nonce `n`, as the scalar with limbs
  `(n, 0)`, which absorbed as a nonce makes the next challenge's low `bits` bits zero, and, where
  the strategy asks it (`outsideK`, `grind_sample`), draws a challenge outside `K`. Here the search
  is bounded by a `fuel`: nonces `0, …, fuel - 1` (`findNonce`);
* a commitment is the Merkle tree of `merkle_tree` (`crates/pcs/src/merkle.rs`): the
  `2^height` rows of the word hashed as the little-endian bytes of their `K` words,
  each parent the hash of the 64 bytes of its children, left first
  (`crates/fiat_shamir_prover/src/merkle.rs`);
  its root's bytes are its two halves' (`digestHalves`, `digestBytes_eq_halves`);
* an opening is the tree's pruned opening at the positions (`openingBytes`, `prunedBytes`): the
  rows the proof carries of the leaves at the distinct positions, then the siblings no path gives
  (`open`, `crates/fiat_shamir_prover/src/merkle.rs`), its tokens last first after the rest of the
  proof, the verifier reading openings from the back.

An interactive prover is a `Strategy`: the scalar it sends and the word it commits, each a
function of the history so far. `runI` is the interactive run against challenges given as a
function of the history, every opening answered from the committed words (`answer`). The
compiled honest prover `prove` follows the program with the same strategy: the history it builds
is the interactive history in which each challenge is the one squeezed from the sponge.

## Main results

* `runProof_prove`: for every hash function `H` and permutation `F`, if the strategy is
  interactively perfectly complete (`∀ chal, runI P S chal = some true`) and its run is shaped
  (`shapedI`: every committed word fits its commitment, `RowShaped`, and every opening's positions
  are leaves, `PositionsInRange`), every proof the honest prover produces is accepted by the
  compiled verifier `runProof` at `H` and `F`.
* `prove_ne_none`: the prover produces a proof as soon as every proof-of-work search along the
  run finds a nonce below `fuel`, which `findNonce_eq_none_iff` makes explicit.

Together: the compiled verifier accepts the honest proof for every hash function, so with
probability one over random oracles, conditioned on the proof-of-work searches succeeding
(`exists_prove_runProof`). Only the `Id` instance of `run` is covered: the prover is a plain
function of `H` and `F`.

The proof is a simulation: from a history `h` and sponge `sp`, if the prover's output from
there is the bytes `bs`, then `bs` is a front `f` and a back `b`, and `run` from the state with
sponge `sp`, bytes `f ++ mid ++ b` and the roots of the trees committed in `h` returns `true` with
exactly `mid` left, wherever the honest
transcript passes every check of the program (`traceOk`: its proofs of work find their nonces,
nothing waits where the program absorbs, every committed word fits its commitment, every opening
is of a committed word at positions that are leaves, and the program returns `true`):
`run_proveFrom_trace`. A winning strategy's transcript passes the checks of the program itself
(`traceOk_of_acceptsFrom`), which gives `run_proveFrom`. The Merkle step is `openWithHash_pruned`
at the tree's nodes (`treeNode`, `openWithHash_openingBytes`).
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol

@[expose] public section

/-! ## The interactive honest prover -/

/-- An interactive prover: the scalar it sends at a `read` node and the word it commits at a
`commit` node, each from the history so far. -/
structure Strategy where
  /-- The scalar sent at a `read` node. -/
  msg : List Ev → E
  /-- The word committed at a `commit` node. -/
  word : List Ev → Word
  /-- Whether the proof of work at a `grind` node takes only a nonce whose challenge lies outside
  `K` (`nonceUsable`, `grind_sample`). -/
  outsideK : List Ev → Bool := fun _ ↦ false

namespace Strategy

/-- The interactive run of a program from a history, against the challenges `chal`: the
strategy's moves, the challenge at each `sample`, a passed proof of work at each `grind`, and the
rows the committed words give at each `query`; `none` on rejection or on an opening of a missing
commitment. -/
def runFrom (S : Strategy) (chal : List Ev → E) {α : Type} : VerifierProgram α → List Ev → Option α
  | .ret a, _ => some a
  | .fail, _ => none
  | .read k, h => S.runFrom chal (k (S.msg h)) (h ++ [Ev.read (S.msg h)])
  | .sample k, h => S.runFrom chal (k (chal h)) (h ++ [Ev.sample (chal h)])
  | .grind b k, h => S.runFrom chal k (h ++ [Ev.grind b])
  | .commit ht w _ k, h => S.runFrom chal k (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, h => match answer h i ps with
    | some rows => S.runFrom chal (k rows) (h ++ [Ev.query rows])
    | none => none

/-- The interactive run from a history, against the challenges `chal`, is shaped: each word the
strategy commits fits its `commit` node (`RowShaped`), and each opening's positions are leaves of
its commitment (`PositionsInRange`). -/
def ShapedFrom (S : Strategy) (chal : List Ev → E) {α : Type} : VerifierProgram α → List Ev → Prop
  | .ret _, _ => True
  | .fail, _ => True
  | .read k, h => S.ShapedFrom chal (k (S.msg h)) (h ++ [Ev.read (S.msg h)])
  | .sample k, h => S.ShapedFrom chal (k (chal h)) (h ++ [Ev.sample (chal h)])
  | .grind b k, h => S.ShapedFrom chal k (h ++ [Ev.grind b])
  | .commit ht w r k, h =>
    RowShaped w r (S.word h) ∧ S.ShapedFrom chal k (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, h => match answer h i ps with
    | some rows => PositionsInRange h i ps ∧ S.ShapedFrom chal (k rows) (h ++ [Ev.query rows])
    | none => True

/-- The strategy wins from a history for every choice of the remaining challenges: the
program accepts, every committed word fits its commitment, and every opening is answered, at
positions that are leaves. -/
def AcceptsFrom (S : Strategy) : VerifierProgram Bool → List Ev → Prop
  | .ret b, _ => b = true
  | .fail, _ => False
  | .read k, h => S.AcceptsFrom (k (S.msg h)) (h ++ [Ev.read (S.msg h)])
  | .sample k, h => ∀ c, S.AcceptsFrom (k c) (h ++ [Ev.sample c])
  | .grind b k, h => S.AcceptsFrom k (h ++ [Ev.grind b])
  | .commit ht w r k, h =>
    RowShaped w r (S.word h) ∧ S.AcceptsFrom k (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, h =>
    ∃ rows, answer h i ps = some rows ∧ PositionsInRange h i ps ∧
      S.AcceptsFrom (k rows) (h ++ [Ev.query rows])

end Strategy

/-- The interactive run of a program from the empty history. -/
def runI {α : Type} (P : VerifierProgram α) (S : Strategy) (chal : List Ev → E) : Option α :=
  S.runFrom chal P []

/-- The interactive run of a program is shaped (`Strategy.ShapedFrom`). -/
def shapedI {α : Type} (P : VerifierProgram α) (S : Strategy) (chal : List Ev → E) : Prop :=
  S.ShapedFrom chal P []

/-! ## The compiled honest prover -/

section Prover

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The nonce `n` as a scalar: limb `0` holds the 64-bit word `n` (`F128::new(n, 0)`). -/
def nonceOf (n : ℕ) : E := E.ofLimbs (K.ofBits n) 0

/-- The sponge after absorbing a scalar with a tag, at `Id`. -/
def absorbI (sp : Sponge) (x : E) (tag : ℕ) : Sponge := Id.run (absorb (m := Id) F sp x tag)

/-- The challenge squeezed from a sponge and the sponge after it, at `Id`. -/
def squeezeI (sp : Sponge) : E × Sponge := Id.run (squeeze (m := Id) F sp)

/-- The proof of work of a nonce at the sponge `sp`: the nonce absorbed with tag `4` and
permuted, the permutation's third lane; and the sponge after it, its first two lanes the waiting
challenge (`absorbNonce`, what `run` checks at a `grind` node). -/
def powStep (sp : Sponge) (n : E) : UInt64 × Sponge := Id.run (absorbNonce (m := Id) F sp n)

/-- A nonce passes the search: its proof of work passes `powOk`, and its challenge is usable
(`nonceUsable`). -/
def nonceOk (bits : ℕ) (outsideK : Bool) (sp : Sponge) (n : E) : Bool :=
  powOk bits (powStep F sp n).1 &&
    LeanVM.Prover.nonceUsable outsideK (challengeOf (powStep F sp n).2.state)

/-- The proof-of-work search (`grind`, `grind_sample` with `outsideK`): the smallest `n < fuel`
whose proof of work passes `powOk` and whose challenge is usable, if any. -/
def findNonce (bits : ℕ) (outsideK : Bool) (sp : Sponge) (fuel : ℕ) : Option E :=
  ((List.range fuel).find? fun n ↦ nonceOk F bits outsideK sp (nonceOf n)).map nonceOf

/-- The leaf hash: the hash of the leaf's words as little-endian bytes (`hash_words`). -/
def leafHash (leaf : List K) : Digest256 := H (leaf.flatMap K.toBytes)

/-- The node hash: the hash of the 64 bytes of the two children, left first (`hash_pair`). -/
def nodeHash (left right : Digest256) : Digest256 := H (digestBytes left ++ digestBytes right)

/-- The `2^height` rows of a word. -/
def leavesOf (height : ℕ) (word : Word) : Vector (List K) (2 ^ height) :=
  Vector.ofFn fun i ↦ word i

/-- The Merkle root of the `2^height` rows of a word (`merkle_tree`). -/
def treeRoot (height : ℕ) (word : Word) : Digest256 :=
  MerkleTree.root (leafHash H) (nodeHash H) (leavesOf height word)

/-- The opening of a word's tree at position `q`: the position, the row at `q`'s low `height`
bits and its authentication path, leaf level first. -/
def openingAt (height : ℕ) (word : Word) (q : ℕ) : Opening where
  leafIndex := q
  leaf := word (q % 2 ^ height)
  path := MerkleTree.path (leafHash H) (nodeHash H) (leavesOf height word)
    ⟨q % 2 ^ height, Nat.mod_lt _ (Nat.two_pow_pos height)⟩

/-- Node `i` of level `l` of a word's tree, the leaves' digests level `0`; `default` outside the
tree. -/
def treeNode (height : ℕ) (word : Word) (l i : ℕ) : Digest256 :=
  MerkleTree.nodeOfLevel (nodeHash H) l height ((leavesOf height word).map (leafHash H)) i

/-- The pruned opening of a word's tree at `positions`, `row` words of each leaf carried. -/
def openingBytes (height row : ℕ) (word : Word) (positions : List ℕ) : Bytes :=
  prunedBytes (treeNode H height word) (fun q ↦ word (q % 2 ^ height)) height row positions

/-- The honest prover from a history `h` at sponge `sp`, `rs` the rows the proof carries of each
commitment of `h`: the bytes it puts in the proof from there on, or `none` if a proof-of-work
search fails. A rejection, and an opening of a missing commitment, end the proof. -/
def proveFrom (S : Strategy) (fuel : ℕ) {α : Type} :
    VerifierProgram α → Sponge → List Ev → List ℕ → Option Bytes
  | .ret _, _, _, _ => some []
  | .fail, _, _, _ => some []
  | .read k, sp, h, rs =>
    (proveFrom S fuel (k (S.msg h)) (absorbI F sp (S.msg h) dsObserve)
      (h ++ [Ev.read (S.msg h)]) rs).map ((S.msg h).toBytes ++ ·)
  | .sample k, sp, h, rs =>
    proveFrom S fuel (k (squeezeI F sp).1) (squeezeI F sp).2
      (h ++ [Ev.sample (squeezeI F sp).1]) rs
  | .grind bits k, sp, h, rs => match findNonce F bits (S.outsideK h) sp fuel with
    | none => none
    | some n =>
      (proveFrom S fuel k (powStep F sp n).2 (h ++ [Ev.grind bits]) rs).map (n.toBytes ++ ·)
  | .commit ht w r k, sp, h, rs =>
    (proveFrom S fuel k
      (absorbI F (absorbI F sp (digestHalves (treeRoot H ht (S.word h))).1 dsObserve)
        (digestHalves (treeRoot H ht (S.word h))).2 dsObserve)
      (h ++ [Ev.commit ht w (S.word h)]) (rs ++ [r])).map
      (digestBytes (treeRoot H ht (S.word h)) ++ ·)
  | .query i ps k, sp, h, rs => match (commits h)[i]? with
    | none => some []
    | some (ht, _, word) =>
      (proveFrom S fuel (k (ps.map fun q ↦ word (q % 2 ^ ht))) sp
        (h ++ [Ev.query (ps.map fun q ↦ word (q % 2 ^ ht))]) rs).map
        (· ++ openingBytes H ht (rs.getD i 0) word ps)

/-- The honest prover: the proof of the program from the seed state and the empty history, or
`none` if a proof-of-work search finds no nonce below `fuel`. -/
def prove (P : VerifierProgram Bool) (S : Strategy) (seed : KeccakState) (fuel : ℕ) : Option
    Proof :=
  proveFrom H F S fuel P ⟨seed, [], none⟩ [] []

end Prover

/-! ## From the interactive run to `AcceptsFrom` -/

namespace Strategy

/-- The run from `h` reads the challenges only at histories at least as long as `h`. -/
theorem runFrom_congr (S : Strategy) {α : Type} :
    ∀ (p : VerifierProgram α) (h : List Ev) (chal chal' : List Ev → E),
      (∀ h', h.length ≤ h'.length → chal h' = chal' h') →
        S.runFrom chal p h = S.runFrom chal' p h := by
  intro p
  induction p with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih =>
    intro h chal chal' hc
    exact ih _ _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | sample k ih =>
    intro h chal chal' hc
    simp only [runFrom]
    rw [hc h le_rfl]
    exact ih _ _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | grind b k ih =>
    intro h chal chal' hc
    exact ih _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | commit ht w r k ih =>
    intro h chal chal' hc
    exact ih _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | query i ps k ih =>
    intro h chal chal' hc
    simp only [runFrom]
    split
    · exact ih _ _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
    · rfl

/-- The shape condition from `h` reads the challenges only at histories at least as long as
`h`. -/
theorem shapedFrom_congr (S : Strategy) {α : Type} :
    ∀ (p : VerifierProgram α) (h : List Ev) (chal chal' : List Ev → E),
      (∀ h', h.length ≤ h'.length → chal h' = chal' h') →
        S.ShapedFrom chal p h = S.ShapedFrom chal' p h := by
  intro p
  induction p with
  | ret a => intros; rfl
  | fail => intros; rfl
  | read k ih =>
    intro h chal chal' hc
    exact ih _ _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | sample k ih =>
    intro h chal chal' hc
    simp only [ShapedFrom]
    rw [hc h le_rfl]
    exact ih _ _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | grind b k ih =>
    intro h chal chal' hc
    exact ih _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)
  | commit ht w r k ih =>
    intro h chal chal' hc
    simp only [ShapedFrom]
    rw [ih _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)]
  | query i ps k ih =>
    intro h chal chal' hc
    simp only [ShapedFrom]
    split
    · rw [ih _ _ _ _ fun h' hl ↦ hc h' (by simp at hl; omega)]
    · rfl

/-- The challenges `chal` with the one at the histories of length `h.length` replaced by `c`. -/
private def setChal (chal : List Ev → E) (h : List Ev) (c : E) : List Ev → E :=
  fun h' ↦ if h'.length = h.length then c else chal h'

private theorem setChal_agree (chal : List Ev → E) (h : List Ev) (c : E) (e : Ev) :
    ∀ h', (h ++ [e]).length ≤ h'.length → setChal chal h c h' = chal h' := by
  intro h' hl
  simp only [List.length_append, List.length_singleton] at hl
  simp only [setChal, show h'.length ≠ h.length by omega, ↓reduceIte]

/-- A strategy that wins every interactive run from a history and commits well-shaped words
along it wins from that history for every choice of the remaining challenges. -/
theorem acceptsFrom_of_runFrom {S : Strategy} :
    ∀ (p : VerifierProgram Bool) (h : List Ev), (∀ chal, S.runFrom chal p h = some true) →
      (∀ chal, S.ShapedFrom chal p h) → S.AcceptsFrom p h := by
  intro p
  induction p with
  | ret b =>
    intro h hrun _
    simpa [runFrom, AcceptsFrom] using hrun fun _ ↦ 0
  | fail =>
    intro h hrun _
    simpa [runFrom] using hrun fun _ ↦ 0
  | read k ih =>
    intro h hrun hsh
    exact ih _ _ hrun hsh
  | sample k ih =>
    intro h hrun hsh c
    refine ih c _ (fun chal ↦ ?_) (fun chal ↦ ?_)
    · have hrun' := hrun (setChal chal h c)
      simp only [runFrom, setChal, ↓reduceIte] at hrun'
      rw [← hrun']
      exact runFrom_congr S _ _ _ _ fun h' hl ↦ (setChal_agree chal h c _ h' hl).symm
    · have hsh' := hsh (setChal chal h c)
      simp only [ShapedFrom, setChal, ↓reduceIte] at hsh'
      rwa [shapedFrom_congr S _ _ _ chal fun h' hl ↦ setChal_agree chal h c _ h' hl] at hsh'
  | grind b k ih =>
    intro h hrun hsh
    exact ih _ hrun hsh
  | commit ht w r k ih =>
    intro h hrun hsh
    exact ⟨(hsh fun _ ↦ 0).1, ih _ hrun fun chal ↦ (hsh chal).2⟩
  | query i ps k ih =>
    intro h hrun hsh
    have h0 := hrun fun _ ↦ 0
    simp only [runFrom] at h0
    split at h0
    · rename_i rows hans
      have hsh' : ∀ chal, PositionsInRange h i ps ∧
          S.ShapedFrom chal (k rows) (h ++ [Ev.query rows]) := fun chal ↦ by
        simpa only [ShapedFrom, hans] using hsh chal
      refine ⟨rows, hans, (hsh' fun _ ↦ 0).1, ih rows _ (fun chal ↦ ?_) fun chal ↦ (hsh' chal).2⟩
      simpa only [runFrom, hans] using hrun chal
    · exact absurd h0 (by simp)

end Strategy

/-! ## The Merkle openings -/

section Merkle

variable (H : Bytes → Digest256)

/-- **The honest pruned opening is accepted**, under the root of a word that fits the commitment,
at positions that are leaves: `openWithHash` reads it and returns the tree's openings. -/
theorem openWithHash_openingBytes {height width row : ℕ} {word : Word}
    (hw : RowShaped width row word) (ps : List ℕ) (hps : ∀ q ∈ ps, q < 2 ^ height)
    (rest : Bytes) :
    openWithHash (m := Id) H (treeRoot H height word) height width row ps
        (rest ++ openingBytes H height row word ps) =
      some (ps.map (openingAt H height word), rest) := by
  have hlt (k : ℕ) (hk : k ≤ height) {q : ℕ} (hq : q ∈ ps) : q / 2 ^ k < 2 ^ (height - k) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' hk]
    exact hps q hq
  have hopen := openWithHash_pruned H (treeNode H height word) (fun q ↦ word (q % 2 ^ height))
    (treeRoot H height word) height width row ps rest (fun q _ ↦ hw.leaf _)
    (fun q hq ↦ by
      rw [treeNode, MerkleTree.nodeOfLevel_zero _ _ (hps q hq), Nat.mod_eq_of_lt (hps q hq)]
      simp [leavesOf, leafHash])
    (fun k hk q hq ↦ MerkleTree.nodeOfLevel_succ (nodeHash H) k height _ _ hk (hlt (k + 1) hk hq))
    (fun q hq ↦ by
      rw [Nat.div_eq_of_lt (hps q hq), treeNode, MerkleTree.nodeOfLevel_top]
      rfl)
  rw [openingBytes, hopen]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hmod := Nat.mod_eq_of_lt (hps q hq)
  simp only [openingAt, MerkleTree.path, MerkleTree.pathOfLevel_eq, hmod, pathAt]
  rfl

end Merkle

/-! ## The simulation -/

section Simulation

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- The roots the compiled verifier holds after the commitments of a history, `rs` the rows the
proof carries of each. -/
def rootsOf (cs : List (ℕ × ℕ × Word)) (rs : List ℕ) : List (Digest256 × ℕ × ℕ × ℕ) :=
  List.zipWith (fun c r ↦ (treeRoot H c.1 c.2.2, c.1, c.2.1, r)) cs rs

/-- The proof-of-work search returns a nonce that passes the check `run` makes. -/
theorem powOk_of_findNonce {bits : ℕ} {o : Bool} {sp : Sponge} {fuel : ℕ} {n : E}
    (hn : findNonce F bits o sp fuel = some n) : powOk bits (powStep F sp n).1 = true := by
  unfold findNonce at hn
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hn
  have h := (List.find?_some hm :)
  simp only [nonceOk, Bool.and_eq_true] at h
  exact h.1

/-- A program in which every proof of work is followed at once by a challenge keeps the
property along a history. -/
theorem grindThenSample_after {p q : VerifierProgram Bool} (hp : GrindThenSample p) {l : List Ev}
    (hl : p.after l = some q) : GrindThenSample q := by
  intro h b k hq
  exact hp (l ++ h) b k (by rw [VerifierProgram.after_append, hl]; exact hq)

/-- An absorption keeps the waiting challenge. -/
theorem absorbI_ground (sp : Sponge) (x : E) (tag : ℕ) : (absorbI F sp x tag).ground = sp.ground := by
  unfold absorbI absorb duplex
  split <;> rfl

/-- A squeeze leaves no challenge waiting. -/
theorem squeezeI_ground (sp : Sponge) : (squeezeI F sp).2.ground = none := by
  unfold squeezeI squeeze
  split
  · rfl
  · unfold duplex
    simp only [Id.run, bind, pure]
    assumption

/-- **The honest prover's transcript passes every check of `P`**, from the sponge `sp` and the
history `h`: the prover's moves, its sponge and its proof-of-work searches as `proveFrom` makes
them. -/
def traceOk (S : Strategy) (fuel : ℕ) : VerifierProgram Bool → Sponge → List Ev → Prop
  | .ret b, _, _ => b = true
  | .fail, _, _ => False
  | .read k, sp, h => sp.ground = none ∧
      traceOk S fuel (k (S.msg h)) (absorbI F sp (S.msg h) dsObserve) (h ++ [Ev.read (S.msg h)])
  | .sample k, sp, h =>
      traceOk S fuel (k (squeezeI F sp).1) (squeezeI F sp).2 (h ++ [Ev.sample (squeezeI F sp).1])
  | .grind b k, sp, h => sp.ground = none ∧ ∃ n, findNonce F b (S.outsideK h) sp fuel = some n ∧
      traceOk S fuel k (powStep F sp n).2 (h ++ [Ev.grind b])
  | .commit ht w r k, sp, h => sp.ground = none ∧ RowShaped w r (S.word h) ∧
      traceOk S fuel k
        (absorbI F (absorbI F sp (digestHalves (treeRoot H ht (S.word h))).1 dsObserve)
          (digestHalves (treeRoot H ht (S.word h))).2 dsObserve)
        (h ++ [Ev.commit ht w (S.word h)])
  | .query i ps k, sp, h => ∃ rows, answer h i ps = some rows ∧ PositionsInRange h i ps ∧
      traceOk S fuel (k rows) sp (h ++ [Ev.query rows])

/-- The commitments of a history each fit the rows the proof carries of them. -/
abbrev RowsShaped (h : List Ev) (rs : List ℕ) : Prop :=
  List.Forall₂ (fun c r ↦ RowShaped c.2.1 r c.2.2) (commits h) rs

private theorem forall₂_getElem? {α β : Type} {R : α → β → Prop} : ∀ {l₁ : List α} {l₂ : List β},
    List.Forall₂ R l₁ l₂ → ∀ {i : ℕ} {a : α}, l₁[i]? = some a → ∃ b, l₂[i]? = some b ∧ R a b
  | _, _, .cons hab _, 0, _, ha => ⟨_, rfl, by
      rw [List.getElem?_cons_zero, Option.some.injEq] at ha
      exact ha ▸ hab⟩
  | _, _, .cons _ ht, i + 1, _, ha => forall₂_getElem? ht (by simpa using ha)

/-- **The simulation, along the transcript.** If the honest prover's run along `p` from `h` at
the sponge `sp` outputs the bytes `bs` and its transcript passes every check of `p`, then `bs` is
a front `f` and a back `b`, and the compiled verifier of `p` from sponge `sp` with the roots of
`h`'s trees accepts on `f`, then any bytes `mid`, then `b`, leaving exactly `mid`. -/
theorem run_proveFrom_trace (S : Strategy) (fuel : ℕ) (p : VerifierProgram Bool) :
    ∀ (h : List Ev) (sp : Sponge) (rs : List ℕ) (bs : Bytes),
      traceOk H F S fuel p sp h → RowsShaped h rs →
      proveFrom H F S fuel p sp h rs = some bs →
      ∃ f b, bs = f ++ b ∧ ∀ (mid : Bytes) (rd : Read), ∃ s',
        runWithHash (m := Id) H F p ⟨sp, f ++ mid ++ b, rootsOf H (commits h) rs, rd⟩ =
          some (true, s') ∧ s'.proof = mid := by
  induction p with
  | fail =>
    intro h sp rs bs ht
    exact absurd ht id
  | ret b =>
    intro h sp rs bs ht _ hp
    simp only [traceOk] at ht
    simp only [proveFrom, Option.some.injEq] at hp
    subst ht hp
    exact ⟨[], [], rfl, fun mid rd ↦ ⟨_, by simp; rfl, rfl⟩⟩
  | read k ih =>
    intro h sp rs bs ht hws hp
    obtain ⟨hg0, ht⟩ := ht
    simp only [proveFrom] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hc : commits (h ++ [Ev.read (S.msg h)]) = commits h := by simp [commits_append, commits]
    obtain ⟨f, b, rfl, hk⟩ := ih _ _ _ rs t ht (by rwa [RowsShaped, hc]) htt
    refine ⟨(S.msg h).toBytes ++ f, b, by simp, fun mid rd ↦ ?_⟩
    obtain ⟨s', hrun, hs⟩ := hk mid { rd with scalars := rd.scalars ++ [S.msg h] }
    rw [hc] at hrun
    exact ⟨s', (runWithHash_read_eq_some_iff H F k _ _).mpr ⟨S.msg h, f ++ mid ++ b,
      by simp only [List.append_assoc]; exact takeScalar_toBytes_append _ _, hg0, hrun⟩, hs⟩
  | sample k ih =>
    intro h sp rs bs ht hws hp
    simp only [proveFrom] at hp
    have hc : commits (h ++ [Ev.sample (squeezeI F sp).1]) = commits h := by
      simp [commits_append, commits]
    obtain ⟨f, b, rfl, hk⟩ := ih _ _ _ rs bs ht (by rwa [RowsShaped, hc]) hp
    refine ⟨f, b, rfl, fun mid rd ↦ ?_⟩
    obtain ⟨s', hrun, hs⟩ := hk mid rd
    rw [hc] at hrun
    refine ⟨s', ?_, hs⟩
    rw [← hrun]
    rfl
  | grind b k ih =>
    intro h sp rs bs ht hws hp
    obtain ⟨hg0, n, hn, ht⟩ := ht
    simp only [proveFrom, hn] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hc : commits (h ++ [Ev.grind b]) = commits h := by simp [commits_append, commits]
    obtain ⟨f, bk, rfl, hk⟩ := ih _ _ rs t ht (by rwa [RowsShaped, hc]) htt
    refine ⟨n.toBytes ++ f, bk, by simp, fun mid rd ↦ ?_⟩
    obtain ⟨s', hrun, hs⟩ := hk mid { rd with scalars := rd.scalars ++ [n] }
    rw [hc] at hrun
    exact ⟨s', (runWithHash_grind_eq_some_iff H F b k _ _).mpr ⟨n, f ++ mid ++ bk,
      by simp only [List.append_assoc]; exact takeScalar_toBytes_append _ _, hg0,
      powOk_of_findNonce F hn, hrun⟩, hs⟩
  | commit ht w r k ih =>
    intro h sp rs bs htr hws hp
    obtain ⟨hg0, hw, htr⟩ := htr
    simp only [proveFrom] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hc : commits (h ++ [Ev.commit ht w (S.word h)]) = commits h ++ [(ht, w, S.word h)] := by
      simp [commits_append, commits]
    have hws' : RowsShaped (h ++ [Ev.commit ht w (S.word h)]) (rs ++ [r]) := by
      rw [RowsShaped, hc]
      exact List.rel_append hws (.cons hw .nil)
    obtain ⟨f, b, rfl, hk⟩ := ih _ _ (rs ++ [r]) t htr hws' htt
    refine ⟨digestBytes (treeRoot H ht (S.word h)) ++ f, b, by simp, fun mid rd ↦ ?_⟩
    obtain ⟨s', hrun, hs⟩ := hk mid
      { rd with scalars := rd.scalars ++ [(digestHalves (treeRoot H ht (S.word h))).1,
          (digestHalves (treeRoot H ht (S.word h))).2] }
    have hroots : rootsOf H (commits h ++ [(ht, w, S.word h)]) (rs ++ [r]) =
        rootsOf H (commits h) rs ++ [(treeRoot H ht (S.word h), ht, w, r)] := by
      rw [rootsOf, List.zipWith_append hws.length_eq]
      rfl
    rw [hc, hroots] at hrun
    refine ⟨s', (runWithHash_commit_eq_some_iff H F ht w r k _ _).mpr
      ⟨(digestHalves (treeRoot H ht (S.word h))).1, (digestHalves (treeRoot H ht (S.word h))).2,
        (digestHalves (treeRoot H ht (S.word h))).2.toBytes ++ (f ++ mid ++ b), f ++ mid ++ b, ?_,
        takeScalar_toBytes_append _ _, hg0, ?_⟩, hs⟩
    · rw [digestBytes_eq_halves]
      simp only [List.append_assoc]
      exact takeScalar_toBytes_append _ _
    · rw [digestOfScalars_digestScalars]
      exact hrun
  | query i ps k ih =>
    intro h sp rs bs htr hws hp
    obtain ⟨rows, hans, hrange, htr⟩ := htr
    simp only [proveFrom] at hp
    split at hp
    · rename_i hc
      simp [answer, hc] at hans
    · rename_i ht w word hc
      obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
      have hrows : rows = ps.map fun q ↦ word (q % 2 ^ ht) := by
        simp only [answer, hc, Option.map_some, Option.some.injEq] at hans
        exact hans.symm
      subst hrows
      obtain ⟨r, hr, hw⟩ := forall₂_getElem? hws hc
      have hcq : commits (h ++ [Ev.query (ps.map fun q ↦ word (q % 2 ^ ht))]) = commits h := by
        simp [commits_append, commits]
      obtain ⟨f, b, rfl, hk⟩ := ih _ _ _ rs t htr (by rwa [RowsShaped, hcq]) htt
      refine ⟨f, b ++ openingBytes H ht (rs.getD i 0) word ps, by simp, fun mid rd ↦ ?_⟩
      obtain ⟨s', hrun, hs⟩ := hk mid
        { rd with openings := rd.openings ++ [ps.map (openingAt H ht word)] }
      rw [hcq] at hrun
      have hroot : (rootsOf H (commits h) rs)[i]? = some (treeRoot H ht word, ht, w, r) := by
        simp [rootsOf, List.getElem?_zipWith, hc, hr]
      have hopen := openWithHash_openingBytes H hw ps (hrange _ hc) (f ++ mid ++ b)
      have hleaves : (ps.map (openingAt H ht word)).map (·.leaf) =
          ps.map fun q ↦ word (q % 2 ^ ht) := by
        rw [List.map_map]
        rfl
      refine ⟨s', (runWithHash_query_eq_some_iff H F i ps k _ _).mpr
        ⟨_, ht, w, r, ps.map (openingAt H ht word), f ++ mid ++ b, hroot, ?_, ?_⟩, hs⟩
      · rw [List.getD_eq_getElem?_getD, hr, Option.getD_some, ← List.append_assoc]
        exact hopen
      · rw [hleaves]
        exact hrun

/-- **The honest transcript passes the checks of the program it follows**, where the strategy
wins from `h`, every proof of work is followed at once by a challenge, and no challenge waits
unless the program starts with one. -/
theorem traceOk_of_acceptsFrom (S : Strategy) (fuel : ℕ) :
    ∀ (p : VerifierProgram Bool) (h : List Ev) (sp : Sponge) (rs : List ℕ) (bs : Bytes),
      S.AcceptsFrom p h → GrindThenSample p → (sp.ground = none ∨ ∃ k, p = .sample k) →
      proveFrom H F S fuel p sp h rs = some bs → traceOk H F S fuel p sp h := by
  intro p
  induction p with
  | ret b => intro _ _ _ _ hacc _ _ _; exact hacc
  | fail => intro _ _ _ _ hacc; exact hacc.elim
  | read k ih =>
    intro h sp rs bs hacc hP hg hp
    have hg0 : sp.ground = none := hg.resolve_right (by simp)
    simp only [proveFrom] at hp
    obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨hg0, ih _ _ _ rs t hacc
      (grindThenSample_after hP (l := [Ev.read (S.msg h)]) (by simp [VerifierProgram.after]))
      (Or.inl ((absorbI_ground F _ _ _).trans hg0)) ht⟩
  | sample k ih =>
    intro h sp rs bs hacc hP _ hp
    simp only [proveFrom] at hp
    exact ih _ _ _ rs bs (hacc _)
      (grindThenSample_after hP (l := [Ev.sample (squeezeI F sp).1])
        (by simp [VerifierProgram.after]))
      (Or.inl (squeezeI_ground F sp)) hp
  | grind b k ih =>
    intro h sp rs bs hacc hP hg hp
    have hg0 : sp.ground = none := hg.resolve_right (by simp)
    obtain ⟨k', rfl⟩ := hP [] b k rfl
    simp only [proveFrom] at hp
    split at hp
    · exact absurd hp (by simp)
    · rename_i n hn
      obtain ⟨t, ht, -⟩ := Option.map_eq_some_iff.mp hp
      exact ⟨hg0, n, hn, ih _ _ rs t hacc
        (grindThenSample_after hP (l := [Ev.grind b]) (by simp [VerifierProgram.after]))
        (Or.inr ⟨k', rfl⟩) ht⟩
  | commit ht w r k ih =>
    intro h sp rs bs hacc hP hg hp
    have hg0 : sp.ground = none := hg.resolve_right (by simp)
    obtain ⟨hw, hacc⟩ := hacc
    simp only [proveFrom] at hp
    obtain ⟨t, htt, -⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨hg0, hw, ih _ _ (rs ++ [r]) t hacc
      (grindThenSample_after hP (l := [Ev.commit ht w (S.word h)])
        (by simp [VerifierProgram.after]))
      (Or.inl ((absorbI_ground F _ _ _).trans ((absorbI_ground F _ _ _).trans hg0))) htt⟩
  | query i ps k ih =>
    intro h sp rs bs hacc hP hg hp
    obtain ⟨rows, hans, hrange, hacc⟩ := hacc
    simp only [proveFrom] at hp
    split at hp
    · rename_i hc
      simp [answer, hc] at hans
    · rename_i ht w word hc
      obtain ⟨t, htt, -⟩ := Option.map_eq_some_iff.mp hp
      have hrows : rows = ps.map fun q ↦ word (q % 2 ^ ht) := by
        simp only [answer, hc, Option.map_some, Option.some.injEq] at hans
        exact hans.symm
      subst hrows
      exact ⟨_, hans, hrange, ih _ _ _ rs t hacc
        (grindThenSample_after hP (l := [Ev.query (ps.map fun q ↦ word (q % 2 ^ ht))])
          (by simp [VerifierProgram.after]))
        (Or.inl (hg.resolve_right (by simp))) htt⟩

/-- **The simulation.** If the strategy wins from `h`, the words committed in `h` fit their
commitments, and the honest prover's output from `h` at sponge `sp` is `bs`, then the compiled
verifier, from sponge `sp` with the roots of `h`'s trees, accepts on `bs`, reading every byte:
`run_proveFrom_trace`, the transcript passing the program's checks (`traceOk_of_acceptsFrom`). -/
theorem run_proveFrom (S : Strategy) (fuel : ℕ) (p : VerifierProgram Bool) (h : List Ev)
    (sp : Sponge) (rs : List ℕ) (bs : Bytes) (rd : Read) (hacc : S.AcceptsFrom p h)
    (hws : RowsShaped h rs) (hP : GrindThenSample p)
    (hg : sp.ground = none ∨ ∃ k, p = .sample k) (hp : proveFrom H F S fuel p sp h rs = some bs) :
    ∃ s', runWithHash (m := Id) H F p ⟨sp, bs, rootsOf H (commits h) rs, rd⟩ =
        some (true, s') ∧ s'.proof = [] := by
  obtain ⟨f, b, rfl, hk⟩ := run_proveFrom_trace H F S fuel p h sp rs bs
    (traceOk_of_acceptsFrom H F S fuel p h sp rs bs hacc hP hg hp) hws hp
  have := hk [] rd
  rwa [List.append_nil] at this

end Simulation

/-! ## Completeness -/

/-- **Completeness of the compilation.** For every hash function `H`, every program `P` whose
proofs of work are each followed at once by a challenge, strategy `S`, seed and fuel: if `S` wins
every interactive run of `P` (whatever the challenges) and its runs are shaped, then every proof
the honest prover produces is accepted by the compiled verifier at `H` and `F`. -/
theorem runProof_prove (H : Bytes → Digest256) (F : KeccakState → KeccakState) (P : VerifierProgram Bool) (S : Strategy)
    (seed : KeccakState) (fuel : ℕ) (hP : GrindThenSample P) {π : Proof}
    (hc : ∀ chal, runI P S chal = some true)
    (hs : ∀ chal, shapedI P S chal)
    (hπ : prove H F P S seed fuel = some π) :
    runProofWithHash (m := Id) H F P seed π = true := by
  have hacc : S.AcceptsFrom P [] :=
    Strategy.acceptsFrom_of_runFrom P [] hc hs
  obtain ⟨s', hrun, hs1⟩ :=
    run_proveFrom H F S fuel P [] ⟨seed, [], none⟩ [] π {} hacc .nil hP (Or.inl rfl) hπ
  simp only [runProofWithHash, bind]
  show (match runWithHash (m := Id) H F P ⟨⟨seed, [], none⟩, π, rootsOf H (commits []) [], {}⟩ with
    | some (true, s) => _ | _ => _) = true
  rw [hrun]
  simp only [hs1, List.isEmpty_nil]
  rfl

/-! ## When the prover produces a proof -/

/-- The proof-of-work search fails exactly when no nonce below `fuel` passes. -/
theorem findNonce_eq_none_iff (F : KeccakState → KeccakState) (bits : ℕ) (o : Bool) (sp : Sponge)
    (fuel : ℕ) :
    findNonce F bits o sp fuel = none ↔ ∀ n < fuel, nonceOk F bits o sp (nonceOf n) = false := by
  unfold findNonce
  simp [List.find?_eq_none]

/-- The honest prover fails only at a failed proof-of-work search: from a history at which the
program is at `p`, if the search succeeds at every `grind` node the program can reach and every
sponge, the prover produces a proof. -/
theorem proveFrom_ne_none (H : Bytes → Digest256) (F : KeccakState → KeccakState) (S : Strategy) (fuel : ℕ)
    {P : VerifierProgram Bool}
    (hg : ∀ h bits k sp o, P.after h = some (.grind bits k) → findNonce F bits o sp fuel ≠ none) :
    ∀ (p : VerifierProgram Bool) (h : List Ev) (sp : Sponge) (rs : List ℕ), P.after h = some p →
      proveFrom H F S fuel p sp h rs ≠ none := by
  intro p
  induction p with
  | ret b => intros; simp [proveFrom]
  | fail => intros; simp [proveFrom]
  | read k ih =>
    intro h sp rs ha
    simp only [proveFrom, ne_eq, Option.map_eq_none_iff]
    exact ih _ _ _ _ (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
  | sample k ih =>
    intro h sp rs ha
    simp only [proveFrom]
    exact ih _ _ _ _ (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
  | grind b k ih =>
    intro h sp rs ha
    simp only [proveFrom]
    split
    · rename_i hn
      exact absurd hn (hg h b k sp _ ha)
    · simp only [ne_eq, Option.map_eq_none_iff]
      exact ih _ _ _ (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
  | commit ht w r k ih =>
    intro h sp rs ha
    simp only [proveFrom, ne_eq, Option.map_eq_none_iff]
    exact ih _ _ _ (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])
  | query i ps k ih =>
    intro h sp rs ha
    simp only [proveFrom]
    split
    · simp
    · simp only [ne_eq, Option.map_eq_none_iff]
      exact ih _ _ _ _ (by rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after])

/-- The honest prover produces a proof as soon as the proof-of-work search succeeds at every
`grind` node of the program, at every sponge. -/
theorem prove_ne_none (H : Bytes → Digest256) (F : KeccakState → KeccakState) (P : VerifierProgram Bool) (S : Strategy)
    (seed : KeccakState) (fuel : ℕ)
    (hg : ∀ h bits k sp o, P.after h = some (.grind bits k) → findNonce F bits o sp fuel ≠ none) :
    prove H F P S seed fuel ≠ none := by
  exact proveFrom_ne_none H F S fuel hg P [] ⟨seed, [], none⟩ [] (VerifierProgram.after.eq_1 P)

/-- **Completeness, conditioned on the proof of work.** A strategy that wins every interactive
run, shaped, gives, for every hash function, an accepted proof whenever every proof-of-work
search finds its nonce below `fuel`. -/
theorem exists_prove_runProof (H : Bytes → Digest256) (F : KeccakState → KeccakState) (P :
    VerifierProgram Bool)
    (S : Strategy) (seed : KeccakState) (fuel : ℕ) (hP : GrindThenSample P)
    (hc : ∀ chal, runI P S chal = some true)
    (hs : ∀ chal, shapedI P S chal)
    (hg : ∀ h bits k sp o, P.after h = some (.grind bits k) → findNonce F bits o sp fuel ≠ none) :
    ∃ π, prove H F P S seed fuel = some π ∧ runProofWithHash (m := Id) H F P seed π = true := by
  obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.mp (prove_ne_none H F P S seed fuel hg)
  exact ⟨π, hπ, runProof_prove H F P S seed fuel hP hc hs hπ⟩

end
end LeanVM.Protocol.Compile
