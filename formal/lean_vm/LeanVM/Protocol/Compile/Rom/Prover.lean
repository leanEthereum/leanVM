/-
  LeanVM.Protocol.Compile.Rom.Prover

  The honest prover of a compiled verifier program with the hash in any monad: the prover of
  `LeanVM.Protocol.Compile.Prover` written so that it runs against the random oracle, with its
  `Id` instance the pure prover, its commutation with simulation, and its query bound.
-/

module

public import LeanVM.Protocol.Compile.Prover
public import LeanVM.Protocol.Compile.Cost
public import Statement.Prover.Run
public import LeanVM.Protocol.WithHash
import LeanVM.ToMathlib.List

/-!
# The honest prover against the random oracles

`proveM H F P S seed fuel` is the honest prover `prove` (`LeanVM.Protocol.Compile.Prover`) with
the hash `H : Bytes → m Digest256` and the permutation `F : KState → m KState` in any monad `m`, as
the verifier `run` is. Its `Id` instance is `prove` (`proveM_id`); at `H = callKeccak256` and
`F = callKeccakF1600` it is an oracle computation, the honest prover of the random-oracle model.

It is written with the statement's pieces (`Statement/Prover/Run.lean`), so that it makes the
moves of the statement's runner `LeanVM.Prover.runFrom` (`LeanVM/Prover/Refine.lean`):

* a commitment builds its Merkle tree once, every level stored (`LeanVM.Prover.buildTreeM`), and
  the trees committed so far are carried along, each with the rows the proof carries of it; an
  opening reads the stored tree (`LeanVM.Prover.Tree.openingBytes`) and queries nothing;
* the proof-of-work search tries the nonces `0, 1, …, fuel - 1` in order, each absorbed into the
  sponge with tag `4` and permuted, the permutation's third lane checked and, where the strategy
  asks it (`outsideK`), its challenge (`absorbNonce`, `LeanVM.Prover.searchM`).

* `simulateQ_proveM`: interpreting the queries of `proveM callKeccak256 callKeccakF1600` by any implementation is
  running `proveM` with that implementation as the hash and the permutation.
* `simulateQ_id_of_look`: a computation whose run against a log's answers returns `r` returns
  `r` against every hash function and permutation that agree with the log.
* `isTotalQueryBound_proveM`: a program of cost `n` at height `h` (`VerifierProgram.CostLE`, in
  quarters) makes the prover query the oracles at most `n · (2^(h + 1) + 2 · fuel + 2)` times, after
  the seed.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Prover (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash searchM findNonceM)
open OracleComp OracleSpec

@[expose] public section

/-! ## The prover with the hash in any monad -/

section ProverM

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- The honest prover from a history `h` at sponge `sp`, the trees of the commitments so far `cs`,
each with its row width (`proveFrom`): each commitment's tree built once, the openings read from
it. -/
def proveFromM (S : Strategy) (fuel : ℕ) {α : Type} :
    VerifierProgram α → Sponge → List Ev → List (Tree × ℕ) → m (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, sp, h, cs => do
    let sp' ← Compile.absorb F sp (S.msg h) dsObserve
    let r ← proveFromM S fuel (k (S.msg h)) sp' (h ++ [Ev.read (S.msg h)]) cs
    pure (r.map ((S.msg h).toBytes ++ ·))
  | .sample k, sp, h, cs => do
    let r ← squeeze F sp
    proveFromM S fuel (k r.1) r.2 (h ++ [Ev.sample r.1]) cs
  | .grind bits k, sp, h, cs => do
    match ← findNonceM F bits (S.outsideK h) sp fuel with
    | none => pure none
    | some n => do
      let r ← absorbNonce F sp n
      let t ← proveFromM S fuel k r.2 (h ++ [Ev.grind bits]) cs
      pure (t.map (n.toBytes ++ ·))
  | .commit ht w row k, sp, h, cs => do
    let tree ← buildTreeWithHash H ht (S.word h)
    let sp0 ← Compile.absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← Compile.absorb F sp0 (digestHalves tree.root).2 dsObserve
    let r ← proveFromM S fuel k sp1 (h ++ [Ev.commit ht w (S.word h)]) (cs ++ [(tree, row)])
    pure (r.map (digestBytes tree.root ++ ·))
  | .query i ps k, sp, h, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      let r ← proveFromM S fuel (k rows) sp (h ++ [Ev.query rows]) cs
      pure (r.map (tree.openingBytes row ps ++ ·))

/-- **The honest prover**, with the hash and the permutation in any monad (`prove`). -/
def proveM (P : VerifierProgram Bool) (S : Strategy) (seed : KeccakState) (fuel : ℕ) : m (Option
    Proof) :=
  proveFromM H F S fuel P ⟨seed, [], none⟩ [] []

end ProverM

/-- The trees of a list of commitments, as `buildTreeM` builds them in `Id`. -/
def treesOf (H : Bytes → Digest256) (cs : List (ℕ × ℕ × Word)) : List Tree :=
  cs.map fun c ↦ buildTreeWithHash (m := Id) H c.1 c.2.2

/-! ## The `Id` instance is the pure prover -/

section Pure

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

theorem parentsM_id (level : Array Digest256) (n : ℕ) :
    parentsWithHash (m := Id) H level n = (Array.range n).map fun j ↦
      H (digestBytes (level.getD (2 * j) default) ++
        digestBytes (level.getD (2 * j + 1) default)) :=
  Array.idRun_mapM

/-- The parents of a level, as arrays. -/
theorem parentsM_id_toArray {k : ℕ} (level : Vector Digest256 (2 ^ (k + 1))) :
    parentsWithHash (m := Id) H level.toArray (2 ^ k) =
      (MerkleTree.parents (nodeHash H) level).toArray := by
  rw [parentsM_id]
  refine Array.ext (by simp) fun j h1 h2 ↦ ?_
  simp only [Array.size_map, Array.size_range] at h1
  have hj1 : 2 * j < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hj2 : 2 * j + 1 < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  simp only [Array.getElem_map, Array.getElem_range, Vector.getElem_toArray,
    MerkleTree.getElem_parents _ _ _ h1, nodeHash]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simpa using hj1), Array.getElem?_eq_getElem (by simpa using hj2)]
  simp

theorem levelsM_id_succ (k : ℕ) (level : Array Digest256) :
    levelsWithHash (m := Id) H (k + 1) level =
      level :: levelsWithHash (m := Id) H k (parentsWithHash (m := Id) H level (2 ^ k)) := rfl

/-- The last level is the root. -/
theorem levelsM_id_root : ∀ (k : ℕ) (level : Vector Digest256 (2 ^ k)),
    ((levelsWithHash (m := Id) H k level.toArray).getD k #[]).getD 0 default =
      MerkleTree.rootOfLevel (nodeHash H) k level
  | 0, level => by
    show level.toArray.getD 0 default = level[0]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp)]
    simp
  | k + 1, level => by
    rw [levelsM_id_succ, List.getD_cons_succ, parentsM_id_toArray, levelsM_id_root k]
    rfl

private theorem toArray_getD {n : ℕ} (level : Vector Digest256 n) (i : ℕ) :
    level.toArray.getD i default = if h : i < n then level[i] else default := by
  rw [Array.getD_eq_getD_getElem?]
  split
  · next h => rw [Array.getElem?_eq_getElem (by simpa using h)]; rfl
  · next h => rw [Array.getElem?_eq_none (by simpa using h)]; rfl

/-- The levels' nodes are the tree's, `default` outside it. -/
theorem levelsM_id_node : ∀ (k : ℕ) (level : Vector Digest256 (2 ^ k)) (l i : ℕ),
    ((levelsWithHash (m := Id) H k level.toArray).getD l #[]).getD i default =
      MerkleTree.nodeOfLevel (nodeHash H) l k level i
  | 0, level, 0, i => toArray_getD level i
  | 0, level, l + 1, i => by
    show ((#[] : Array Digest256)).getD i default = default
    simp
  | k + 1, level, 0, i => toArray_getD level i
  | k + 1, level, l + 1, i => by
    rw [levelsM_id_succ, List.getD_cons_succ, parentsM_id_toArray, levelsM_id_node k]
    rfl

theorem leafDigestsM_id (height : ℕ) (word : Word) :
    leafDigestsWithHash (m := Id) H height word = ((leavesOf height word).map (leafHash H)).toArray := by
  refine (Array.idRun_mapM).trans (Array.ext (by simp) fun j h1 h2 ↦ ?_)
  simp [leavesOf, leafHash]
  rfl

/-- **The root of the tree built once** is `treeRoot`. -/
theorem root_buildTreeM_id (height : ℕ) (word : Word) :
    (buildTreeWithHash (m := Id) H height word).root = treeRoot H height word := by
  show ((levelsWithHash (m := Id) H height (leafDigestsWithHash (m := Id) H height word)).toArray.getD height
    #[]).getD 0 default = _
  simp only [List.getD_toArray, leafDigestsM_id]
  rw [levelsM_id_root]
  rfl

/-- **A node of the tree built once** is `treeNode`. -/
theorem node_buildTreeM_id (height : ℕ) (word : Word) (l i : ℕ) :
    ((buildTreeWithHash (m := Id) H height word).levels.getD l #[]).getD i default =
      treeNode H height word l i := by
  show ((levelsWithHash (m := Id) H height
    (leafDigestsWithHash (m := Id) H height word)).toArray.getD l #[]).getD i default = _
  simp only [List.getD_toArray, leafDigestsM_id]
  exact levelsM_id_node H height _ l i

/-- **A pruned opening read off the tree built once** is `openingBytes`. -/
theorem openingBytes_buildTreeM_id (height row : ℕ) (word : Word) (ps : List ℕ) :
    (buildTreeWithHash (m := Id) H height word).openingBytes row ps =
      openingBytes H height row word ps := by
  rw [Tree.openingBytes_eq, openingBytes]
  exact congrArg (fun node ↦ prunedBytes node (fun q ↦ word (q % 2 ^ height)) height row ps)
    (funext fun l ↦ funext fun i ↦ node_buildTreeM_id H height word l i)

theorem searchM_id (bits : ℕ) (o : Bool) (sp : Sponge) :
    ∀ (count n : ℕ), searchM (m := Id) F bits o sp n count =
      ((List.range' n count).find? fun j ↦ nonceOk F bits o sp (nonceOf j)).map nonceOf
  | 0, _ => rfl
  | count + 1, n => by
    rw [List.range'_succ, List.find?_cons]
    show (if nonceOk F bits o sp (nonceOf n) then _ else _) = _
    split <;> rename_i hp
    · simp only [hp, Option.map_some]; rfl
    · simp only [hp]; exact searchM_id bits o sp count (n + 1)

theorem findNonceM_id (bits : ℕ) (o : Bool) (sp : Sponge) (fuel : ℕ) :
    findNonceM (m := Id) F bits o sp fuel = findNonce F bits o sp fuel := by
  unfold findNonceM findNonce
  rw [searchM_id, List.range_eq_range']

theorem treesOf_append (h : List Ev) (ht w : ℕ) (W : Word) :
    treesOf H (commits (h ++ [Ev.commit ht w W])) = treesOf H (commits h) ++
      ([buildTreeWithHash (m := Id) H ht W] : List Tree) := by
  simp [treesOf, commits_append, commits]

theorem treesOf_append_nil (h : List Ev) (e : Ev) (he : commits [e] = []) :
    treesOf H (commits (h ++ [e])) = treesOf H (commits h) := by
  simp [treesOf, commits_append, he]

/-- The `Id` instance from the trees of a history's commitments, each with its row width, is
`proveFrom` at those widths. -/
theorem proveFromM_id (S : Strategy) (fuel : ℕ) {α : Type} :
    ∀ (p : VerifierProgram α) (sp : Sponge) (h : List Ev) (cs : List (Tree × ℕ)),
      cs.map (·.1) = treesOf H (commits h) →
      proveFromM (m := Id) H F S fuel p sp h cs = proveFrom H F S fuel p sp h (cs.map (·.2))
  | .ret _, _, _, _, _ => rfl
  | .fail, _, _, _, _ => rfl
  | .read k, sp, h, cs, hcs => by
    simp only [proveFromM, proveFrom]
    rw [← proveFromM_id S fuel _ _ _ cs
      (by rw [treesOf_append_nil H h (Ev.read (S.msg h)) rfl]; exact hcs)]
    rfl
  | .sample k, sp, h, cs, hcs => by
    simp only [proveFromM, proveFrom]
    rw [← proveFromM_id S fuel _ _ _ cs
      (by rw [treesOf_append_nil H h (Ev.sample (squeezeI F sp).1) rfl]; exact hcs)]
    rfl
  | .grind bits k, sp, h, cs, hcs => by
    simp only [proveFromM, proveFrom]
    show (match findNonceM (m := Id) F bits (S.outsideK h) sp fuel with
      | none => _ | some n => _) = _
    rw [findNonceM_id]
    cases findNonce F bits (S.outsideK h) sp fuel
    · rfl
    · show Option.map _ (proveFromM (m := Id) H F S fuel k _ _ _) =
        Option.map _ (proveFrom H F S fuel k _ _ _)
      rw [← proveFromM_id S fuel _ _ _ cs
        (by rw [treesOf_append_nil H h (Ev.grind bits) rfl]; exact hcs)]
      rfl
  | .commit ht w row k, sp, h, cs, hcs => by
    simp only [proveFromM, proveFrom]
    show (proveFromM (m := Id) H F S fuel k _ _
      (cs ++ ([(buildTreeWithHash (m := Id) H ht (S.word h), row)] : List (Tree × ℕ)))).map _ = _
    rw [root_buildTreeM_id, proveFromM_id S fuel k _ _ _
      (by rw [List.map_append, hcs, treesOf_append]; rfl), List.map_append]
    rfl
  | .query i ps k, sp, h, cs, hcs => by
    simp only [proveFromM, proveFrom]
    have hi : cs[i]?.map (·.1) =
        (commits h)[i]?.map fun c ↦ buildTreeWithHash (m := Id) H c.1 c.2.2 := by
      rw [← List.getElem?_map, hcs, treesOf, List.getElem?_map]
    have hrow : (cs.map (·.2)).getD i 0 = (cs[i]?.map (·.2)).getD 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [hrow]
    rcases hc : cs[i]? with _ | ⟨tree, row⟩ <;>
      rcases hm : (commits h)[i]? with _ | ⟨ht, w, word⟩ <;>
      simp only [hc, hm, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hi
    · rfl
    · subst hi
      show (proveFromM (m := Id) H F S fuel (k (ps.map fun q ↦ word (q % 2 ^ ht))) sp
          (h ++ [Ev.query (ps.map fun q ↦ word (q % 2 ^ ht))]) cs).map
          ((buildTreeWithHash (m := Id) H ht word).openingBytes row ps ++ ·) = _
      rw [openingBytes_buildTreeM_id, proveFromM_id S fuel _ _ _ cs
        (by rw [treesOf_append_nil H h (Ev.query _) rfl]; exact hcs)]
      rfl

/-- **The `Id` instance is the honest prover.** -/
theorem proveM_id (P : VerifierProgram Bool) (S : Strategy) (seed : KeccakState) (fuel : ℕ) :
    proveM (m := Id) H F P S seed fuel = prove H F P S seed fuel :=
  proveFromM_id H F S fuel P _ [] [] rfl

end Pure

/-! ## Simulation commutes with the prover -/

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_mapM {α β : Type} (f : α → OracleComp KeccakCalls β) :
    ∀ l : List α, simulateQ impl (l.mapM f) = l.mapM fun a ↦ simulateQ impl (f a)
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure]
    congr 1; funext b; rw [simulateQ_mapM f l]

theorem simulateQ_arrayMapM {α β : Type} (f : α → OracleComp KeccakCalls β) (xs : Array α) :
    simulateQ impl (xs.mapM f) = xs.mapM fun a ↦ simulateQ impl (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList, simulateQ_map, simulateQ_mapM]

theorem simulateQ_parentsM (level : Array Digest256) (n : ℕ) :
    simulateQ impl (parentsWithHash callKeccak256 level n) = parentsWithHash (implH impl) level n := by
  simp only [parentsWithHash, simulateQ_arrayMapM, simulateQ_queryH]

theorem simulateQ_levelsM :
    ∀ (k : ℕ) (level : Array Digest256),
      simulateQ impl (levelsWithHash callKeccak256 k level) = levelsWithHash (implH impl) k level
  | 0, _ => by simp [levelsWithHash]
  | k + 1, level => by
    simp only [levelsWithHash, simulateQ_bind, simulateQ_parentsM, simulateQ_pure]
    congr 1; funext up; rw [simulateQ_levelsM k up]

theorem simulateQ_leafDigestsM (height : ℕ) (word : Word) :
    simulateQ impl (leafDigestsWithHash callKeccak256 height word) = leafDigestsWithHash (implH impl) height word := by
  simp only [leafDigestsWithHash, simulateQ_arrayMapM, simulateQ_queryH]

theorem simulateQ_buildTreeM (height : ℕ) (word : Word) :
    simulateQ impl (buildTreeWithHash callKeccak256 height word) = buildTreeWithHash (implH impl) height word := by
  simp only [buildTreeWithHash, simulateQ_bind, simulateQ_leafDigestsM, simulateQ_levelsM,
    simulateQ_pure]

theorem simulateQ_searchM (bits : ℕ) (o : Bool) (sp : Sponge) :
    ∀ (count n : ℕ), simulateQ impl (searchM callKeccakF1600 bits o sp n count) =
      searchM (implF impl) bits o sp n count
  | 0, _ => by simp [searchM]
  | count + 1, n => by
    simp only [searchM, simulateQ_bind, simulateQ_absorbNonce]
    congr 1; funext r
    split
    · simp
    · exact simulateQ_searchM bits o sp count (n + 1)

theorem simulateQ_findNonceM (bits : ℕ) (o : Bool) (sp : Sponge) (fuel : ℕ) :
    simulateQ impl (findNonceM callKeccakF1600 bits o sp fuel) =
      findNonceM (implF impl) bits o sp fuel := by
  unfold findNonceM
  exact simulateQ_searchM impl bits o sp _ _

theorem simulateQ_proveFromM (S : Strategy) (fuel : ℕ) {α : Type} :
    ∀ (p : VerifierProgram α) (sp : Sponge) (h : List Ev) (cs : List (Tree × ℕ)),
      simulateQ impl (proveFromM callKeccak256 callKeccakF1600 S fuel p sp h cs) =
        proveFromM (implH impl) (implF impl) S fuel p sp h cs
  | .ret _, _, _, _ => by simp [proveFromM]
  | .fail, _, _, _ => by simp [proveFromM]
  | .read k, sp, h, cs => by
    simp only [proveFromM, simulateQ_bind, simulateQ_absorb, simulateQ_pure]
    congr 1; funext sp'; rw [simulateQ_proveFromM S fuel]
  | .sample k, sp, h, cs => by
    simp only [proveFromM, simulateQ_bind, simulateQ_squeeze]
    congr 1; funext r; exact simulateQ_proveFromM S fuel _ _ _ _
  | .grind bits k, sp, h, cs => by
    simp only [proveFromM, simulateQ_bind, simulateQ_findNonceM]
    congr 1; funext o
    split
    · simp
    · simp only [simulateQ_bind, simulateQ_absorbNonce, simulateQ_pure]
      congr 1; funext r; rw [simulateQ_proveFromM S fuel]
  | .commit ht w row k, sp, h, cs => by
    simp only [proveFromM, simulateQ_bind, simulateQ_buildTreeM, simulateQ_absorb,
      simulateQ_pure]
    congr 1; funext tree; congr 1; funext sp0; congr 1; funext sp1
    rw [simulateQ_proveFromM S fuel]
  | .query i ps k, sp, h, cs => by
    simp only [proveFromM]
    split
    · simp
    · simp only [simulateQ_bind, simulateQ_pure]
      rw [simulateQ_proveFromM S fuel]

/-- **The prover commutes with simulation.** -/
theorem simulateQ_proveM (P : VerifierProgram Bool) (S : Strategy) (seed : KeccakState) (fuel : ℕ) :
    simulateQ impl (proveM callKeccak256 callKeccakF1600 P S seed fuel) =
      proveM (implH impl) (implF impl) P S seed fuel := by
  simp only [proveM, simulateQ_proveFromM]

end Commute

/-! ## From a log's answers to a hash function and a permutation -/

/-- A hash function and a permutation, as an implementation of the oracles in `Id`. -/
def totalImpl (H : Bytes → Digest256) (F : KeccakState → KeccakState) : QueryImpl KeccakCalls Id
  | .inl x => H x
  | .inr s => F s

theorem implH_totalImpl (H : Bytes → Digest256) (F : KeccakState → KeccakState) :
    implH (totalImpl H F) = H := rfl

theorem implF_totalImpl (H : Bytes → Digest256) (F : KeccakState → KeccakState) :
    implF (totalImpl H F) = F := rfl

/-- **From the log to a hash function and a permutation.** A computation that returns `r` when
every query is answered by the log `ℓ` returns `r` when every query is answered by a hash
function and a permutation that agree with the log. -/
theorem simulateQ_id_of_look {β : Type} (ℓ : Log) (H : Bytes → Digest256) (F : KeccakState → KeccakState)
    (hH : ∀ x u, lookH ℓ x = some u → H x = u) (hF : ∀ s u, lookF ℓ s = some u → F s = u)
    (oa : OracleComp KeccakCalls β) :
    ∀ r : β, simulateQ (lookImpl ℓ) oa = some r → simulateQ (totalImpl H F) oa = r := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro r h
    simp only [simulateQ_pure] at h ⊢
    exact Option.some.inj h
  | query_bind t mx ih =>
    intro r h
    rw [simulateQ_query_bind] at h ⊢
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id] at h ⊢
    change (logLookup ℓ t).bind (fun u ↦ simulateQ (lookImpl ℓ) (mx u)) = some r at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    change simulateQ (totalImpl H F) (mx (totalImpl H F t)) = r
    have ht : totalImpl H F t = u := by
      rcases t with x | s
      · exact hH x u hu
      · exact hF s u hu
    rw [ht]
    exact ih u r h

/-! ## The prover's queries -/

section Queries

theorem isTotalQueryBound_mapM {α β : Type} (f : α → OracleComp KeccakCalls β) (c : ℕ)
    (hf : ∀ a, IsTotalQueryBound (f a) c) :
    ∀ l : List α, IsTotalQueryBound (l.mapM f) (l.length * c)
  | [] => trivial
  | a :: l => by
    simp only [List.mapM_cons, List.length_cons]
    rw [show (l.length + 1) * c = c + (l.length * c + 0) by ring]
    exact isTotalQueryBound_bind (hf a) fun _ ↦ isTotalQueryBound_bind
      (isTotalQueryBound_mapM f c hf l) fun _ ↦ isTotalQueryBound_pure' _ 0


theorem isTotalQueryBound_arrayMapM {α β : Type} (f : α → OracleComp KeccakCalls β) (c : ℕ)
    (hf : ∀ a, IsTotalQueryBound (f a) c) (xs : Array α) :
    IsTotalQueryBound (xs.mapM f) (xs.size * c) := by
  rw [Array.mapM_eq_mapM_toList, map_eq_bind_pure_comp, ← Array.length_toList,
    ← Nat.add_zero (xs.toList.length * c)]
  exact isTotalQueryBound_bind (isTotalQueryBound_mapM f c hf xs.toList) fun _ ↦
    isTotalQueryBound_pure' _ 0

theorem isTotalQueryBound_parentsM (level : Array Digest256) (n : ℕ) :
    IsTotalQueryBound (parentsWithHash callKeccak256 level n) n := by
  have := isTotalQueryBound_arrayMapM (β := Digest256) (fun j : ℕ ↦ callKeccak256 (digestBytes
    (level.getD (2 * j) default) ++ digestBytes (level.getD (2 * j + 1) default))) 1
    (fun _ ↦ isTotalQueryBound_queryH_bind (f := pure) _ fun _ ↦ isTotalQueryBound_pure' _ 0
      |>.mono (by simp)) (Array.range n)
  simpa [parentsWithHash, callKeccak256] using this

theorem isTotalQueryBound_levelsM :
    ∀ (k : ℕ) (level : Array Digest256), IsTotalQueryBound (levelsWithHash callKeccak256 k level) (2 ^ k)
  | 0, _ => trivial
  | k + 1, level => by
    simp only [levelsWithHash]
    rw [show 2 ^ (k + 1) = 2 ^ k + (2 ^ k + 0) by ring]
    exact isTotalQueryBound_bind (isTotalQueryBound_parentsM level _) fun up ↦
      isTotalQueryBound_bind (isTotalQueryBound_levelsM k up) fun _ ↦ isTotalQueryBound_pure' _ 0

theorem isTotalQueryBound_leafDigestsM (height : ℕ) (word : Word) :
    IsTotalQueryBound (leafDigestsWithHash callKeccak256 height word) (2 ^ height) := by
  have := isTotalQueryBound_arrayMapM (β := Digest256) (fun i : ℕ ↦ callKeccak256 ((word i).flatMap K.toBytes))
    1 (fun _ ↦ isTotalQueryBound_queryH_bind (f := pure) _ fun _ ↦ isTotalQueryBound_pure' _ 0
      |>.mono (by simp)) (Array.range (2 ^ height))
  simpa [leafDigestsWithHash, callKeccak256] using this

/-- **A commitment's tree is built with at most `2^(height + 1)` queries.** -/
theorem isTotalQueryBound_buildTreeM (height : ℕ) (word : Word) :
    IsTotalQueryBound (buildTreeWithHash callKeccak256 height word) (2 ^ (height + 1)) := by
  unfold buildTreeWithHash
  rw [show 2 ^ (height + 1) = 2 ^ height + (2 ^ height + 0) by ring]
  exact isTotalQueryBound_bind (isTotalQueryBound_leafDigestsM height word) fun l ↦
    isTotalQueryBound_bind (isTotalQueryBound_levelsM height l) fun _ ↦
      isTotalQueryBound_pure' _ 0

/-- An absorption queries at most once. -/
theorem isTotalQueryBound_absorb_le {β : Type} (sp : Sponge) (x : E) (tag : ℕ)
    {g : Sponge → OracleComp KeccakCalls β} {n : ℕ} (hg : ∀ sp', IsTotalQueryBound (g sp') n) :
    IsTotalQueryBound (Compile.absorb callKeccakF1600 sp x tag >>= g) (n + 1) := by
  rw [absorb_bind]
  split
  · exact isTotalQueryBound_queryF_bind _ fun st ↦ hg _
  · exact (hg _).mono (Nat.le_succ n)

/-- A squeeze queries once. -/
theorem isTotalQueryBound_squeeze_le {β : Type} (sp : Sponge)
    {g : E × Sponge → OracleComp KeccakCalls β} {n : ℕ} (hg : ∀ r, IsTotalQueryBound (g r) n) :
    IsTotalQueryBound (squeeze callKeccakF1600 sp >>= g) (n + 1) := by
  rcases hs : sp.ground with _ | c
  · rw [squeeze_bind hs]
    exact isTotalQueryBound_queryF_bind _ fun st ↦ hg _
  · rw [squeeze_bind_ground hs]
    exact (hg _).mono (Nat.le_succ n)

/-- A proof-of-work step queries at most twice. -/
theorem isTotalQueryBound_absorbNonce_le {β : Type} (sp : Sponge) (n : E)
    {g : UInt64 × Sponge → OracleComp KeccakCalls β} {c : ℕ}
    (hg : ∀ r, IsTotalQueryBound (g r) c) :
    IsTotalQueryBound (absorbNonce callKeccakF1600 sp n >>= g) (c + 2) := by
  rw [absorbNonce_bind]
  exact isTotalQueryBound_absorb_le _ _ _ fun sp' ↦
    isTotalQueryBound_queryF_bind _ fun st ↦ hg _

theorem isTotalQueryBound_searchM (bits : ℕ) (o : Bool) (sp : Sponge) :
    ∀ (count n : ℕ), IsTotalQueryBound (searchM callKeccakF1600 bits o sp n count) (2 * count)
  | 0, _ => trivial
  | count + 1, n => by
    simp only [searchM]
    rw [show 2 * (count + 1) = 2 * count + 2 by ring]
    refine isTotalQueryBound_absorbNonce_le _ _ fun r ↦ ?_
    split
    · trivial
    · exact isTotalQueryBound_searchM bits o sp count (n + 1)

theorem isTotalQueryBound_findNonceM (bits : ℕ) (o : Bool) (sp : Sponge) (fuel : ℕ) :
    IsTotalQueryBound (findNonceM callKeccakF1600 bits o sp fuel) (2 * fuel) := by
  unfold findNonceM
  exact isTotalQueryBound_searchM bits o sp fuel 0

/-- The query cost of one quarter of a program's cost: a commitment builds a
tree of height at most `height`, a proof of work searches `fuel` nonces at two queries each. -/
def proverFactor (height fuel : ℕ) : ℕ := 2 ^ (height + 1) + 2 * fuel + 2

theorem one_le_proverFactor (height fuel : ℕ) : 1 ≤ proverFactor height fuel := by
  unfold proverFactor; exact Nat.succ_le_of_lt (by positivity)

theorem fuel_le_proverFactor (height fuel : ℕ) :
    2 * fuel + 2 ≤ proverFactor height fuel := by
  unfold proverFactor; rw [Nat.add_assoc]; exact Nat.le_add_left _ _

theorem pow_le_proverFactor (height fuel : ℕ) :
    2 ^ (height + 1) + 2 ≤ proverFactor height fuel := by
  unfold proverFactor; exact Nat.add_le_add_right (Nat.le_add_right _ _) 2

/-- **The prover's queries.** The prover runs a program of cost `n` (`VerifierProgram.Costs`, in
quarters) at height `height` with at most `n · proverFactor height fuel` queries. -/
theorem isTotalQueryBound_proveFromM (S : Strategy) (fuel height : ℕ) {α : Type} :
    ∀ (p : VerifierProgram α) (sp : Sponge) (h : List Ev) (cs : List (Tree × ℕ)) (n : ℕ)
      (Q : α → Prop),
      p.Costs height n Q →
      IsTotalQueryBound (proveFromM callKeccak256 callKeccakF1600 S fuel p sp h cs) (n * proverFactor height fuel)
  | .ret _, _, _, _, _, _, _ => trivial
  | .fail, _, _, _, _, _, _ => trivial
  | .read k, sp, h, cs, n, Q, hp => by
    simp only [proveFromM]
    refine (isTotalQueryBound_absorb_le (n := (n - 1) * proverFactor height fuel + 0) _ _ _
      fun sp' ↦ isTotalQueryBound_bind (isTotalQueryBound_proveFromM S fuel height _ sp'
        (h ++ [Ev.read (S.msg h)]) cs (n - 1) Q (hp.2 _)) fun _ ↦
          isTotalQueryBound_pure' _ 0).mono ?_
    have h1 := hp.1
    have hF := one_le_proverFactor height fuel
    generalize proverFactor height fuel = F at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
    omega
  | .sample k, sp, h, cs, n, Q, hp => by
    simp only [proveFromM]
    refine (isTotalQueryBound_squeeze_le (n := (n - 4) * proverFactor height fuel) _
      fun r ↦ isTotalQueryBound_proveFromM S fuel height _ r.2
        (h ++ [Ev.sample r.1]) cs (n - 4) Q (hp.2 _)).mono ?_
    have h1 := hp.1
    have hF := one_le_proverFactor height fuel
    generalize proverFactor height fuel = F at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    nlinarith
  | .grind bits k, sp, h, cs, n, Q, hp => by
    simp only [proveFromM]
    refine (isTotalQueryBound_bind (isTotalQueryBound_findNonceM bits (S.outsideK h) sp fuel)
      (n₂ := (n - 5) * proverFactor height fuel + 0 + 2) fun o ↦ ?_).mono ?_
    · split
      · trivial
      · exact isTotalQueryBound_absorbNonce_le (c := (n - 5) * proverFactor height fuel + 0) _ _
          fun r ↦ isTotalQueryBound_bind
          (isTotalQueryBound_proveFromM S fuel height k r.2 (h ++ [Ev.grind bits]) cs (n - 5) Q
            hp.2) fun _ ↦ isTotalQueryBound_pure' _ 0
    · have h1 := hp.1
      have hF := fuel_le_proverFactor height fuel
      generalize proverFactor height fuel = F at *
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 5 := ⟨n - 5, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul]
      nlinarith
  | .commit ht w row k, sp, h, cs, n, Q, hp => by
    simp only [proveFromM]
    refine (isTotalQueryBound_bind (isTotalQueryBound_buildTreeM ht (S.word h))
      (n₂ := (n - 2) * proverFactor height fuel + 0 + 1 + 1) fun tree ↦
        isTotalQueryBound_absorb_le _ _ _ fun sp0 ↦ isTotalQueryBound_absorb_le _ _ _ fun sp1 ↦
          isTotalQueryBound_bind (isTotalQueryBound_proveFromM S fuel height k sp1
            (h ++ [Ev.commit ht w (S.word h)]) (cs ++ [(tree, row)]) (n - 2) Q hp.2.2.2) fun _ ↦
              isTotalQueryBound_pure' _ 0).mono ?_
    have h1 := hp.2.2.1
    have h2 : 2 ^ (ht + 1) ≤ 2 ^ (height + 1) := Nat.pow_le_pow_right (by norm_num) (by
      have := hp.1; omega)
    have hF := pow_le_proverFactor height fuel
    generalize proverFactor height fuel = F at *
    generalize 2 ^ (height + 1) = A at *
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_mul]
    omega
  | .query i ps k, sp, h, cs, n, Q, hp => by
    simp only [proveFromM]
    split
    · trivial
    · refine (isTotalQueryBound_bind (isTotalQueryBound_proveFromM S fuel height _ sp _ cs
        (n - VerifierProgram.openCost height ps.length) Q (hp.2 _)) fun _ ↦
          isTotalQueryBound_pure' _ 0).mono ?_
      rw [Nat.add_zero]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

/-- **The honest prover's queries**: at most `n · proverFactor height fuel` for a program of
cost `n` at `height`. -/
theorem isTotalQueryBound_proveM {P : VerifierProgram Bool} {height n : ℕ} (hP : P.CostLE height n)
    (S : Strategy) (seed : KeccakState) (fuel : ℕ) :
    IsTotalQueryBound (proveM callKeccak256 callKeccakF1600 P S seed fuel)
      (n * proverFactor height fuel) :=
  isTotalQueryBound_proveFromM S fuel height P ⟨seed, [], none⟩ [] [] n _ hP

end Queries

end
end LeanVM.Protocol.Compile
