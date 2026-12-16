module

public import LeanVM.Pcs.Complete.WithHash
public import LeanVM.Protocol.OpenPruned
public import LeanVM.Protocol.Compile.Rom.Prover

/-!
# An honest script beside a leanPCS program, compiled

`Follows R S P cs`: the prover's script `S` answers every move of the verifier's program `P`
(`PcsProgram`) from the commitments `cs`, each with its height, its leaf width, the words of each
leaf the proof carries, and the committed matrix: a `send` meets a `read`, a commitment meets a
commitment, an opening is at leaves of the commitment that carry at least the row, and the
completion rebuilds each opened leaf from its row. `P` never fails, and a proof of work is followed
at once by a challenge.

`run_runFromWithHash`: the compiled form. For every hash `H` and permutation `F`, if the script
follows the program, every proof the prover's run (`runFromWithHash`) produces is accepted by the
verifier's run (`runWithHash`) from the same sponge and the roots of the same trees, with every byte
read.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree buildTreeWithHash)

/-- The commitments in place: for each, its height, its leaf width, the words of each leaf the
proof carries, and the committed matrix. -/
abbrev Commits : Type := List (Nat × Nat × Nat × Word)

/-- **The script `S` follows the program `P`** from the commitments `cs`: it meets every move of
`P` with a move of the same kind, an opening at leaves of a commitment in place that carry at least
the row and that the completion rebuilds from the row, and a proof of work followed at once by a
challenge. Where `P` returns, `S` returns too, the results
related by `R` at the commitments then in place. `P` never fails. -/
def Follows {α β : Type} (R : Commits → α → β → Prop) :
    Script α → PcsProgram β → Commits → Prop
  | .ret a, .ret b, cs => R cs a b
  | .send x k, .read k', cs => Follows R k (k' x) cs
  | .sample k, .sample k', cs => ∀ c, Follows R (k c) (k' c) cs
  | .grind k, .grind _ k', cs => (∃ k'', k' = .sample k'') ∧ Follows R k k' cs
  | .commit W k, .commit ht w r k', cs => Follows R k k' (cs ++ [(ht, w, r, W)])
  | .query k, .query i ps c k', cs =>
    ∃ C, cs[i]? = some C ∧ (∀ q ∈ ps, q < 2 ^ C.1 ∧ C.2.2.1 ≤ (C.2.2.2 q).length ∧
      c q (List.replicate (C.2.1 - C.2.2.1) 0 ++ (C.2.2.2 q).take C.2.2.1) = C.2.2.2 q) ∧
      Follows R (k (ps.map C.2.2.2)) (k' (ps.map C.2.2.2)) cs
  | _, _, _ => False

/-- The prover's trees of the commitments, each with the words of a leaf the proof carries. -/
def treesOf (H : Bytes → Digest256) (cs : Commits) : List (Tree × Nat) :=
  cs.map fun c ↦ (Id.run (buildTreeWithHash H c.1 c.2.2.2), c.2.2.1)

/-- The verifier's roots of the commitments. -/
def rootsOf (H : Bytes → Digest256) (cs : Commits) : List (Digest256 × Nat × Nat × Nat) :=
  cs.map fun c ↦ ((Id.run (buildTreeWithHash H c.1 c.2.2.2)).root, c.1, c.2.1, c.2.2.1)

/-! ## The opening -/

/-- The leaves the opening reads, each completed: `readLeaves`' leaves, each completed. -/
theorem foldlM_complete (width row : Nat) (c : Nat → List K → List K) :
    ∀ (qs : List Nat) (acc : List (Nat × List K)) (bytes : Bytes),
      qs.foldlM (m := Option) (init := (acc.map fun p ↦ (p.1, c p.1 p.2), bytes))
        (fun (acc, bytes) q ↦ (takeRowBack row bytes).map fun (words, bytes) ↦
          (acc ++ [(q, c q (List.replicate (width - row) 0 ++ words))], bytes)) =
      (readLeaves width row qs acc bytes).map fun r ↦
        (r.1.map fun p ↦ (p.1, c p.1 p.2), r.2)
  | [], acc, bytes => rfl
  | q :: qs, acc, bytes => by
    simp only [readLeaves, List.foldlM_cons]
    rcases takeRowBack row bytes with _ | ⟨words, rest⟩
    · rfl
    · simp only [Option.map_some, bind, Option.bind_some]
      have := foldlM_complete width row c qs (acc ++ [(q, List.replicate (width - row) 0 ++ words)])
        rest
      simp only [List.map_append, List.map_cons, List.map_nil] at this
      exact this

private theorem mapM_id' {α β : Type} (f : α → Id β) : ∀ l : List α, l.mapM f = l.map f
  | [] => rfl
  | a :: l => by rw [List.mapM_cons, mapM_id' f l]; rfl

/-- **`openWithHash` in `Id`**: the completed leaves, their digests, the climb, the root's check and
each position's opening. -/
theorem openWithHash_id_eq (H : Bytes → Digest256) (root : Digest256) (height width row : Nat)
    (c : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    openWithHash (M := Id) H root height width row c ps bytes =
      match (ps.eraseDups.mergeSort (· ≤ ·)).foldlM (m := Option)
          (init := (([] : List (Nat × List K)), bytes)) (fun (acc, bytes) q ↦
            (takeRowBack row bytes).map fun (words, bytes) ↦
              (acc ++ [(q, c q (List.replicate (width - row) 0 ++ words))], bytes)) with
      | none => none
      | some (leaves, bytes) =>
        match climbLevelsWithHash (m := Id) H height
          (leaves.map fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) bytes with
        | none => none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩), bytes)
          else none := by
  unfold openWithHash
  dsimp only
  split
  next heq => simp only [heq]; rfl
  next leaves b heq => simp only [heq]; rw [mapM_id']; rfl

/-- **The pruned opening of a labelled tree is accepted with completed leaves**: for rows of
`row` words and a labelling consistent along the paths of the positions (the leaves' nodes the
hashes of the completed leaves, each parent the hash of its children, the `height`-th nodes the
root), `openWithHash` reads `prunedBytes` and returns, at each position, the completed leaf and
the labelling's path, with the bytes before them. -/
theorem openWithHash_pruned (H : Bytes → Digest256) (node : Nat → Nat → Digest256)
    (rowAt : Nat → List K) (c : Nat → List K → List K) (root : Digest256)
    (height width row : Nat) (ps : List Nat) (rest : Bytes)
    (hrow : ∀ q ∈ ps, (rowAt q).length = row)
    (h0 : ∀ q ∈ ps, node 0 q =
      H ((c q (List.replicate (width - row) 0 ++ rowAt q)).flatMap K.toBytes))
    (hnode : ∀ k < height, ∀ q ∈ ps, node (k + 1) (q / 2 ^ (k + 1)) =
      H (digestBytes (node k (2 * (q / 2 ^ (k + 1)))) ++
        digestBytes (node k (2 * (q / 2 ^ (k + 1)) + 1))))
    (hroot : ∀ q ∈ ps, node height (q / 2 ^ height) = root) :
    openWithHash (M := Id) H root height width row c ps
        (rest ++ prunedBytes node rowAt height row ps) =
      some (ps.map fun q ↦
        ⟨q, c q (List.replicate (width - row) 0 ++ rowAt q), pathAt node height q⟩, rest) := by
  set leafAt : Nat → List K := fun q ↦ List.replicate (width - row) 0 ++ rowAt q
  have hasc := distinctPositions_pairwise ps
  have hmem {q : Nat} : q ∈ distinctPositions ps ↔ q ∈ ps := mem_distinctPositions
  have hrows : leafRows rowAt row (distinctPositions ps) =
      leafRows leafAt row (distinctPositions ps) := by
    refine List.map_congr_left fun q hq ↦ ?_
    have hl := hrow q (hmem.mp hq)
    simp only [leafAt, List.length_append, List.length_replicate, hl, Nat.add_sub_cancel,
      List.drop_left' (List.length_replicate ..), Nat.sub_self, List.drop_zero]
  have hbytes : prunedBytes node rowAt height row ps = prunedBytes node leafAt height row ps := by
    simp only [prunedBytes, prunedTokens, hrows]
  have hclimb := climbLevelsWithHash_pruned H node height 0 (distinctPositions ps) rest hasc
    fun k hk q hq ↦ by simpa using hnode k hk q (hmem.mp hq)
  have htop : ((prunedLevels node 0 height (distinctPositions ps)).2.map
      fun i ↦ (i, node (0 + height) i)).all (·.2 = root) = true := by
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_prunedLevels_snd node height 0 _ p hp
    simpa using hroot q (hmem.mp hq)
  set S := (prunedSiblings node 0 height (distinctPositions ps)).reverse.flatten
  set L := (leafRows leafAt row (distinctPositions ps)).reverse.flatten
  have hread : readLeaves width row (distinctPositions ps) [] (rest ++ S ++ L) =
      some ((distinctPositions ps).map fun q ↦ (q, leafAt q), rest ++ S) := by
    have := readLeaves_pruned (width := width) (row := row) leafAt (distinctPositions ps) []
      (rest ++ S) fun q hq ↦ ⟨rowAt q, hrow q (hmem.mp hq), rfl⟩
    simpa using this
  have hfold := foldlM_complete width row c (distinctPositions ps) [] (rest ++ S ++ L)
  rw [hread] at hfold
  simp only [List.map_nil, Option.map_some, List.map_map] at hfold
  have hnodes : ((distinctPositions ps).map ((fun p ↦ (p.1, c p.1 p.2)) ∘ fun q ↦ (q, leafAt q))).map
      (fun p ↦ (p.1, H (p.2.flatMap K.toBytes))) =
      (distinctPositions ps).map fun q ↦ (q, node 0 q) := by
    rw [List.map_map]
    exact List.map_congr_left fun q hq ↦ congrArg (Prod.mk q) (h0 q (hmem.mp hq)).symm
  have hgoal : rest ++ prunedBytes node rowAt height row ps = rest ++ S ++ L := by
    rw [hbytes, prunedBytes, prunedTokens, List.reverse_append, List.flatten_append,
      List.append_assoc]
  rw [hgoal, openWithHash_id_eq]
  simp only [distinctPositions] at hfold hnodes hclimb htop hasc
  rw [hfold]
  dsimp only
  rw [hnodes, hclimb]
  dsimp only
  simp only [htop, ↓reduceIte]
  refine congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl)
  have hq' := hmem.mpr hq
  have hfind : ((distinctPositions ps).map ((fun p ↦ (p.1, c p.1 p.2)) ∘ fun q ↦
      (q, leafAt q))).find? (·.1 = q) = some (q, c q (leafAt q)) :=
    find?_of_pairwise (x := (q, c q (leafAt q)))
      (by
        have hm : (distinctPositions ps).map ((fun x : Nat × List K ↦ x.1) ∘
            (fun p ↦ (p.1, c p.1 p.2)) ∘ fun q ↦ (q, leafAt q)) = distinctPositions ps := by
          rw [show ((fun x : Nat × List K ↦ x.1) ∘ (fun p ↦ (p.1, c p.1 p.2)) ∘
            fun q ↦ (q, leafAt q)) = id from rfl, List.map_id]
        rw [List.map_map, hm]
        exact distinctPositions_pairwise ps)
      (List.mem_map.mpr ⟨q, hq', rfl⟩)
  simp only [distinctPositions] at hfind hq'
  rw [hfind, siblingsOf_prunedLevels node height 0 _ q hasc hq']
  simp [pathAt, leafAt]

/-- **The honest opening of a tree is accepted, its leaves completed**: under the root of the tree
of a word, at positions that are leaves, the opening the prover reads off the tree with `row` words
of each leaf carried is accepted, each leaf rebuilt by the completion, when the completion of each
row is the leaf. -/
theorem openWithHash_rowTree (H : Bytes → Digest256) {height width row : Nat} {W : Word}
    (c : Nat → List K → List K) (ps : List Nat) (hps : ∀ q ∈ ps, q < 2 ^ height)
    (hrow : ∀ q ∈ ps, row ≤ (W q).length)
    (hc : ∀ q ∈ ps, c q (List.replicate (width - row) 0 ++ (W q).take row) = W q)
    (rest : Bytes) :
    openWithHash (M := Id) H (Id.run (buildTreeWithHash H height W)).root height width row c ps
        (rest ++ ({ Id.run (buildTreeWithHash H height W) with
          word := fun x ↦ ((Id.run (buildTreeWithHash H height W)).word x).take row } :
            Tree).openingBytes row ps) =
      some (ps.map fun q ↦ ⟨q, W q, pathAt (treeNode H height W) height q⟩, rest) := by
  have hlt (k : Nat) (hk : k ≤ height) {q : Nat} (hq : q ∈ ps) : q / 2 ^ k < 2 ^ (height - k) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, Nat.add_sub_cancel' hk]
    exact hps q hq
  have hbytes : ({ Id.run (buildTreeWithHash H height W) with
      word := fun x ↦ ((Id.run (buildTreeWithHash H height W)).word x).take row } :
        Tree).openingBytes row ps =
      prunedBytes (treeNode H height W) (fun q ↦ (W (q % 2 ^ height)).take row) height row ps := by
    rw [Tree.openingBytes_eq]
    exact congrArg (fun node ↦ prunedBytes node (fun q ↦ (W (q % 2 ^ height)).take row) height
      row ps) (funext fun l ↦ funext fun i ↦ node_buildTreeM_id H height W l i)
  rw [hbytes, show (Id.run (buildTreeWithHash H height W)).root = treeRoot H height W from
    root_buildTreeM_id H height W]
  have hopen := openWithHash_pruned H (treeNode H height W)
    (fun q ↦ (W (q % 2 ^ height)).take row) c (treeRoot H height W) height width row ps rest
    (fun q hq ↦ by
      rw [Nat.mod_eq_of_lt (hps q hq), List.length_take]
      exact Nat.min_eq_left (hrow q hq))
    (fun q hq ↦ by
      rw [treeNode, MerkleTree.nodeOfLevel_zero _ _ (hps q hq), Nat.mod_eq_of_lt (hps q hq),
        hc q hq]
      simp [leavesOf, leafHash])
    (fun k hk q hq ↦ MerkleTree.nodeOfLevel_succ (nodeHash H) k height _ _ hk (hlt (k + 1) hk hq))
    (fun q hq ↦ by
      rw [Nat.div_eq_of_lt (hps q hq), treeNode, MerkleTree.nodeOfLevel_top]
      rfl)
  refine hopen.trans (congrArg some (Prod.ext (List.map_congr_left fun q hq ↦ ?_) rfl))
  rw [Nat.mod_eq_of_lt (hps q hq), hc q hq]

/-! ## The simulation -/

theorem treesOf_append (H : Bytes → Digest256) (cs : Commits) (c : Nat × Nat × Nat × Word) :
    treesOf H (cs ++ [c]) = treesOf H cs ++ [(Id.run (buildTreeWithHash H c.1 c.2.2.2), c.2.2.1)] := by
  simp [treesOf]

theorem rootsOf_append (H : Bytes → Digest256) (cs : Commits) (c : Nat × Nat × Nat × Word) :
    rootsOf H (cs ++ [c]) =
      rootsOf H cs ++ [((Id.run (buildTreeWithHash H c.1 c.2.2.2)).root, c.1, c.2.1, c.2.2.1)] := by
  simp [rootsOf]

/-- An absorption keeps the waiting challenge. -/
theorem absorb_ground (F : KeccakState → KeccakState) (sp : Sponge) (x : E) (t : Nat) :
    (absorb (m := Id) F sp x t).ground = sp.ground := by
  unfold absorb duplex
  split <;> rfl

/-- A squeeze leaves no challenge waiting. -/
theorem squeeze_ground (F : KeccakState → KeccakState) (sp : Sponge) :
    (squeeze (m := Id) F sp).2.ground = none := by
  unfold squeeze
  split
  · rfl
  · unfold duplex
    simp only [bind, pure]
    assumption

/-- **The simulation.** If `S` follows `P` from the commitments `cs`, no challenge waits unless
`P` samples first, and the prover's run from the sponge `sp` outputs `bs`, then `bs` is a front `f`
and a back `b`, and the verifier's run of `P` from `sp` and the roots of `cs` on `f`, then any bytes
`mid`, then `b`, accepts with exactly `mid` left, at a result related by `R` to the script's. -/
theorem run_runFromWithHash_split (H : Bytes → Digest256) (F : KeccakState → KeccakState)
    (fuel : Nat) {α β : Type} {R : Commits → α → β → Prop} (P : PcsProgram β) :
    ∀ (S : Script α) (cs : Commits) (sp : Sponge) (bs : Bytes), Follows R S P cs →
      (sp.ground = none ∨ ∃ k, P = .sample k) →
      runFromWithHash (M := Id) H F fuel P (some S) sp (treesOf H cs) = some bs →
      ∃ f b, bs = f ++ b ∧ ∀ (mid : Bytes) (rd : Read), ∃ res s',
        runWithHash (M := Id) H F P ⟨sp, f ++ mid ++ b, rootsOf H cs, rd⟩ = some (res, s') ∧
          s'.proof = mid ∧ ∃ a cs', R cs' a res := by
  induction P with
  | ret b =>
    intro S cs sp bs hf _ hp
    cases S <;> simp only [Follows] at hf
    simp only [runFromWithHash] at hp
    cases hp
    exact ⟨[], [], rfl, fun mid rd ↦ ⟨b, _, rfl, by simp, _, _, hf⟩⟩
  | fail =>
    intro S cs sp bs hf
    cases S <;> simp only [Follows] at hf
  | read k ih =>
    intro S cs sp bs hf hg hp
    cases S <;> simp only [Follows] at hf
    rename_i x S
    have hg0 : sp.ground = none := by
      rcases hg with hg | ⟨k', hk'⟩
      · exact hg
      · cases hk'
    simp only [runFromWithHash, Script.msgOf, Script.afterSend] at hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨f, b, rfl, hk⟩ := ih x S cs _ t hf (.inl (by rw [absorb_ground]; exact hg0)) ht
    refine ⟨x.toBytes ++ f, b, by simp, fun mid rd ↦ ?_⟩
    obtain ⟨res, s', hrun, hs, hR⟩ := hk mid { rd with scalars := rd.scalars ++ [x] }
    refine ⟨res, s', ?_, hs, hR⟩
    have htake : takeScalar (x.toBytes ++ f ++ mid ++ b) = some (x, f ++ mid ++ b) := by
      simp only [List.append_assoc]
      exact takeScalar_toBytes_append _ _
    simp only [runWithHash, htake, hg0]
    exact hrun
  | sample k ih =>
    intro S cs sp bs hf _ hp
    cases S <;> simp only [Follows] at hf
    rename_i S
    simp only [runFromWithHash, Script.afterSample] at hp
    obtain ⟨f, b, rfl, hk⟩ := ih _ (S (squeeze (m := Id) F sp).1) cs _ bs (hf _)
      (.inl (squeeze_ground F sp)) hp
    refine ⟨f, b, rfl, fun mid rd ↦ ?_⟩
    obtain ⟨res, s', hrun, hs, hR⟩ := hk mid rd
    exact ⟨res, s', hrun, hs, hR⟩
  | grind bits k ih =>
    intro S cs sp bs hf hg hp
    cases S <;> simp only [Follows] at hf
    rename_i S
    obtain ⟨⟨k'', rfl⟩, hf⟩ := hf
    have hg0 : sp.ground = none := by
      rcases hg with hg | ⟨k', hk'⟩
      · exact hg
      · cases hk'
    simp only [runFromWithHash, Script.afterGrind] at hp
    rw [findNonceM_id] at hp
    rcases hn : findNonce F bits sp fuel with _ | n
    · rw [hn] at hp
      cases hp
    rw [hn] at hp
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨f, b, rfl, hk⟩ := ih S cs _ t hf (.inr ⟨k'', rfl⟩) ht
    refine ⟨n.toBytes ++ f, b, by simp, fun mid rd ↦ ?_⟩
    obtain ⟨res, s', hrun, hs, hR⟩ := hk mid { rd with scalars := rd.scalars ++ [n] }
    refine ⟨res, s', ?_, hs, hR⟩
    have htake : takeScalar (n.toBytes ++ f ++ mid ++ b) = some (n, f ++ mid ++ b) := by
      simp only [List.append_assoc]
      exact takeScalar_toBytes_append _ _
    have hpow := powOk_of_findNonce F hn
    simp only [runWithHash, htake, hg0]
    change (if powOk bits (absorbNonce (m := Id) F sp n).1 = true then _ else _) = _
    simp only [powStep, Id.run] at hpow
    simp only [hpow, ↓reduceIte]
    exact hrun
  | commit ht w r k ih =>
    intro S cs sp bs hf hg hp
    cases S <;> simp only [Follows] at hf
    rename_i W S
    have hg0 : sp.ground = none := by
      rcases hg with hg | ⟨k', hk'⟩
      · exact hg
      · cases hk'
    simp only [runFromWithHash, Script.wordOf, Script.afterCommit] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    have htt' : runFromWithHash (M := Id) H F fuel k (some S)
        (absorb (m := Id) F (absorb (m := Id) F sp
          (digestHalves (Id.run (buildTreeWithHash H ht W)).root).1 dsObserve)
          (digestHalves (Id.run (buildTreeWithHash H ht W)).root).2 dsObserve)
        (treesOf H (cs ++ [(ht, w, r, W)])) = some t := by
      rw [treesOf_append]
      exact htt
    obtain ⟨f, b, rfl, hk⟩ := ih S _ _ t hf
      (.inl (by rw [absorb_ground, absorb_ground]; exact hg0)) htt'
    refine ⟨digestBytes (Id.run (buildTreeWithHash H ht W)).root ++ f, b,
      by simp only [List.append_assoc]; rfl, fun mid rd ↦ ?_⟩
    obtain ⟨res, s', hrun, hs, hR⟩ := hk mid
      { rd with scalars := rd.scalars ++ [(digestHalves (Id.run (buildTreeWithHash H ht W)).root).1,
          (digestHalves (Id.run (buildTreeWithHash H ht W)).root).2] }
    refine ⟨res, s', ?_, hs, hR⟩
    have htake : takeDigest (digestBytes (Id.run (buildTreeWithHash H ht W)).root ++ f ++ mid ++ b) =
        some ((Id.run (buildTreeWithHash H ht W)).root, f ++ mid ++ b) := by
      simp only [List.append_assoc]
      exact takeDigest_digestBytes_append _ _
    rw [rootsOf_append] at hrun
    simp only [runWithHash, htake, hg0]
    exact hrun
  | query i ps c k ih =>
    intro S cs sp bs hf hg hp
    cases S <;> simp only [Follows] at hf
    rename_i S
    obtain ⟨C, hC, hQ, hf⟩ := hf
    obtain ⟨ht, w, r, W⟩ := C
    have htree : (treesOf H cs)[i]? = some (Id.run (buildTreeWithHash H ht W), r) := by
      simp [treesOf, hC]
    have hroot : (rootsOf H cs)[i]? =
        some ((Id.run (buildTreeWithHash H ht W)).root, ht, w, r) := by
      simp [rootsOf, hC]
    have hrows : ps.map (fun x ↦ (Id.run (buildTreeWithHash H ht W)).word
        (x % 2 ^ (Id.run (buildTreeWithHash H ht W)).height)) = ps.map W := by
      refine List.map_congr_left fun q hq ↦ ?_
      show W (q % 2 ^ ht) = W q
      rw [Nat.mod_eq_of_lt (hQ q hq).1]
    simp only [runFromWithHash, htree, hrows, Script.afterQuery] at hp
    obtain ⟨t, htt, rfl⟩ := Option.map_eq_some_iff.mp hp
    have hg0 : sp.ground = none := by
      rcases hg with hg | ⟨k', hk'⟩
      · exact hg
      · cases hk'
    obtain ⟨f, b, rfl, hk⟩ := ih (ps.map W) (S (ps.map W)) cs sp t hf (.inl hg0) htt
    refine ⟨f, b ++ ({ Id.run (buildTreeWithHash H ht W) with
      word := fun x ↦ ((Id.run (buildTreeWithHash H ht W)).word x).take r } :
        Tree).openingBytes r ps, by simp, fun mid rd ↦ ?_⟩
    obtain ⟨res, s', hrun, hs, hR⟩ := hk mid
      { rd with openings := rd.openings ++
        [ps.map fun q ↦ ⟨q, W q, pathAt (treeNode H ht W) ht q⟩] }
    refine ⟨res, s', ?_, hs, hR⟩
    have hopen := openWithHash_rowTree H c ps (fun q h ↦ (hQ q h).1) (fun q h ↦ (hQ q h).2.1)
      (fun q h ↦ (hQ q h).2.2) (f ++ mid ++ b)
    have hleaves : (ps.map fun q ↦ (⟨q, W q, pathAt (treeNode H ht W) ht q⟩ : Opening)).map
        (·.leaf) = ps.map W := by
      rw [List.map_map]
      rfl
    simp only [runWithHash, hroot, ← List.append_assoc, hopen]
    change runWithHash (M := Id) H F (k ((ps.map fun q ↦
        (⟨q, W q, pathAt (treeNode H ht W) ht q⟩ : Opening)).map (·.leaf)))
      { sponge := sp, proof := f ++ mid ++ b, roots := rootsOf H cs,
        read := { rd with openings := rd.openings ++
          [ps.map fun q ↦ ⟨q, W q, pathAt (treeNode H ht W) ht q⟩] } } = some (res, s')
    rw [hleaves]
    exact hrun

/-- **The compiled run of a script that follows the program.** For every hash `H` and permutation
`F`: if `S` follows `P` from the commitments `cs`, then every proof the prover's run produces from
the sponge `sp` and the trees of `cs` is accepted by the verifier's run of `P` from the same sponge
and the roots of `cs`, every byte read, at a result related by `R` to one of the script's. -/
theorem run_runFromWithHash (H : Bytes → Digest256) (F : KeccakState → KeccakState) (fuel : Nat)
    {α β : Type} {R : Commits → α → β → Prop} (S : Script α) (P : PcsProgram β) (cs : Commits)
    (hf : Follows R S P cs) (sp : Sponge) (hsp : sp.ground = none) (proof : Bytes)
    (hp : runFromWithHash (M := Id) H F fuel P (some S) sp (treesOf H cs) = some proof)
    (rd : Read) :
    ∃ b s, runWithHash (M := Id) H F P ⟨sp, proof, rootsOf H cs, rd⟩ = some (b, s) ∧
      s.proof = [] ∧ ∃ a cs', R cs' a b := by
  obtain ⟨f, b, rfl, hk⟩ := run_runFromWithHash_split H F fuel P S cs sp proof hf (.inl hsp) hp
  obtain ⟨res, s', hrun, hs, hR⟩ := hk [] rd
  exact ⟨res, s', by simpa using hrun, hs, hR⟩

end LeanPcs.Complete

end
