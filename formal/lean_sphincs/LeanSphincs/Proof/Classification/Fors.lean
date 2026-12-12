module

public import LeanSphincs.Proof.Classification.Chain

@[expose] public section

/-! Deterministic extraction for the FORS opening: an opening that recovers the canonical FORS key is
canonical in every tree, or a query of the verifier is a `RootsMatch`, a `LeafMatch` or a `NodeMatch`. -/

open OracleComp OracleSpec

namespace leanSphincs.Security

variable [Params] [ShakeTable]
open Concrete

namespace Fors

/-- The node domain of a FORS tree at a level and node index (outside the tree's levels, the root's). -/
def forsDomain (index : Index) (κ : FTree) (height position : Nat) : HashDomain :=
  if hheight : 0 < height ∧ height ≤ forsHeight then
    .forsNode index κ ⟨height - 1, by omega⟩ ⟨position % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else .forsNode index κ rootLevel 0

def extendPath (path : Fin forsHeight → Digest) (level : Nat) : Digest :=
  if hlevel : level < forsHeight then path ⟨level, hlevel⟩ else 0

omit [ShakeTable] in
theorem merkleFold_forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) (levels : Nat) (hlevels : levels ≤ forsHeight) (value : Digest) :
    merkleFold parameter (forsDomain index κ) leaf.val (extendPath path) levels value =
      (forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have hl : levels < forsHeight := by omega
      rw [merkleFold, forsFold, ih (by omega)]
      apply bind_congr
      intro current
      rw [dite_eq_left hl]
      have hdom : forsDomain index κ (levels + 1) (leaf.val / 2 ^ (levels + 1)) =
          .forsNode index κ ⟨levels, hl⟩ ⟨leaf.val / 2 ^ (levels + 1),
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩ := by
        rw [forsDomain, dite_eq_left ⟨by omega, by omega⟩]
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt))
      rw [hdom, extendPath, dite_eq_left hl]
      cases leaf.val.testBit levels <;> rfl

section Tree

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)
  (seed : MasterSeed)

def canonicalPath (leaf : FLeaf) (level : Fin forsHeight) : Digest :=
  Completeness.forsNodeValue f parameter index κ seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)

def leafValue (leaf : FLeaf) (secret : Digest) : Digest :=
  evalWithAnswerFn f (forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest)

/-- The root an opening reaches: its leaf folded through all `a` levels. -/
def rootReached (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest) : Digest :=
  evalWithAnswerFn f (forsFold parameter index κ leaf path forsHeight
    (leafValue f parameter index κ leaf secret) : OracleComp HashSpec Digest)

theorem leafValue_canonical (leaf : FLeaf) :
    leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf) =
      Completeness.forsNodeValue f parameter index κ seed 0 leaf.val := by
  rw [Completeness.forsNodeValue_zero, leafValue, forsLeafHash, Completeness.eval_tweakableHash]
  rfl

theorem canonical_root (leaf : FLeaf) :
    rootReached f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)
      (canonicalPath f parameter index κ seed leaf) =
        Completeness.rootValue f parameter index seed κ := by
  rw [rootReached, leafValue_canonical,
    Completeness.eval_forsFold_path f parameter index κ seed leaf _ _ le_rfl (fun _ _ _ => rfl),
    Nat.div_eq_of_lt leaf.isLt]
  rfl

/-- A selected secret differs but its leaf query produces the canonical leaf. -/
def LeafMatch (leaf : FLeaf) (secret : Digest) : Prop :=
  secret ≠ Completeness.forsSecretValue f parameter index κ seed leaf ∧
  leafValue f parameter index κ leaf secret =
    leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)

/-- A node query on this opening hits the canonical value at the same tree address. -/
def NodeMatch (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest) (level : Nat) : Prop :=
  MerkleMatch f parameter (forsDomain index κ) leaf.val leaf.val (extendPath path)
    (extendPath (canonicalPath f parameter index κ seed leaf))
    (leafValue f parameter index κ leaf secret)
    (leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)) level

theorem tree_refined (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (hroot : rootReached f parameter index κ leaf secret path =
      Completeness.rootValue f parameter index seed κ) :
    (path = canonicalPath f parameter index κ seed leaf ∧
      (secret = Completeness.forsSecretValue f parameter index κ seed leaf ∨
        LeafMatch f parameter index κ seed leaf secret)) ∨
    ∃ level, level < forsHeight ∧ NodeMatch f parameter index κ seed leaf secret path level := by
  have hfold : merkleValue f parameter (forsDomain index κ) leaf.val (extendPath path)
      (leafValue f parameter index κ leaf secret) forsHeight =
    merkleValue f parameter (forsDomain index κ) leaf.val
      (extendPath (canonicalPath f parameter index κ seed leaf))
      (leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf))
      forsHeight := by
    simp only [merkleValue, merkleFold_forsFold _ _ _ _ _ _ le_rfl]
    exact hroot.trans (canonical_root f parameter index κ seed leaf).symm
  rcases merkleFold_same_index f parameter _ leaf.val _ _ _ _ forsHeight hfold with
    ⟨hleaf, hpath⟩ | hmatch
  · refine Or.inl ⟨?_, ?_⟩
    · funext level
      have hp := hpath level.val level.isLt
      simpa only [extendPath, dite_eq_left level.isLt] using hp
    · by_cases hsecret : secret = Completeness.forsSecretValue f parameter index κ seed leaf
      · exact Or.inl hsecret
      · exact Or.inr ⟨hsecret, hleaf⟩
  · exact Or.inr hmatch

end Tree

section Key

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (seed : MasterSeed)

/-- The `k` roots an opening reaches: what `T_k` hashes. -/
def roots (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : FTree → Digest :=
  fun κ => rootReached f parameter index κ (leaves κ) (opening κ).secret (opening κ).path

def rootsInput (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : HashInput :=
  tweakableHashInput parameter (.forsRoots index) (rootsPayload (roots f parameter index leaves opening))

/-- The `T_k` query of an opening hits the canonical FORS key from other roots. -/
def RootsMatch (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  roots f parameter index leaves opening ≠ Completeness.rootValue f parameter index seed ∧
  truncateHash (f (rootsInput f parameter index leaves opening)) =
    Completeness.forsKeyValue f parameter index seed

/-- Every selected secret and path is canonical. -/
def Opening (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  ∀ κ, (opening κ).secret = Completeness.forsSecretValue f parameter index κ seed (leaves κ) ∧
    (opening κ).path = canonicalPath f parameter index κ seed (leaves κ)

/-- The exceptional branches: a leaf match, a node match at a level of a tree, or a `T_k` match. -/
def Exception (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  (∃ κ, LeafMatch f parameter index κ seed (leaves κ) (opening κ).secret) ∨
  (∃ κ level, level < forsHeight ∧
    NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level) ∨
  RootsMatch f parameter index seed leaves opening

omit [ShakeTable] in
theorem eval_roots (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    evalWithAnswerFn f (sequenceFin fun κ => treeRecover parameter index κ (leaves κ) (opening κ) :
      OracleComp HashSpec (FTree → Digest)) = roots f parameter index leaves opening := by
  simp only [treeRecover, evalWithAnswerFn_bind, Completeness.eval_sequenceFin]
  rfl

omit [ShakeTable] in
theorem eval_forsRecover (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) =
      truncateHash (f (rootsInput f parameter index leaves opening)) := by
  simp only [forsRecover, forsRootsHash, evalWithAnswerFn_bind, eval_roots,
    Completeness.eval_tweakableHash]
  rfl

theorem roots_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec ForsKey)) :
    roots f parameter index leaves opening = Completeness.rootValue f parameter index seed ∨
      RootsMatch f parameter index seed leaves opening := by
  rw [eval_forsRecover, Completeness.forsKey_eq] at hrecover
  exact or_iff_not_imp_left.mpr fun hroots => ⟨hroots, hrecover⟩

/-- A recovered canonical FORS key has a canonical opening or an exception. -/
theorem recover_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec ForsKey)) :
    Opening f parameter index seed leaves opening ∨ Exception f parameter index seed leaves opening := by
  classical
  rcases roots_classification f parameter index seed leaves opening hrecover with hroots | hmatch
  · by_cases hopening : Opening f parameter index seed leaves opening
    · exact Or.inl hopening
    · unfold Opening at hopening
      push Not at hopening
      obtain ⟨κ, hκ⟩ := hopening
      rcases tree_refined f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path
        (congrFun hroots κ) with ⟨hpath, hsecret | hleaf⟩ | ⟨level, hlevel, hnode⟩
      · exact False.elim (hκ hsecret hpath)
      · exact Or.inr (Or.inl ⟨κ, hleaf⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨κ, level, hlevel, hnode⟩))
  · exact Or.inr (Or.inr (Or.inr hmatch))

omit [ShakeTable] in
theorem treeInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree)
    {input : HashInput}
    (hinput : input ∈ queriedInputs f (treeRecover parameter index κ (leaves κ) (opening κ) :
      OracleComp HashSpec Digest)) :
    input ∈ queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  rw [forsRecover]
  apply queriedInputs_mono_bind_left
  exact queriedInputs_sequenceFin_component f _ κ hinput

theorem leafInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree) :
    tweakableHashInput parameter (.forsLeaf index κ (leaves κ)) (bytesLE hashBytes (opening κ).secret) ∈
      queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  apply treeInput_mem f parameter index leaves opening κ
  rw [treeRecover]
  apply queriedInputs_mono_bind_left
  simp only [forsLeafHash, queriedInputs_tweakableHash, List.mem_singleton]

theorem nodeInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree) (level : Nat)
    (hlevel : level < forsHeight) :
    merkleInput f parameter (forsDomain index κ) (leaves κ).val (extendPath (opening κ).path)
      (leafValue f parameter index κ (leaves κ) (opening κ).secret) level ∈
        queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  apply treeInput_mem f parameter index leaves opening κ
  rw [treeRecover]
  apply queriedInputs_mono_bind_right
  rw [← merkleFold_forsFold _ _ _ _ _ _ le_rfl]
  exact merkleInput_mem f parameter _ _ _ _ _ _ hlevel

theorem rootsInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    rootsInput f parameter index leaves opening ∈
      queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  rw [forsRecover]
  apply queriedInputs_mono_bind_right
  rw [eval_roots]
  simp only [forsRootsHash, queriedInputs_tweakableHash, List.mem_singleton]
  rfl

def canonicalRootsInput : HashInput :=
  tweakableHashInput parameter (.forsRoots index) (rootsPayload (Completeness.rootValue f parameter index seed))

theorem RootsMatch.input_ne {leaves : FTree → FLeaf} {opening : FTree → TreeOpening}
    (h : RootsMatch f parameter index seed leaves opening) :
    rootsInput f parameter index leaves opening ≠ canonicalRootsInput f parameter index seed := by
  intro heq
  exact h.1 (rootsPayload_injective (List.append_cancel_left heq))

theorem Exception.queried_output_match (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hexception : Exception f parameter index seed leaves opening) :
    ∃ input canonicalInput : HashInput,
      input ∈ queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) ∧
      input ≠ canonicalInput ∧ truncateHash (f input) = truncateHash (f canonicalInput) := by
  rcases hexception with ⟨κ, hne, heq⟩ | ⟨κ, level, hlevel, hnode⟩ | hroots
  · refine ⟨tweakableHashInput parameter (.forsLeaf index κ (leaves κ)) (bytesLE hashBytes (opening κ).secret),
      tweakableHashInput parameter (.forsLeaf index κ (leaves κ))
        (bytesLE hashBytes (Completeness.forsSecretValue f parameter index κ seed (leaves κ))),
      leafInput_mem f parameter index leaves opening κ, ?_, ?_⟩
    · intro hinput
      exact hne (bytesLE_injective (List.append_cancel_left hinput))
    · simpa only [leafValue, forsLeafHash, Completeness.eval_tweakableHash] using heq
  · refine ⟨_, _, nodeInput_mem f parameter index leaves opening κ level hlevel, hnode.2.1, ?_⟩
    exact hnode.2.2.trans (merkleValue_succ f parameter _ _ _ _ level)
  · exact ⟨_, _, rootsInput_mem f parameter index leaves opening, hroots.input_ne, hroots.2⟩

end Key

end Fors
end leanSphincs.Security
