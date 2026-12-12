module

public import LeanSphincs.Proof.Classification.Accepted

@[expose] public section

/-! The FORS classification that keeps the recovered key, tree by tree: a `T_k` or node match (a
first-order hit), or in every tree the canonical path and a secret that is canonical or a leaf match. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.Fors

variable [Params] [ShakeTable]
open Concrete

section Key

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (seed : MasterSeed)

/-- The first-order exceptions of a recovered key: a node match at a level of a tree, or a `T_k` match. -/
def NodeException (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  (∃ κ level, level < forsHeight ∧
    NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level) ∨
  RootsMatch f parameter index seed leaves opening

theorem recovered_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec ForsKey)) :
    NodeException f parameter index seed leaves opening ∨
    ∀ κ, (opening κ).path = canonicalPath f parameter index κ seed (leaves κ) ∧
      ((opening κ).secret = Completeness.forsSecretValue f parameter index κ seed (leaves κ) ∨
        LeafMatch f parameter index κ seed (leaves κ) (opening κ).secret) := by
  classical
  rcases roots_classification f parameter index seed leaves opening hrecover with hroots | hmatch
  · by_cases hN : ∃ κ level, level < forsHeight ∧
        NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level
    · exact Or.inl (Or.inl hN)
    refine Or.inr fun κ => ?_
    rcases tree_refined f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path
      (congrFun hroots κ) with h | ⟨level, hlevel, hnode⟩
    · exact h
    · exact absurd ⟨κ, level, hlevel, hnode⟩ hN
  · exact Or.inl (Or.inr hmatch)

end Key

end leanSphincs.Security.Fors


namespace leanSphincs.Security.SignatureWitness

variable [Params] [ShakeTable]
open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode


theorem RecoveredOpening.canonical {f : QueryImpl HashSpec Id} {pk : PublicKey} {seed : MasterSeed}
   
    {message : Message} {signature : Signature} {counter : Layer → Counter}
    (h : RecoveredOpening f pk seed message signature counter)
    (hopening : Fors.Opening f pk.parameter (index f pk message signature) seed
      (digestLeaves (verificationDigest f pk message signature)) signature.fors) :
    CanonicalOpening f pk seed message signature counter
      (chosenWord f pk.parameter seed (index f pk message signature)) :=
  ⟨h.1, h.2.1, hopening⟩

theorem RecoveredOpening.fors_classification {f : QueryImpl HashSpec Id} {pk : PublicKey}
    {seed : MasterSeed} {message : Message} {signature : Signature} {counter : Layer → Counter}
    (h : RecoveredOpening f pk seed message signature counter) :
    Fors.NodeException f pk.parameter (index f pk message signature) seed
        (digestLeaves (verificationDigest f pk message signature)) signature.fors ∨
    ∀ κ, (signature.fors κ).path = Fors.canonicalPath f pk.parameter (index f pk message signature) κ seed
        (digestLeaves (verificationDigest f pk message signature) κ) ∧
      ((signature.fors κ).secret = Completeness.forsSecretValue f pk.parameter
          (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) ∨
        Fors.LeafMatch f pk.parameter (index f pk message signature) κ seed
          (digestLeaves (verificationDigest f pk message signature) κ) (signature.fors κ).secret) :=
  Fors.recovered_classification f pk.parameter (index f pk message signature) seed
    (digestLeaves (verificationDigest f pk message signature)) signature.fors h.2.2

end leanSphincs.Security.SignatureWitness
