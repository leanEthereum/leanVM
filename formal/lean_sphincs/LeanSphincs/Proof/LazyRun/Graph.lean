module

public import LeanSphincs.Proof.LazyRun.Rows
public import LeanSphincs.Proof.GraphView.Secrets
public import LeanSphincs.Proof.GraphView.Pruned
public import LeanSphincs.Proof.Scheme.DigestView

@[expose] public section

/-! The programmed graph of the scheme's hash inputs: canonical WOTS chain and FORS leaf answers
are programmed from independent digest coordinates; the canonical input of a FORS node of height 1
(a pair input) is answered by the pair label. -/

open OracleComp OracleSpec ENNReal
namespace leanSphincs.Security.HiddenGraph

variable [Params]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
attribute [local instance] Classical.propDecidable

inductive Coordinate where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
      (position : Digit)
  | fors (index : Index) (κ : FTree) (leaf : FLeaf) (position : Fin 2)
  deriving DecidableEq

instance coordinateFintype : Fintype Coordinate where
  elems :=
    (Finset.univ.image fun x : Layer × TreeIndex × LeafIndex × ChainIndex × Digit =>
      Coordinate.chain x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∪
    (Finset.univ.image fun x : Index × FTree × FLeaf × Fin 2 =>
      Coordinate.fors x.1 x.2.1 x.2.2.1 x.2.2.2)
  complete := by
    intro p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases p with
    | chain lay tree leaf chainIdx position => exact Or.inl ⟨(lay, tree, leaf, chainIdx, position), rfl⟩
    | fors index κ leaf position => exact Or.inr ⟨(index, κ, leaf, position), rfl⟩

inductive Address where
  | chain (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chainIdx : ChainIndex)
      (step : ChainStep)
  | fleaf (index : Index) (κ : FTree) (leaf : FLeaf)
  deriving DecidableEq

instance addressFintype : Fintype Address where
  elems :=
    (Finset.univ.image fun x : Layer × TreeIndex × LeafIndex × ChainIndex × ChainStep =>
      Address.chain x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∪
    (Finset.univ.image fun x : Index × FTree × FLeaf => Address.fleaf x.1 x.2.1 x.2.2)
  complete := by
    intro p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases p with
    | chain lay tree leaf chainIdx step => exact Or.inl ⟨(lay, tree, leaf, chainIdx, step), rfl⟩
    | fleaf index κ leaf => exact Or.inr ⟨(index, κ, leaf), rfl⟩

def Address.position : Address → Position
  | .chain lay tree leaf chainIdx step => .chain lay tree leaf chainIdx step
  | .fleaf index κ leaf => .fleaf index κ leaf

def Address.inputCoordinate : Address → Coordinate
  | .chain lay tree leaf chainIdx step =>
      .chain lay tree leaf chainIdx ⟨step.val, by have := step.isLt; omega⟩
  | .fleaf index κ leaf => .fors index κ leaf 0

def Address.outputCoordinate : Address → Coordinate
  | .chain lay tree leaf chainIdx step =>
      .chain lay tree leaf chainIdx ⟨step.val + 1, by have := step.isLt; omega⟩
  | .fleaf index κ leaf => .fors index κ leaf 1

/-- Only the retained WOTS chains and the FORS leaf rows are programmed for a pruned key. -/
def candidateActive (address : Address) : Prop :=
  PrunedGraph.active address.position

def input (parameter : PublicParameter) (query : Address × Digest) : HashInput :=
  tweakableHashInput parameter query.1.position.domain (bytesLE hashBytes query.2)

theorem input_injective (parameter : PublicParameter) : Function.Injective (input parameter) := by
  intro left right heq
  have hfields := (tweakableInput_injective heq).1
  have hpayload := (tweakableInput_injective heq).2.2
  have hposition := Position.domain_injective
    (hashFields_injective left.1.position.domain_inRange right.1.position.domain_inRange hfields)
  have haddress : left.1 = right.1 := by
    cases hleft : left.1 <;> cases hright : right.1 <;>
      simp only [hleft, hright, Address.position, Position.chain.injEq,
        Position.fleaf.injEq, reduceCtorEq] at hposition <;> simp_all
  exact Prod.ext haddress (bytesLE_injective hpayload)

noncomputable def parse (parameter : PublicParameter) (active : Address → Prop) (bytes : HashInput) :
    Option (Address × Digest) :=
  if h : ∃ query, input parameter query = bytes ∧ active query.1 then some h.choose else none

theorem parse_some_iff (parameter : PublicParameter) (active : Address → Prop) (bytes : HashInput) (query : Address × Digest) :
    parse parameter active bytes = some query ↔ bytes = input parameter query ∧ active query.1 := by
  unfold parse
  split
  · rename_i hex
    rw [Option.some.injEq]
    constructor
    · intro heq; rw [← heq]; exact ⟨hex.choose_spec.1.symm, hex.choose_spec.2⟩
    · intro heq; exact input_injective parameter (hex.choose_spec.1.trans heq.1)
  · rename_i hnone
    constructor
    · intro h; cases h
    · intro heq; exact False.elim (hnone ⟨query, heq.1.symm, heq.2⟩)

theorem parse_input (parameter : PublicParameter) (active : Address → Prop) (query : Address × Digest) (hactive : active query.1) :
    parse parameter active (input parameter query) = some query :=
  (parse_some_iff parameter active _ query).mpr ⟨rfl, hactive⟩

theorem parse_digest_none (parameter parameter' : PublicParameter) (active : Address → Prop) (root : Digest)
    (message : Message) (randomness : Randomness) :
    parse parameter active (messageDigestInput parameter' root message randomness) = none := by
  cases hparse : parse parameter active (messageDigestInput parameter' root message randomness) with
  | none => rfl
  | some query =>
      obtain ⟨heq, -⟩ := (parse_some_iff parameter active _ query).mp hparse
      exact (messageDigestInput_ne_tweakable _ _ _ _ _ _ _ (by rw [bytesLE_length]; omega) heq).elim

attribute [local irreducible] parse input Prefix.combine

abbrev Table := Coordinate → Digest

/-! ### The pair rows: the FORS nodes of height 1, over two leaf values -/

/-- The level of the FORS nodes of height 1. -/
def pairLevel : FLevel := ⟨0, by have := Params.forsHeight_ge; omega⟩

/-- The nodes of height 1 of one FORS tree. -/
abbrev PairIndex := Fin (2 ^ (forsHeight - (pairLevel.val + 1)))

def pairPosition (index : Index) (κ : FTree) (nd : PairIndex) : Position := .fnode index κ pairLevel nd

/-- The left leaf below a node of height 1. -/
def pairLeft (nd : PairIndex) : FLeaf :=
  ⟨2 * nd.val, Nat.lt_of_succ_lt (fors_child_lt_capacity pairLevel.isLt nd.isLt)⟩

/-- The right leaf below a node of height 1. -/
def pairRight (nd : PairIndex) : FLeaf :=
  ⟨2 * nd.val + 1, fors_child_lt_capacity pairLevel.isLt nd.isLt⟩

/-- The node of height 1 above a leaf. -/
def pairOf (leaf : FLeaf) : PairIndex :=
  ⟨leaf.val / 2, by
    have hpos := Params.forsHeight_ge
    have hpow : 2 ^ forsHeight = 2 * 2 ^ (forsHeight - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    exact Nat.div_lt_of_lt_mul (hpow ▸ leaf.isLt)⟩

theorem sib_pairLeft (nd : PairIndex) : Concrete.sib (pairLeft nd) = pairRight nd :=
  Fin.ext (Nat.xor_one_of_even (even_two_mul nd.val))

theorem sib_pairRight (nd : PairIndex) : Concrete.sib (pairRight nd) = pairLeft nd :=
  Fin.ext (Nat.xor_one_of_odd (odd_two_mul_add_one nd.val))

/-- A leaf and its sibling are the two leaves below the node of height 1 above it. -/
theorem pair_cases (leaf : FLeaf) :
    (leaf = pairLeft (pairOf leaf) ∧ Concrete.sib leaf = pairRight (pairOf leaf)) ∨
      (leaf = pairRight (pairOf leaf) ∧ Concrete.sib leaf = pairLeft (pairOf leaf)) := by
  rcases Nat.mod_two_eq_zero_or_one leaf.val with h | h
  · have hleaf : leaf = pairLeft (pairOf leaf) := Fin.ext (show leaf.val = 2 * (leaf.val / 2) by omega)
    exact Or.inl ⟨hleaf, (congrArg Concrete.sib hleaf).trans (sib_pairLeft _)⟩
  · have hleaf : leaf = pairRight (pairOf leaf) := Fin.ext (show leaf.val = 2 * (leaf.val / 2) + 1 by omega)
    exact Or.inr ⟨hleaf, (congrArg Concrete.sib hleaf).trans (sib_pairRight _)⟩

/-- The input of the node of height 1, from two leaf values. -/
def pairInput (parameter : PublicParameter) (index : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    HashInput :=
  tweakableHashInput parameter (pairPosition index κ nd).domain (bytesLE hashBytes a ++ bytesLE hashBytes b)

theorem pairInput_injective {parameter : PublicParameter} {index index' : Index} {κ κ' : FTree}
    {nd nd' : PairIndex} {a a' b b' : Digest}
    (h : pairInput parameter index κ nd a b = pairInput parameter index' κ' nd' a' b') :
    index = index' ∧ κ = κ' ∧ nd = nd' ∧ a = a' ∧ b = b' := by
  have hfields := (tweakableInput_injective h).1
  have hpayload := (tweakableInput_injective h).2.2
  have hposition := Position.fields_injective hfields
  simp only [pairPosition, Position.fnode.injEq, heq_eq_eq, true_and] at hposition
  obtain ⟨rfl, rfl, rfl⟩ := hposition
  obtain ⟨ha, hb⟩ := List.append_inj hpayload (by rw [bytesLE_length, bytesLE_length])
  exact ⟨rfl, rfl, rfl, bytesLE_injective ha, bytesLE_injective hb⟩

/-- The pair row of an input: the two leaf value coordinates it reads, its two values, and the node's label. -/
noncomputable def pairRow (parameter : PublicParameter) (label : Index → FTree → PairIndex → HashOutput)
    (bytes : HashInput) : Option (HiddenRows.PairRow HashOutput Coordinate) :=
  if h : ∃ x : Index × FTree × PairIndex × Digest × Digest,
      pairInput parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = bytes then
    some ⟨.fors h.choose.1 h.choose.2.1 (pairLeft h.choose.2.2.1) 1,
      .fors h.choose.1 h.choose.2.1 (pairRight h.choose.2.2.1) 1,
      h.choose.2.2.2.1, h.choose.2.2.2.2, label h.choose.1 h.choose.2.1 h.choose.2.2.1⟩
  else none

theorem pairRow_input (parameter : PublicParameter) (label : Index → FTree → PairIndex → HashOutput)
    (index : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    pairRow parameter label (pairInput parameter index κ nd a b) =
      some ⟨.fors index κ (pairLeft nd) 1, .fors index κ (pairRight nd) 1, a, b, label index κ nd⟩ := by
  have hex : ∃ x : Index × FTree × PairIndex × Digest × Digest,
      pairInput parameter x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 = pairInput parameter index κ nd a b :=
    ⟨(index, κ, nd, a, b), rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := pairInput_injective hex.choose_spec
  unfold pairRow
  rw [dite_eq_left hex, h1, h2, h3, h4, h5]

theorem pairRow_some {parameter : PublicParameter} {label : Index → FTree → PairIndex → HashOutput}
    {bytes : HashInput} {p : HiddenRows.PairRow HashOutput Coordinate} (h : pairRow parameter label bytes = some p) :
    ∃ index κ nd a b, bytes = pairInput parameter index κ nd a b ∧
      p = ⟨.fors index κ (pairLeft nd) 1, .fors index κ (pairRight nd) 1, a, b, label index κ nd⟩ := by
  unfold pairRow at h
  split at h
  · rename_i hex
    exact ⟨_, _, _, _, _, hex.choose_spec.symm, (Option.some.inj h).symm⟩
  · cases h

/-- A pair input is no row input. -/
theorem parse_pairInput (parameter : PublicParameter) (active : Address → Prop) (index : Index) (κ : FTree)
    (nd : PairIndex) (a b : Digest) : parse parameter active (pairInput parameter index κ nd a b) = none := by
  cases hparse : parse parameter active (pairInput parameter index κ nd a b) with
  | none => rfl
  | some query =>
      obtain ⟨heq, -⟩ := (parse_some_iff parameter active _ query).mp hparse
      unfold pairInput input at heq
      have hposition := Position.fields_injective (tweakableInput_injective heq).1
      cases hq : query.1 <;> simp [pairPosition, hq, Address.position] at hposition

theorem pairRow_parse {parameter : PublicParameter} {label : Index → FTree → PairIndex → HashOutput}
    (active : Address → Prop) {bytes : HashInput} (h : pairRow parameter label bytes ≠ none) :
    parse parameter active bytes = none := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨index, κ, nd, a, b, rfl, -⟩ := pairRow_some hp
  exact parse_pairInput parameter active index κ nd a b

/-! ### The row model -/

/-- The row model of the scheme: a raw query has at most one input coordinate, or it is the input of a FORS node
of height 1 and reads the two leaf values below it. -/
noncomputable def rowModel (parameter : PublicParameter) (active : Address → Prop)
    (high : Address → Prefix.High) (label : Index → FTree → PairIndex → HashOutput) :
    HiddenRows.Model HashInput HashOutput Address Coordinate where
  parse := parse parameter active
  incoming := Address.inputCoordinate
  outgoing := Address.outputCoordinate
  combine := fun address value => Prefix.combine value (high address)
  pair := pairRow parameter label

/-- The programmed oracle of the scheme, with the explicit high part of every row answer and the labels of the
FORS nodes of height 1. -/
noncomputable def answer (parameter : PublicParameter) (active : Address → Prop) (table : Table)
    (high : Address → Prefix.High) (label : Index → FTree → PairIndex → HashOutput)
    (outside : HashInput → HashOutput) : HashInput → HashOutput :=
  fun bytes => (parse parameter active bytes).elim
      ((HiddenRows.pairAnswer (rowModel parameter active high label) table bytes).getD (outside bytes))
    fun query =>
      if query.2 = table query.1.inputCoordinate then
        Prefix.combine (table query.1.outputCoordinate) (high query.1)
      else outside bytes

theorem rowModel_answer (parameter : PublicParameter) (active : Address → Prop)
    (table : Table) (high : Address → Prefix.High) (label : Index → FTree → PairIndex → HashOutput)
    (outside : HashInput → HashOutput) :
    HiddenRows.answer (rowModel parameter active high label) table outside =
      answer parameter active table high label outside := rfl

/-- The canonical answer of a pair input: the node's label when its two values are the table's. -/
theorem pairAnswer_pairInput (parameter : PublicParameter) (active : Address → Prop)
    (high : Address → Prefix.High) (label : Index → FTree → PairIndex → HashOutput) (table : Table)
    (index : Index) (κ : FTree) (nd : PairIndex) (a b : Digest) :
    HiddenRows.pairAnswer (rowModel parameter active high label) table (pairInput parameter index κ nd a b) =
      if table (.fors index κ (pairLeft nd) 1) = a ∧ table (.fors index κ (pairRight nd) 1) = b then
        some (label index κ nd) else none := by
  unfold HiddenRows.pairAnswer
  change (pairRow parameter label (pairInput parameter index κ nd a b)).bind _ = _
  rw [pairRow_input]
  simp only [Option.bind_some, HiddenRows.PairCanon]

theorem pairAnswer_some {parameter : PublicParameter} {active : Address → Prop}
    {high : Address → Prefix.High} {label : Index → FTree → PairIndex → HashOutput} {table : Table}
    {bytes : HashInput} {value : HashOutput}
    (h : HiddenRows.pairAnswer (rowModel parameter active high label) table bytes = some value) :
    ∃ index κ nd, bytes = pairInput parameter index κ nd (table (.fors index κ (pairLeft nd) 1))
      (table (.fors index κ (pairRight nd) 1)) ∧ value = label index κ nd := by
  unfold HiddenRows.pairAnswer at h
  change (pairRow parameter label bytes).bind _ = _ at h
  cases hrow : pairRow parameter label bytes with
  | none => rw [hrow] at h; cases h
  | some p =>
      rw [hrow] at h
      obtain ⟨index, κ, nd, a, b, rfl, rfl⟩ := pairRow_some hrow
      simp only [Option.bind_some] at h
      split_ifs at h with hcanon
      obtain ⟨hl, hr⟩ := hcanon
      refine ⟨index, κ, nd, ?_, (Option.some.inj h).symm⟩
      change table (.fors index κ (pairLeft nd) 1) = a at hl
      change table (.fors index κ (pairRight nd) 1) = b at hr
      rw [hl, hr]

abbrev SourceSpec := HiddenRows.SourceSpec HashInput HashOutput Coordinate

end leanSphincs.Security.HiddenGraph
