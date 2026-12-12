module

public import Mathlib.Order.CompletePartialOrder
public import LeanSphincs.Proof.Classification.RefinedEvents
public import LeanSphincs.Proof.LazyRun.Presample

@[expose] public section

/-! The parts of the linear potential on the interpreted comparison for small budgets, and how one step changes them.
Guesses and first-order hits pay one unit per query; the WOTS second-order events are paid by an armed rate, a
contact count and credits; a FORS contact without guess record by its contact weight (`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

/-- A retained WOTS key: its tree is generated and its leaf kept. -/
abbrev Retained (key : OtsKey) : Prop :=
  PrunedGraph.KeyActive key.1 key.2.1 key.2.2

abbrev St := DebtState HashInput HashOutput Coordinate

noncomputable def ν : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ digestBits)⁻¹

/-- The fixed data of the potential: the truncated public parameter, the prepared search results, the prepared
cache, the values of the always-known coordinates, the targeting deciding first-order hits, and the plain rate. -/
structure Ctx where
  p : PublicParameter
  R : OtsKey → Option (Counter × Encoding)
  initial : QueryCache HashSpec
  F : Coordinate → Digest
  tg : Targeting HashInput HashOutput Coordinate
  ρ : ℝ
  trunc_eq : tg.trunc = truncateHash

noncomputable def meanD (G : Digest → ℝ≥0∞) : ℝ≥0∞ := ν * ∑ t, G t

theorem card_digest_ennreal : (Fintype.card Digest : ℝ≥0∞) = 2 ^ digestBits := by
  rw [HiddenDebt.card_digest]
  norm_num

theorem ν_mul_space : ν * (2 ^ digestBits : ℝ≥0∞) = 1 :=
  ENNReal.inv_mul_cancel (by simp) (by simp)

theorem probOutput_digest (t : Digest) : Pr{let x ← ($ᵗ Digest : ProbComp Digest)}[x = t] = ν := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, card_digest_ennreal]
  rfl

theorem mean_trunc (G : Digest → ℝ≥0∞) :
    ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] * G (truncateHash u) = meanD G := by
  rw [← OracleComp.tsum_prEvent_map_mul]
  have h : ∀ t, Pr{let x ← truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)}[x = t] = ν := by
    intro t
    rw [evalDist_truncateHash_uniform.prEvent_eq, probOutput_digest]
  simp only [h]
  rw [tsum_fintype, meanD, Finset.mul_sum]

theorem meanD_const (a : ℝ≥0∞) : meanD (fun _ => a) = a := by
  rw [meanD, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    show (Fintype.card Digest : ℝ≥0∞) = 2 ^ digestBits from card_digest_ennreal, ν_mul_space, one_mul]

theorem meanD_add (G H : Digest → ℝ≥0∞) : meanD (fun t => G t + H t) = meanD G + meanD H := by
  simp only [meanD, Finset.sum_add_distrib, mul_add]

theorem meanD_mono {G H : Digest → ℝ≥0∞} (h : ∀ t, G t ≤ H t) : meanD G ≤ meanD H := by
  unfold meanD
  gcongr with t
  exact h t

theorem meanD_ite (P : Digest → Prop) [DecidablePred P] (a : ℝ≥0∞) :
    meanD (fun t => if P t then a else 0) = ν * (({t | P t}.encard : ℝ≥0∞) * a) := by
  have hS : {t | P t} = ((Finset.univ.filter P : Finset Digest) : Set Digest) := by
    ext t
    simp
  rw [meanD, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hS, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe]

theorem meanD_ite_eq (v : Digest) (P : Digest → Prop) [DecidablePred P] (hP : ∀ t, P t ↔ t = v)
    (a : ℝ≥0∞) : meanD (fun t => if P t then a else 0) = ν * a := by
  rw [meanD_ite]
  have h : {t | P t} = {v} := by
    ext t
    simp [hP]
  rw [h, Set.encard_singleton, ENat.toENNReal_one, one_mul]

theorem meanD_ite_le (P : Digest → Prop) [DecidablePred P] (S : Finset Digest) (hP : ∀ t, P t → t ∈ S)
    (a : ℝ≥0∞) : meanD (fun t => if P t then a else 0) ≤ ν * ((S.card : ℝ≥0∞) * a) := by
  rw [meanD_ite]
  gcongr
  rw [← ENat.toENNReal_coe, ENat.toENNReal_le, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard fun t ht => hP t ht

theorem domain_eq_of_input {p p' : PublicParameter} {d d' : HashDomain} {m m' : HashInput}
    (h : tweakableHashInput p d m = tweakableHashInput p' d' m') (hd : d.InRange) (hd' : d'.InRange) :
    d = d' ∧ m = m' :=
  ⟨hashFields_injective hd hd' (tweakableInput_injective h).1, (tweakableInput_injective h).2.2⟩

theorem chainInput_inj {p : PublicParameter} {l l' : OtsKey} {i i' : ChainIndex} {st st' : ChainStep}
    {v v' : Digest} (h : chainInput p l i st v = chainInput p l' i' st' v') :
    l = l' ∧ i = i' ∧ st = st' ∧ v = v' := by
  obtain ⟨hd, hm⟩ := domain_eq_of_input h trivial trivial
  simp only [HashDomain.chain.injEq] at hd
  obtain ⟨h1, h2, h3, rfl, rfl⟩ := hd
  exact ⟨Prod.ext h1 (Prod.ext h2 h3), rfl, rfl, bytesLE_injective hm⟩

theorem chainInput_ne_enc {p p' : PublicParameter} {l : OtsKey} {i : ChainIndex} {st : ChainStep} {v : Digest}
    {lay : Layer} {tree : TreeIndex} {l' : LeafIndex} {m : HashInput} {c : Counter} :
    chainInput p l i st v ≠ Wots.encodingInput p' lay tree l' m c := by
  intro h
  have hd := (domain_eq_of_input h trivial trivial).1
  cases hd

/-- A FORS leaf query: the instance, the tree, the leaf and the payload. -/
structure FIn where
  index : Index
  κ : FTree
  leaf : FLeaf
  v : Digest
  deriving DecidableEq

instance FIn.instFintype : Fintype FIn :=
  Fintype.ofEquiv (Index × FTree × FLeaf × Digest)
    { toFun := fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
      invFun := fun f => (f.index, f.κ, f.leaf, f.v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

attribute [irreducible] FIn.instFintype

namespace FIn

def input (p : PublicParameter) (f : FIn) : HashInput := fleafInput p f.index f.κ f.leaf f.v

/-- The coordinate read by the query: the FORS secret. -/
def inC (f : FIn) : Coordinate := .fors f.index f.κ f.leaf 0

/-- The coordinate written by the query: the FORS leaf value. -/
def outC (f : FIn) : Coordinate := .fors f.index f.κ f.leaf 1

/-- Two queries at different leaves (tree, leaf) of one index. -/
def Rel (f g : FIn) : Prop := f.index = g.index ∧ (f.κ, f.leaf) ≠ (g.κ, g.leaf)

end FIn

theorem chainInput_ne_fleaf {p p' : PublicParameter} {l : OtsKey} {i : ChainIndex} {st : ChainStep} {v : Digest}
    {f : FIn} : chainInput p l i st v ≠ f.input p' := by
  intro h
  have hd := (domain_eq_of_input h trivial trivial).1
  cases hd

theorem enc_ne_fleaf {p p' : PublicParameter} {lay : Layer} {tree : TreeIndex} {l : LeafIndex} {m : HashInput}
    {c : Counter} {f : FIn} : Wots.encodingInput p lay tree l m c ≠ f.input p' := by
  intro h
  have hd := (domain_eq_of_input h trivial trivial).1
  cases hd

theorem enc_inj {p : PublicParameter} {l l' : OtsKey} {m m' : HashInput} {c c' : Counter}
    (h : Wots.encodingInput p l.1 l.2.1 l.2.2 m c = Wots.encodingInput p l'.1 l'.2.1 l'.2.2 m' c') :
    l = l' ∧ m = m' ∧ c = c' := by
  have hd := (domain_eq_of_input h trivial trivial).1
  simp only [HashDomain.encoding.injEq] at hd
  obtain ⟨l1, l2, l3⟩ := l
  obtain ⟨l1', l2', l3'⟩ := l'
  obtain ⟨rfl, rfl, rfl⟩ := hd
  exact ⟨rfl, Wots.encodingInput_injective p l1 l2 l3 h⟩

theorem fleaf_inj {p : PublicParameter} {f g : FIn} (h : f.input p = g.input p) : f = g := by
  obtain ⟨hd, hm⟩ := domain_eq_of_input h trivial trivial
  simp only [HashDomain.forsLeaf.injEq] at hd
  obtain ⟨h1, h2, h3⟩ := hd
  have hv := bytesLE_injective hm
  cases f; cases g
  simp_all

namespace Ctx

variable (K : Ctx)

/-- The prepared word of a leaf. -/
noncomputable def w (l : OtsKey) : Encoding := preparedWord K.R l

/-- A cache entry made during the run. -/
def Fr (s : St) (x : HashInput) (u : HashOutput) : Prop := s.cache x = some u ∧ K.initial x = none

/-- The frontier value of a chain: the value at the prepared word. -/
noncomputable def front (l : OtsKey) (i : ChainIndex) : Digest :=
  K.F (.chain l.1 l.2.1 l.2.2 i (K.w l i))

/-- A chain input two steps below the word. -/
def IsA (l : OtsKey) (i : ChainIndex) (x : HashInput) : Prop :=
  ∃ (st : ChainStep) (payload : Digest), st.val + 2 = (K.w l i).val ∧ x = chainInput K.p l i st payload

/-- A chain input one step below the word, with its payload. -/
def IsB (l : OtsKey) (i : ChainIndex) (v : Digest) (x : HashInput) : Prop :=
  ∃ st : ChainStep, st.val + 1 = (K.w l i).val ∧ x = chainInput K.p l i st v

/-- Truncated answers of fresh inputs two steps below the word. -/
def AAns (s : St) (l : OtsKey) (i : ChainIndex) : Set Digest :=
  {t | ∃ x u, K.IsA l i x ∧ K.Fr s x u ∧ truncateHash u = t}

/-- Payloads of fresh inputs one step below the word. -/
def BPay (s : St) (l : OtsKey) (i : ChainIndex) : Set Digest :=
  {v | ∃ x u, K.IsB l i v x ∧ K.Fr s x u}

/-- Payloads of fresh inputs one step below the word whose answer is the frontier. -/
def ContactB (s : St) (l : OtsKey) (i : ChainIndex) : Set Digest :=
  {v | ∃ x u, K.IsB l i v x ∧ K.Fr s x u ∧ truncateHash u = K.front l i}

/-- Digests decoding to a unit neighbour of the prepared word lowering one chain. -/
noncomputable def markSet (l : OtsKey) (i : ChainIndex) : Finset Digest :=
  decodingDigests (unitNeighbors (K.w l) i)

noncomputable def markAll (l : OtsKey) : Finset Digest := decodingDigests (allUnitNeighbors (K.w l))

/-- A fresh encoding answer of the leaf, at an `n`-byte message, decodes to a unit neighbour lowering the chain. -/
def Marker (s : St) (l : OtsKey) (i : ChainIndex) : Prop :=
  ∃ (msg : HashInput) (ctr : _) (u : _), msg.length = hashBytes ∧ K.Fr s (Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) u ∧ truncateHash u ∈ K.markSet l i

/-- The WOTS events of a leaf: an observed contact, a contact at a marked chain, or contacts at two chains. -/
def BadLeaf (s : St) (l : OtsKey) : Prop :=
  (∃ i, (K.ContactB s l i ∩ K.AAns s l i).Nonempty) ∨
  (∃ i, (K.ContactB s l i).Nonempty ∧ K.Marker s l i) ∨
  (∃ i i', i ≠ i' ∧ (K.ContactB s l i).Nonempty ∧ (K.ContactB s l i').Nonempty)

def WotsBad (s : St) : Prop := ∃ l, Retained l ∧ K.BadLeaf s l

def FE (s : St) (f : FIn) : Prop := ∃ u, K.Fr s (f.input K.p) u

/-- A decided FORS contact: a fresh leaf answer equal to the exposed value it writes. -/
def FC (s : St) (f : FIn) : Prop :=
  ∃ u w, K.Fr s (f.input K.p) u ∧ s.known f.outC = some w ∧ truncateHash u = w

/-- A latent FORS leaf query: a fresh query whose written coordinate is not exposed yet. -/
def Lat (s : St) (f : FIn) : Prop := K.FE s f ∧ s.known f.outC = none

/-- The query carries a guess record: its read coordinate was unexposed when it was asked. -/
def Recd (s : St) (f : FIn) : Prop := (f.inC, f.v) ∈ s.guesses

/-- Some retained key without a WOTS event has a marker or a contact. -/
def Armed (s : St) : Prop :=
  ∃ l, Retained l ∧ ¬K.BadLeaf s l ∧ ((∃ i, K.Marker s l i) ∨ ∃ i, (K.ContactB s l i).Nonempty)

noncomputable def leafCount (s : St) (l : OtsKey) : ℝ≥0∞ :=
  if K.BadLeaf s l then 0 else ∑ i, ((K.ContactB s l i).encard : ℝ≥0∞)

noncomputable def contactCount (s : St) : ℝ≥0∞ := ∑ l, if Retained l then K.leafCount s l else 0

/-- Inputs two steps below the word whose answer is no payload one step below. -/
def UAset (s : St) : Set HashInput :=
  {x | ∃ l i u, Retained l ∧ K.IsA l i x ∧ K.Fr s x u ∧ truncateHash u ∉ K.BPay s l i}

/-- The contact weight of a FORS leaf query: one for a decided contact, `2^-D` for a latent query, else zero. -/
noncomputable def cw (s : St) (f : FIn) : ℝ≥0∞ := if K.FC s f then 1 else if K.Lat s f then ν else 0

/-- A FORS contact against a completed table. -/
def FCT (T : Coordinate → Digest) (s : St) (f : FIn) : Prop :=
  ∃ u, K.Fr s (f.input K.p) u ∧ truncateHash u = T f.outC

/-- The final payoff: a hit of the targeting, a WOTS event, or a FORS contact without guess record against the
completed table. -/
noncomputable def payoff (T : Coordinate → Digest) (s : St) : ℝ≥0∞ :=
  if Hit K.tg K.initial T s ∨ K.WotsBad s ∨ (∃ f, K.FCT T s f ∧ ¬Recd s f) then 1 else 0

/-! ### Shapes of the WOTS inputs -/

variable {K}

theorem isA_unique {l l' : OtsKey} {i i' : ChainIndex} {x : HashInput} (h : K.IsA l i x) (h' : K.IsA l' i' x) :
    l = l' ∧ i = i' := by
  obtain ⟨st, pay, -, rfl⟩ := h
  obtain ⟨st', pay', -, heq⟩ := h'
  obtain ⟨hl, hi, -, -⟩ := chainInput_inj heq
  exact ⟨hl, hi⟩

theorem isB_unique {l l' : OtsKey} {i i' : ChainIndex} {v v' : Digest} {x : HashInput} (h : K.IsB l i v x)
    (h' : K.IsB l' i' v' x) : l = l' ∧ i = i' ∧ v = v' := by
  obtain ⟨st, -, rfl⟩ := h
  obtain ⟨st', -, heq⟩ := h'
  obtain ⟨hl, hi, -, hv⟩ := chainInput_inj heq
  exact ⟨hl, hi, hv⟩

theorem isB_input {l : OtsKey} {i : ChainIndex} {v : Digest} {x y : HashInput} (h : K.IsB l i v x)
    (h' : K.IsB l i v y) : x = y := by
  obtain ⟨st, hst, rfl⟩ := h
  obtain ⟨st', hst', rfl⟩ := h'
  have : st = st' := Fin.ext (by omega)
  rw [this]

theorem isA_not_isB {l l' : OtsKey} {i i' : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsA l i x)
    (h' : K.IsB l' i' v x) : False := by
  obtain ⟨st, pay, hst, rfl⟩ := h
  obtain ⟨st', hst', heq⟩ := h'
  obtain ⟨rfl, rfl, rfl, -⟩ := chainInput_inj heq
  omega

theorem isA_ne_enc {l : OtsKey} {i : ChainIndex} {x : HashInput} (h : K.IsA l i x) (l' : OtsKey) (msg : HashInput)
    (ctr : Counter) : x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr := by
  obtain ⟨st, pay, -, rfl⟩ := h
  exact chainInput_ne_enc

theorem isB_ne_enc {l : OtsKey} {i : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsB l i v x) (l' : OtsKey)
    (msg : HashInput) (ctr : Counter) : x ≠ Wots.encodingInput K.p l'.1 l'.2.1 l'.2.2 msg ctr := by
  obtain ⟨st, -, rfl⟩ := h
  exact chainInput_ne_enc

theorem isA_ne_fleaf {l : OtsKey} {i : ChainIndex} {x : HashInput} (h : K.IsA l i x) (f : FIn) :
    x ≠ f.input K.p := by
  obtain ⟨st, pay, -, rfl⟩ := h
  exact chainInput_ne_fleaf

theorem isB_ne_fleaf {l : OtsKey} {i : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsB l i v x) (f : FIn) :
    x ≠ f.input K.p := by
  obtain ⟨st, -, rfl⟩ := h
  exact chainInput_ne_fleaf

/-! ### Fresh entries after a store -/

section Store

variable {s : St} {x : HashInput} (u : HashOutput)

theorem fr_store (hx : s.cache x = none) (hi : K.initial x = none) {y : HashInput} {v : HashOutput} :
    K.Fr (s.store x u) y v ↔ K.Fr s y v ∨ (y = x ∧ v = u) := by
  unfold Fr
  by_cases hy : y = x
  · subst hy
    have hself : (s.store y u).cache y = some u := by simp [DebtState.store]
    rw [hself, hx]
    constructor
    · rintro ⟨h, -⟩
      exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · rintro (⟨h, -⟩ | ⟨-, rfl⟩)
      · cases h
      · exact ⟨rfl, hi⟩
  · rw [HiddenDebt.store_cache_ne s x y hy u]
    simp [hy]

theorem fr_store_of (hx : s.cache x = none) (hi : K.initial x = none) {y : HashInput} {v : HashOutput}
    (h : K.Fr s y v) : K.Fr (s.store x u) y v :=
  (fr_store u hx hi).2 (Or.inl h)

theorem aAns_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.AAns (s.store x u) l i =
      if K.IsA l i x then insert (truncateHash u) (K.AAns s l i) else K.AAns s l i := by
  ext t
  simp only [AAns, Set.mem_ofPred_eq, fr_store u hx hi]
  split_ifs with hA
  · simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, v, hy, (hfr | ⟨rfl, rfl⟩), ht⟩
      · exact Or.inr ⟨y, v, hy, hfr, ht⟩
      · exact Or.inl ht.symm
    · rintro (rfl | ⟨y, v, hy, hfr, ht⟩)
      · exact ⟨x, u, hA, Or.inr ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨y, v, hy, Or.inl hfr, ht⟩
  · constructor
    · rintro ⟨y, v, hy, (hfr | ⟨rfl, rfl⟩), ht⟩
      · exact ⟨y, v, hy, hfr, ht⟩
      · exact absurd hy hA
    · rintro ⟨y, v, hy, hfr, ht⟩
      exact ⟨y, v, hy, Or.inl hfr, ht⟩

theorem bPay_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.BPay (s.store x u) l i = K.BPay s l i ∪ {v | K.IsB l i v x} := by
  ext v
  simp only [BPay, Set.mem_union, Set.mem_ofPred_eq, fr_store u hx hi]
  constructor
  · rintro ⟨y, w, hy, (hfr | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨y, w, hy, hfr⟩
    · exact Or.inr hy
  · rintro (⟨y, w, hy, hfr⟩ | hv)
    · exact ⟨y, w, hy, Or.inl hfr⟩
    · exact ⟨x, u, hv, Or.inr ⟨rfl, rfl⟩⟩

theorem contactB_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.ContactB (s.store x u) l i =
      K.ContactB s l i ∪ {v | K.IsB l i v x ∧ truncateHash u = K.front l i} := by
  ext v
  simp only [ContactB, Set.mem_union, Set.mem_ofPred_eq, fr_store u hx hi]
  constructor
  · rintro ⟨y, w, hy, (hfr | ⟨rfl, rfl⟩), ht⟩
    · exact Or.inl ⟨y, w, hy, hfr, ht⟩
    · exact Or.inr ⟨hy, ht⟩
  · rintro (⟨y, w, hy, hfr, ht⟩ | ⟨hv, ht⟩)
    · exact ⟨y, w, hy, Or.inl hfr, ht⟩
    · exact ⟨x, u, hv, Or.inr ⟨rfl, rfl⟩, ht⟩

theorem marker_store (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.Marker (s.store x u) l i ↔ K.Marker s l i ∨
      ((∃ (msg : HashInput) (ctr : _), msg.length = hashBytes ∧ x = Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) ∧
        truncateHash u ∈ K.markSet l i) := by
  simp only [Marker, fr_store u hx hi]
  constructor
  · rintro ⟨msg, ctr, w, hlen, (hfr | ⟨hxe, rfl⟩), hm⟩
    · exact Or.inl ⟨msg, ctr, w, hlen, hfr, hm⟩
    · exact Or.inr ⟨⟨msg, ctr, hlen, hxe.symm⟩, hm⟩
  · rintro (⟨msg, ctr, w, hlen, hfr, hm⟩ | ⟨⟨msg, ctr, hlen, rfl⟩, hm⟩)
    · exact ⟨msg, ctr, w, hlen, Or.inl hfr, hm⟩
    · exact ⟨msg, ctr, u, hlen, Or.inr ⟨rfl, rfl⟩, hm⟩

theorem fe_store (hx : s.cache x = none) (hi : K.initial x = none) (f : FIn) :
    K.FE (s.store x u) f ↔ K.FE s f ∨ x = f.input K.p := by
  simp only [FE, fr_store u hx hi]
  constructor
  · rintro ⟨w, (hfr | ⟨hxe, rfl⟩)⟩
    · exact Or.inl ⟨w, hfr⟩
    · exact Or.inr hxe.symm
  · rintro (⟨w, hfr⟩ | rfl)
    · exact ⟨w, Or.inl hfr⟩
    · exact ⟨u, Or.inr ⟨rfl, rfl⟩⟩

theorem fc_store (hx : s.cache x = none) (hi : K.initial x = none) (f : FIn) :
    K.FC (s.store x u) f ↔ K.FC s f ∨
      (x = f.input K.p ∧ ∃ w, s.known f.outC = some w ∧ truncateHash u = w) := by
  have hk : (s.store x u).known = s.known := rfl
  simp only [FC, fr_store u hx hi, hk]
  constructor
  · rintro ⟨w, w', (hfr | ⟨hxe, rfl⟩), hkn, ht⟩
    · exact Or.inl ⟨w, w', hfr, hkn, ht⟩
    · exact Or.inr ⟨hxe.symm, w', hkn, ht⟩
  · rintro (⟨w, w', hfr, hkn, ht⟩ | ⟨rfl, w', hkn, ht⟩)
    · exact ⟨w, w', Or.inl hfr, hkn, ht⟩
    · exact ⟨u, w', Or.inr ⟨rfl, rfl⟩, hkn, ht⟩

theorem lat_store (hx : s.cache x = none) (hi : K.initial x = none) (f : FIn) :
    K.Lat (s.store x u) f ↔ K.Lat s f ∨ (x = f.input K.p ∧ s.known f.outC = none) := by
  have hk : (s.store x u).known = s.known := rfl
  simp only [Lat, fe_store u hx hi, hk]
  tauto

theorem bPay_mono (hx : s.cache x = none) (hi : K.initial x = none) (l : OtsKey) (i : ChainIndex) :
    K.BPay s l i ⊆ K.BPay (s.store x u) l i := by
  rw [bPay_store u hx hi]
  exact Set.subset_union_left

theorem uaSet_store (hx : s.cache x = none) (hi : K.initial x = none) :
    K.UAset (s.store x u) ⊆ insert x (K.UAset s) := by
  rintro y ⟨l, i, w, hl, hA, hfr, hnot⟩
  rcases (fr_store u hx hi).1 hfr with hfr | ⟨rfl, rfl⟩
  · exact Or.inr ⟨l, i, w, hl, hA, hfr, fun h => hnot (bPay_mono u hx hi l i h)⟩
  · exact Or.inl rfl

theorem uaSet_store_of_not (hx : s.cache x = none) (hi : K.initial x = none)
    (hA : ∀ l i, Retained l → ¬K.IsA l i x) : K.UAset (s.store x u) ⊆ K.UAset s := by
  intro y hy
  rcases uaSet_store u hx hi hy with rfl | h
  · obtain ⟨l, i, w, hl, hA', -⟩ := hy
    exact absurd hA' (hA l i hl)
  · exact h

theorem not_mem_bPay (hx : s.cache x = none) {l : OtsKey} {i : ChainIndex} {v : Digest} (hB : K.IsB l i v x) :
    v ∉ K.BPay s l i := by
  rintro ⟨y, w, hy, hfr, -⟩
  rw [← isB_input hB hy, hx] at hfr
  cases hfr

theorem contactB_subset_bPay (l : OtsKey) (i : ChainIndex) : K.ContactB s l i ⊆ K.BPay s l i := by
  rintro v ⟨y, w, hy, hfr, -⟩
  exact ⟨y, w, hy, hfr⟩

end Store

/-! ### Leaf-local data -/

/-- A leaf without a WOTS event that has a marker or a contact. -/
def ArmedAt (s : St) (l : OtsKey) : Prop :=
  ¬K.BadLeaf s l ∧ ((∃ i, K.Marker s l i) ∨ ∃ i, (K.ContactB s l i).Nonempty)

def SameLeaf (s s' : St) (l : OtsKey) : Prop :=
  (∀ i, K.ContactB s' l i = K.ContactB s l i) ∧ (∀ i, K.AAns s' l i = K.AAns s l i) ∧
    (∀ i, K.Marker s' l i ↔ K.Marker s l i)

theorem badLeaf_congr {s s' : St} {l : OtsKey} (h : K.SameLeaf s s' l) : K.BadLeaf s' l ↔ K.BadLeaf s l := by
  obtain ⟨hc, ha, hm⟩ := h
  simp only [BadLeaf, hc, ha, hm]

theorem armedAt_congr {s s' : St} {l : OtsKey} (h : K.SameLeaf s s' l) : K.ArmedAt s' l ↔ K.ArmedAt s l := by
  have hb := badLeaf_congr h
  obtain ⟨hc, -, hm⟩ := h
  simp only [ArmedAt, hb, hc, hm]

theorem leafCount_congr {s s' : St} {l : OtsKey} (h : K.SameLeaf s s' l) : K.leafCount s' l = K.leafCount s l := by
  have hb := badLeaf_congr h
  obtain ⟨hc, -, -⟩ := h
  simp only [leafCount, hb, hc]

theorem wotsBad_of_same {s s' : St} (l₀ : OtsKey) (h : ∀ l, Retained l → l ≠ l₀ → K.SameLeaf s s' l)
    (hw : K.WotsBad s') : K.WotsBad s ∨ (Retained l₀ ∧ K.BadLeaf s' l₀) := by
  obtain ⟨l, hl, hb⟩ := hw
  by_cases hll : l = l₀
  · subst hll
    exact Or.inr ⟨hl, hb⟩
  · exact Or.inl ⟨l, hl, (badLeaf_congr (h l hl hll)).1 hb⟩

theorem armed_of_same {s s' : St} (l₀ : OtsKey) (h : ∀ l, Retained l → l ≠ l₀ → K.SameLeaf s s' l)
    (ha : K.Armed s') : K.Armed s ∨ (Retained l₀ ∧ K.ArmedAt s' l₀) := by
  obtain ⟨l, hl, hb⟩ := ha
  by_cases hll : l = l₀
  · subst hll
    exact Or.inr ⟨hl, hb⟩
  · exact Or.inl ⟨l, hl, (armedAt_congr (h l hl hll)).1 hb⟩

theorem contactCount_of_same {s s' : St} (l₀ : OtsKey) (h : ∀ l, Retained l → l ≠ l₀ → K.SameLeaf s s' l)
    (d : ℝ≥0∞) (hd : Retained l₀ → K.leafCount s' l₀ ≤ K.leafCount s l₀ + d) :
    K.contactCount s' ≤ K.contactCount s + d := by
  unfold contactCount
  calc ∑ l, (if Retained l then K.leafCount s' l else 0)
      ≤ ∑ l, ((if Retained l then K.leafCount s l else 0) + if l = l₀ then d else 0) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : Retained l
        · rw [ite_eq_left hl, ite_eq_left hl]
          by_cases hll : l = l₀
          · subst hll
            rw [ite_eq_left rfl]
            exact hd hl
          · rw [ite_eq_right hll, add_zero, leafCount_congr (h l hl hll)]
        · rw [ite_eq_right hl, ite_eq_right hl, zero_add]
          exact bot_le
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ l₀, ite_eq_left (Finset.mem_univ _)]

theorem wots_of_allSame {s s' : St} (h : ∀ l, Retained l → K.SameLeaf s s' l) :
    (K.WotsBad s' ↔ K.WotsBad s) ∧ (K.Armed s' ↔ K.Armed s) ∧ K.contactCount s' = K.contactCount s := by
  refine ⟨⟨fun ⟨l, hl, hb⟩ => ⟨l, hl, (badLeaf_congr (h l hl)).1 hb⟩,
    fun ⟨l, hl, hb⟩ => ⟨l, hl, (badLeaf_congr (h l hl)).2 hb⟩⟩,
    ⟨fun ⟨l, hl, hb⟩ => ⟨l, hl, (armedAt_congr (h l hl)).1 hb⟩,
      fun ⟨l, hl, hb⟩ => ⟨l, hl, (armedAt_congr (h l hl)).2 hb⟩⟩, ?_⟩
  unfold contactCount
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : Retained l
  · rw [ite_eq_left hl, ite_eq_left hl, leafCount_congr (h l hl)]
  · rw [ite_eq_right hl, ite_eq_right hl]

theorem sameLeaf_store {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) (l : OtsKey) (hA : ∀ i, ¬K.IsA l i x) (hB : ∀ i v, ¬K.IsB l i v x)
    (hE : ∀ (msg : HashInput) ctr, msg.length = hashBytes → x ≠ Wots.encodingInput K.p l.1 l.2.1 l.2.2 msg ctr) :
    K.SameLeaf s (s.store x u) l := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [contactB_store u hx hi]
    refine Set.union_eq_left.2 fun v hv => absurd hv.1 (hB i v)
  · rw [aAns_store u hx hi, ite_eq_right (hA i)]
  · rw [marker_store u hx hi]
    exact ⟨fun h => h.resolve_right fun ⟨⟨msg, ctr, hlen, he⟩, _⟩ => hE msg ctr hlen he, Or.inl⟩

theorem badLeaf_store_of {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) {l : OtsKey} (h : K.BadLeaf s l) : K.BadLeaf (s.store x u) l := by
  have hc : ∀ i, K.ContactB s l i ⊆ K.ContactB (s.store x u) l i := fun i => by
    rw [contactB_store u hx hi]
    exact Set.subset_union_left
  have ha : ∀ i, K.AAns s l i ⊆ K.AAns (s.store x u) l i := fun i => by
    rw [aAns_store u hx hi]
    split_ifs
    · exact Set.subset_insert _ _
    · exact le_rfl
  have hm : ∀ i, K.Marker s l i → K.Marker (s.store x u) l i := fun i h => (marker_store u hx hi l i).2 (Or.inl h)
  rcases h with ⟨i, hne⟩ | ⟨i, hne, hmk⟩ | ⟨i, i', hii, hne, hne'⟩
  · exact Or.inl ⟨i, hne.mono (Set.inter_subset_inter (hc i) (ha i))⟩
  · exact Or.inr (Or.inl ⟨i, hne.mono (hc i), hm i hmk⟩)
  · exact Or.inr (Or.inr ⟨i, i', hii, hne.mono (hc i), hne'.mono (hc i')⟩)

end Ctx

end leanSphincs.Security.PotentialA
