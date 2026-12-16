module

public import LeanVM.Pcs.Zk.Steps.TrimFlag
import Common.Keccak

/-!
# The simulator's state while the freshness flag is down

`Good`: what the state of the Merkle-lazy world satisfies while no step has violated freshness
(`good_step`). Every edge of the simulator is of one of three kinds, with the capacities of the
edges before it:

* an answer of `F`, of a capacity not used before;
* an answer at the end of a padded path, of a capacity not used before, its input one final block
  after a rooted state;
* an inverse answer, of a capacity not used before.

The inputs are distinct, every rooted state is the initial one or a forward answer, and no answer
of `F` has a zero challenge.

`gnode_step`: on such a state, a forward query one non-final block after the initial state or
after an answer of `F` (`GNode`) is answered by `F`: by an answer it gave before, or by a fresh
one. So the duplex of the honest prover, which starts at the initial state, only ever reads
answers of `F`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-- A capacity is not used by the edges. -/
theorem capUsed_eq_false {edges : Common.PermutationEdges Common.KState} {cap : Common.KCap} :
    capUsed edges cap = false ↔
      cap ≠ Common.KState.zero.2 ∧ ∀ e ∈ edges, e.1.2 ≠ cap ∧ e.2.2 ≠ cap := by
  simp [capUsed, not_or]

/-- **A forward answer of fresh capacity**: the capacity of the answer `y` to `x` is not used by
the edges before, and is not that of `x`. -/
def FwdEdge (older : Common.PermutationEdges Common.KState) (x y : Common.KState) : Prop :=
  capUsed older y.2 = false ∧ y.2 ≠ x.2

/-- **A forward node**: the initial state, or a forward answer of fresh capacity. -/
def FNode (s : RomState) (r : Common.KState) : Prop :=
  r = Common.KState.zero ∨ ∃ x older, (x, r) :: older <:+ s.1.edges ∧ FwdEdge older x r

/-- **A node of `F`**: the initial state, or an answer of `F` of fresh capacity. -/
def GNode (s : RomState) (r : Common.KState) : Prop :=
  r = Common.KState.zero ∨
    ∃ x older, (x, r) :: older <:+ s.1.edges ∧ s.2 (.inr x) = some r ∧ FwdEdge older x r

/-- A node of `F` is a forward node. -/
theorem GNode.fnode {s : RomState} {r : Common.KState} (h : GNode s r) : FNode s r :=
  h.imp id fun ⟨x, older, hsuf, _, hf⟩ ↦ ⟨x, older, hsuf, hf⟩

/-- Of two edges of one list, one is the other or is among the edges before it. -/
theorem suffix_cases {α : Type} {l o o' : List α} {e e' : α} (h : e :: o <:+ l)
    (h' : e' :: o' <:+ l) : e :: o = e' :: o' ∨ e ∈ o' ∨ e' ∈ o := by
  rcases List.suffix_or_suffix_of_suffix h h' with h1 | h1
  · rcases List.suffix_cons_iff.mp h1 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr (Or.inl (h2.subset List.mem_cons_self))
  · rcases List.suffix_cons_iff.mp h1 with h2 | h2
    · exact Or.inl h2.symm
    · exact Or.inr (Or.inr (h2.subset List.mem_cons_self))

/-- **Forward nodes of one capacity are one.** -/
theorem FNode.unique {s : RomState} {r r' : Common.KState} (h : FNode s r) (h' : FNode s r')
    (hcap : r.2 = r'.2) : r = r' := by
  rcases h with rfl | ⟨x, o, hsuf, hf, -⟩ <;> rcases h' with rfl | ⟨x', o', hsuf', hf', -⟩
  · rfl
  · exact absurd hcap.symm (capUsed_eq_false.mp hf').1
  · exact absurd hcap (capUsed_eq_false.mp hf).1
  · rcases suffix_cases hsuf hsuf' with h | h | h
    · exact (Prod.mk.inj (List.cons.inj h).1).2
    · exact absurd hcap ((capUsed_eq_false.mp hf').2 _ h).2
    · exact absurd hcap.symm ((capUsed_eq_false.mp hf).2 _ h).2

/-- **The state while the flag is down.** -/
structure Good (s : RomState) : Prop where
  /-- `F` was asked at recorded inputs only. -/
  keys : FKeys s
  /-- The inputs are distinct. -/
  nodup : (s.1.edges.map Prod.fst).Nodup
  /-- Every rooted state is a forward node. -/
  chains : ∀ p ∈ s.1.chains, FNode s p.1
  /-- Every edge is an answer of `F`, an answer one final block after a rooted state, or an
  inverse answer, of fresh capacity. -/
  edges : ∀ x y older, (x, y) :: older <:+ s.1.edges →
    (s.2 (.inr x) = some y ∧ FwdEdge older x y) ∨
    ((∃ p ∈ s.1.chains, p.1.2 = x.2 ∧ ¬ Common.keccakNF (Common.blockTo p.1 x)) ∧
      FwdEdge older x y) ∨
    FwdEdge older y x
  /-- No answer of `F` has a zero challenge. -/
  nonzero : ∀ x y, s.2 (.inr x) = some y → challengeOf (KState.ofRpm y) ≠ 0

/-- The first state is good. -/
theorem good_romInit : Good romInit where
  keys := fun x hx ↦ by simp [romInit] at hx
  nodup := by simp [romInit, Common.SimState.init]
  chains := fun p hp ↦ by
    simp only [romInit, Common.SimState.init, List.mem_singleton] at hp
    exact Or.inl (by rw [hp])
  edges := fun x y older h ↦ by simp [romInit, Common.SimState.init] at h
  nonzero := fun x y h ↦ by simp [romInit] at h

/-- A forward node stays one when edges are added. -/
theorem FNode.mono {s s' : RomState} {r : Common.KState} (h : FNode s r)
    (hedges : s.1.edges <:+ s'.1.edges) : FNode s' r :=
  h.imp id fun ⟨x, older, hsuf, hf⟩ ↦ ⟨x, older, hsuf.trans hedges, hf⟩

/-- **A step of the simulator that violates nothing keeps the state good.** -/
theorem good_step (q : Common.PermutationQuery Common.KState) (s : RomState) (hG : Good s)
    {v : (Common.KState × RomSim) × RomCache} (hv : v ∈ support (simStep q s))
    (hviol : violation s (v.1.2, v.2) = false) : Good (v.1.2, v.2) := by
  have hkeys := (simStep_support q s hG.keys hv).1
  have hform := simStep_form q s hG.keys
  generalize simStep q s = step at hform hv
  cases hform with
  | hit x a h =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact hG
  | hitInv y a =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact hG
  | fresh x chains hy hc hch =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨u, -, rfl⟩ := hv
    rw [violation_fresh hc] at hviol
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hviol
    obtain ⟨⟨hcap, hne⟩, hzero⟩ := hviol
    have hnew : FwdEdge s.1.edges x u := ⟨hcap, hne⟩
    have hsub : ∀ p ∈ s.1.chains, p ∈ chains u := fun p hp ↦ by
      rcases hch u with h | ⟨path, h⟩ <;> rw [h]
      · exact hp
      · exact List.mem_cons_of_mem _ hp
    refine ⟨hkeys, ?_, fun p hp ↦ ?_, fun x' y' older h ↦ ?_, fun x' y' h ↦ ?_⟩
    · exact List.nodup_cons.mpr ⟨Common.fwdLookup_eq_none_iff.mp hy, hG.nodup⟩
    · rcases hch u with h | ⟨path, h⟩ <;> rw [h] at hp
      · exact (hG.chains p hp).mono (List.suffix_cons _ _)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact Or.inr ⟨x, s.1.edges, List.suffix_refl _, hnew⟩
        · exact (hG.chains p hp).mono (List.suffix_cons _ _)
    · rcases List.suffix_cons_iff.mp h with h | h
      · obtain ⟨h1, rfl⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact Or.inl ⟨QueryCache.cacheQuery_self _ _ _, hnew⟩
      · rcases hG.edges x' y' older h with ⟨hF, hf⟩ | ⟨⟨p, hp, hpc⟩, hf⟩ | hf
        · refine Or.inl ⟨?_, hf⟩
          have hxx : x' ≠ x := fun e ↦ by rw [e, hc] at hF; cases hF
          dsimp only
          rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hxx)]
          exact hF
        · exact Or.inr (Or.inl ⟨⟨p, hsub p hp, hpc⟩, hf⟩)
        · exact Or.inr (Or.inr hf)
    · dsimp only at h
      by_cases hxx : x' = x
      · rw [hxx, QueryCache.cacheQuery_self] at h
        rw [← Option.some.inj h]
        exact hzero
      · rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hxx)] at h
        exact hG.nonzero x' y' h
  | hashed x m r β hy hc hch hm =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨w, hw, ec, -, rfl⟩ := hv
    obtain ⟨-, -, hrest⟩ := Common.roStep_support _ _ hw
    have hF : ∀ z, w.2 (.inr z) = s.2 (.inr z) := fun z ↦ hrest _ (by simp)
    rw [violation_hashed hc (by rw [hF, hc])] at hviol
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hviol
    have hnew : FwdEdge s.1.edges x ((w.1, ec.1), ec.2) := hviol
    have hr := List.find?_some hch
    have hrmem := List.mem_of_find?_eq_some hch
    simp only [decide_eq_true_eq] at hr
    refine ⟨hkeys, ?_, fun p hp ↦ ?_, fun x' y' older h ↦ ?_, fun x' y' h ↦ ?_⟩
    · exact List.nodup_cons.mpr ⟨Common.fwdLookup_eq_none_iff.mp hy, hG.nodup⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Or.inr ⟨x, s.1.edges, List.suffix_refl _, hnew⟩
      · exact (hG.chains p hp).mono (List.suffix_cons _ _)
    · rcases List.suffix_cons_iff.mp h with h | h
      · obtain ⟨h1, rfl⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        refine Or.inr (Or.inl ⟨⟨(r, β), List.mem_cons_of_mem _ hrmem, hr, ?_⟩, hnew⟩)
        exact Common.not_keccakNF_of_pad m β _
          ((Common.keccakPadding.unpad_eq_some_iff _ _).mp hm)
      · rcases hG.edges x' y' older h with ⟨hF', hf⟩ | ⟨⟨p, hp, hpc⟩, hf⟩ | hf
        · exact Or.inl ⟨(hF x').trans hF', hf⟩
        · exact Or.inr (Or.inl ⟨⟨p, List.mem_cons_of_mem _ hp, hpc⟩, hf⟩)
        · exact Or.inr (Or.inr hf)
    · exact hG.nonzero x' y' ((hF x').symm.trans h)
  | inverse y hy =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨x, -, rfl⟩ := hv
    rw [violation_inverse] at hviol
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hviol
    have hnew : FwdEdge s.1.edges y x := hviol
    refine ⟨hkeys, ?_, fun p hp ↦ ?_, fun x' y' older h ↦ ?_, hG.nonzero⟩
    · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, hG.nodup⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
      exact ((capUsed_eq_false.mp hviol.1).2 e he).1 rfl
    · exact (hG.chains p hp).mono (List.suffix_cons _ _)
    · rcases List.suffix_cons_iff.mp h with h | h
      · obtain ⟨h1, rfl⟩ := List.cons.inj h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
        exact Or.inr (Or.inr hnew)
      · exact hG.edges x' y' older h

/-- **A step of the simulator keeps the edges and the answers of `F`.** -/
theorem ext_step (q : Common.PermutationQuery Common.KState) (s : RomState) (hF : FKeys s)
    {v : (Common.KState × RomSim) × RomCache} (hv : v ∈ support (simStep q s)) :
    s.1.edges <:+ v.1.2.edges ∧ ∀ x y, s.2 (.inr x) = some y → v.2 (.inr x) = some y := by
  have hform := simStep_form q s hF
  generalize simStep q s = step at hform hv
  cases hform with
  | hit x a h =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨List.suffix_refl _, fun _ _ h ↦ h⟩
  | hitInv y a =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact ⟨List.suffix_refl _, fun _ _ h ↦ h⟩
  | fresh x chains hy hc hch =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨u, -, rfl⟩ := hv
    refine ⟨List.suffix_cons _ _, fun x' y' h ↦ ?_⟩
    have hxx : x' ≠ x := fun e ↦ by rw [e, hc] at h; cases h
    dsimp only
    rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hxx)]
    exact h
  | hashed x m r β hy hc hch hm =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨w, hw, ec, -, rfl⟩ := hv
    obtain ⟨-, -, hrest⟩ := Common.roStep_support _ _ hw
    exact ⟨List.suffix_cons _ _, fun x' y' h ↦ (hrest _ (by simp)).trans h⟩
  | inverse y hy =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨x, -, rfl⟩ := hv
    exact ⟨List.suffix_cons _ _, fun _ _ h ↦ h⟩

/-- A node of `F` stays one when edges and answers of `F` are added. -/
theorem GNode.mono {s s' : RomState} {r : Common.KState} (h : GNode s r)
    (hedges : s.1.edges <:+ s'.1.edges)
    (hF : ∀ x y, s.2 (.inr x) = some y → s'.2 (.inr x) = some y) : GNode s' r :=
  h.imp id fun ⟨x, older, hsuf, hc, hf⟩ ↦ ⟨x, older, hsuf.trans hedges, hF x r hc, hf⟩

/-- **A duplex step reads `F`.** On a good state, a forward query one non-final block after a node
of `F`, in a step that violates nothing, is answered by a node of `F` that is an answer of
`F`. -/
theorem gnode_step (x r : Common.KState) (s : RomState) (hG : Good s) (hr : GNode s r)
    (hcap : x.2 = r.2) (hNF : Common.keccakNF (Common.blockTo r x))
    {v : (Common.KState × RomSim) × RomCache} (hv : v ∈ support (simStep (.forward x) s))
    (hviol : violation s (v.1.2, v.2) = false) :
    GNode (v.1.2, v.2) v.1.1 ∧ v.2 (.inr x) = some v.1.1 := by
  -- A rooted state of the capacity of `x` is `r`.
  have hroot : ∀ p ∈ s.1.chains, p.1.2 = x.2 → p.1 = r := fun p hp hpc ↦
    (hG.chains p hp).unique hr.fnode (hpc.trans hcap)
  have hform := simStep_form (.forward x) s hG.keys
  generalize simStep (.forward x) s = step at hform hv
  cases hform with
  | hit _ a h =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    obtain ⟨before, older, hsplit⟩ := List.append_of_mem (Common.mem_of_fwdLookup_eq_some h)
    have hsuf : (x, a) :: older <:+ s.1.edges := ⟨before, hsplit.symm⟩
    rcases hG.edges x a older hsuf with ⟨hF, hf⟩ | ⟨⟨p, hp, hpc, hpNF⟩, -⟩ | ⟨hf, hne⟩
    · exact ⟨Or.inr ⟨x, older, hsuf, hF, hf⟩, hF⟩
    · rw [hroot p hp hpc] at hpNF
      exact absurd hNF hpNF
    · exfalso
      rcases hr with rfl | ⟨x', older', hsuf', -, hf', -⟩
      · exact (capUsed_eq_false.mp hf).1 hcap
      · rcases suffix_cases hsuf hsuf' with h | h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj h).1
          exact hne hcap
        · exact ((capUsed_eq_false.mp hf').2 _ h).1 hcap
        · exact ((capUsed_eq_false.mp hf).2 _ h).2 hcap.symm
  | fresh _ chains hy hc hch =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨u, -, rfl⟩ := hv
    rw [violation_fresh hc] at hviol
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hviol
    exact ⟨Or.inr ⟨x, s.1.edges, List.suffix_refl _, QueryCache.cacheQuery_self _ _ _,
      hviol.1⟩, QueryCache.cacheQuery_self _ _ _⟩
  | hashed _ m r' β hy hc hch hm =>
    exfalso
    have hr' := List.find?_some hch
    simp only [decide_eq_true_eq] at hr'
    have := hroot (r', β) (List.mem_of_find?_eq_some hch) hr'
    dsimp only at this
    subst this
    exact Common.not_keccakNF_of_pad m β _
      ((Common.keccakPadding.unpad_eq_some_iff _ _).mp hm) hNF

end LeanPcs.Zk

end
