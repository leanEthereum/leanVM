module

public import Common.RandomPermutation
public import Spec.Keccak
public import Common.Probability
import Common.QueryCost

/-!
# A forward-only computation replays against the lazy permutation

The lazily sampled permutation only adds edges, and a new forward edge is outside the domain: an
edge answered stays answered (`Ext`). So a computation that makes only forward calls returns, from
any later edges, the value it returned before, and changes nothing (`replay`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM.Semantics OracleComp OracleSpec Common

/-- **`F` keeps the answers of `E`**: every point `E` answers forward, `F` answers the same. -/
def Ext (E F : PermutationEdges KeccakState) : Prop :=
  ∀ x y, forwardLookup E x = some y → forwardLookup F x = some y

/-- A set of edges extends itself. -/
theorem Ext.refl (E : PermutationEdges KeccakState) : Ext E E := fun _ _ h ↦ h

/-- Extension of edges is transitive. -/
theorem Ext.trans {E F G : PermutationEdges KeccakState} (h1 : Ext E F) (h2 : Ext F G) :
    Ext E G := fun x y h ↦ h2 x y (h1 x y h)

/-- A new edge at an input with no image extends the edges. -/
theorem ext_cons {E : PermutationEdges KeccakState} {x y : KeccakState}
    (h : forwardLookup E x = none) : Ext E ((x, y) :: E) := by
  intro z w hz
  simp only [forwardLookup]
  split_ifs with hxz
  · subst hxz
    rw [h] at hz
    cases hz
  · exact hz

/-- A forward call keeps the answers, and answers `π x`. -/
theorem forward_step (x : KeccakState) (E : PermutationEdges KeccakState)
    (r : KeccakState × PermutationEdges KeccakState)
    (hr : r ∈ support ((lazyRandomPermutationOracles (.inr (.forward x))).run E)) :
    Ext E r.2 ∧ forwardLookup r.2 x = some r.1 := by
  simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
  split at hr
  · rename_i y hl
    simp only [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨Ext.refl _, hl⟩
  · rename_i hl
    simp only [support_map, Set.mem_image] at hr
    obtain ⟨y, -, rfl⟩ := hr
    exact ⟨ext_cons hl, by simp [forwardLookup]⟩

/-- A computation that makes only forward calls of the permutation. -/
def FwdOnly {α : Type} : OracleComp RandomPermutationOracles α → Prop
  | .pure _ => True
  | .liftBind (.inr (.forward _)) k => ∀ u, FwdOnly (k u)
  | .liftBind _ _ => False

/-- A forward query then a continuation is forward only when every continuation is. -/
theorem fwdOnly_query_bind {α : Type} (t : RandomPermutationOracles.Domain)
    (k : RandomPermutationOracles.Range t → OracleComp RandomPermutationOracles α) :
    FwdOnly (liftM (RandomPermutationOracles.query t) >>= k) ↔
      match t with
      | .inr (.forward _) => ∀ u, FwdOnly (k u)
      | _ => False := by
  rcases t with n | x | y <;> exact Iff.rfl

/-- **Running a forward-only computation keeps the answers.** -/
theorem fwdOnly_ext {α : Type} {X : OracleComp RandomPermutationOracles α} (hX : FwdOnly X) :
    ∀ (E : PermutationEdges KeccakState) (r : α × PermutationEdges KeccakState),
      r ∈ support ((simulateQ lazyRandomPermutationOracles X).run E) → Ext E r.2 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro E r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact Ext.refl _
  | query_bind t k ih =>
    intro E r hr
    rw [fwdOnly_query_bind] at hX
    rcases t with n | q
    · exact hX.elim
    · rcases q with x | y
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
        obtain ⟨s, hs, hr⟩ := hr
        exact (forward_step x E s hs).1.trans (ih s.1 (hX s.1) s.2 r hr)
      · exact hX.elim

/-- **Replay.** If a forward-only computation, run from the edges `E1`, returns `v` at the edges
`E2`, then from any edges `E3` that keep `E2`'s answers it returns `v` again and changes nothing. -/
theorem replay {α : Type} {X : OracleComp RandomPermutationOracles α} (hX : FwdOnly X) :
    ∀ (E1 E2 E3 : PermutationEdges KeccakState) (v : α),
      (v, E2) ∈ support ((simulateQ lazyRandomPermutationOracles X).run E1) → Ext E2 E3 →
      (simulateQ lazyRandomPermutationOracles X).run E3 = pure (v, E3) := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro E1 E2 E3 v hv _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hv ⊢
    rw [hv.1]
  | query_bind t k ih =>
    intro E1 E2 E3 v hv h23
    rw [fwdOnly_query_bind] at hX
    rcases t with n | q
    · exact hX.elim
    · rcases q with x | y
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hv ⊢
        obtain ⟨s, hs, hv⟩ := hv
        obtain ⟨hext, hlook⟩ := forward_step x E1 s hs
        have h2 := fwdOnly_ext (hX s.1) s.2 (v, E2) hv
        have hl3 : forwardLookup E3 x = some s.1 := (h2.trans h23) x s.1 hlook
        have : (lazyRandomPermutationOracles (.inr (.forward x))).run E3 = pure (s.1, E3) := by
          simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk, hl3]
        rw [this, pure_bind]
        exact ih s.1 (hX s.1) s.2 E2 E3 v hv h23
      · exact hX.elim


/-! ## Fewer than `2^255` edges: every answer is kept -/

/-- An input with a forward image is in the domain of the edges. -/
theorem mem_domain_of_forwardLookup : ∀ (E : PermutationEdges KeccakState) (x y : KeccakState),
    forwardLookup E x = some y → x ∈ E.map Prod.fst
  | [], _, _, h => by simp [forwardLookup] at h
  | (a, b) :: E, x, y, h => by
    simp only [forwardLookup] at h
    split_ifs at h with hax
    · simp [hax]
    · exact List.mem_cons_of_mem _ (mem_domain_of_forwardLookup E x y h)

/-- A short list misses some state. -/
theorem exists_not_mem (l : List KeccakState) (hl : l.length < 2 ^ 255) :
    ∃ y : KeccakState, y ∉ l := by
  by_contra hcon
  push Not at hcon
  have hsub : Rpm.allStates ⊆ l := fun y _ ↦ hcon y
  have h1 := (List.subperm_of_subset Rpm.nodup_allStates hsub).length_le
  have h2 : Rpm.allStates.length = Rpm.stateCount := by
    simp [Rpm.allStates]
  have h3 : 2 ^ 255 ≤ Rpm.stateCount := by
    rw [Rpm.stateCount_eq]
    calc 2 ^ 255 ≤ 2 ^ (64 * 25) := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      _ = (2 ^ 64) ^ 25 := pow_mul 2 64 25
  omega

/-- A call of the permutation or its inverse keeps the answers, and adds at most one edge, when
fewer than `2^255` edges are fixed. -/
theorem step_ext (t : RandomPermutationOracles.Domain) (E : PermutationEdges KeccakState)
    (hE : E.length < 2 ^ 255) (r : RandomPermutationOracles.Range t × PermutationEdges KeccakState)
    (hr : r ∈ support ((lazyRandomPermutationOracles t).run E)) :
    Ext E r.2 ∧ r.2.length ≤ E.length + permutationCallCost t := by
  rcases t with n | q
  · simp only [lazyRandomPermutationOracles] at hr
    simp at hr
    obtain ⟨y, rfl⟩ := hr
    exact ⟨Ext.refl _, by simp [permutationCallCost]⟩
  · rcases q with x | y
    · obtain ⟨h1, -⟩ := forward_step x E r hr
      refine ⟨h1, ?_⟩
      simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
      split at hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp [permutationCallCost]
      · simp only [support_map, Set.mem_image] at hr
        obtain ⟨y, -, rfl⟩ := hr
        simp [permutationCallCost]
    · simp only [lazyRandomPermutationOracles, lazyRandomPermutation, StateT.run_mk] at hr
      split at hr
      · simp only [support_pure, Set.mem_singleton_iff] at hr
        subst hr
        exact ⟨Ext.refl _, by simp [permutationCallCost]⟩
      · simp only [support_map, Set.mem_image] at hr
        obtain ⟨x, hx, rfl⟩ := hr
        have hnot : x ∉ E.map Prod.fst := by
          unfold uniformAvoiding at hx
          have hex := exists_not_mem (E.map Prod.fst) (by simpa using hE)
          simp only [hex, dite_true] at hx
          simp only [support_map, Set.mem_image] at hx
          obtain ⟨s, -, rfl⟩ := hx
          exact s.2
        refine ⟨fun z w hz ↦ ?_, by simp [permutationCallCost]⟩
        have hzm := mem_domain_of_forwardLookup E z w hz
        simp only [forwardLookup]
        split_ifs with hxz
        · subst hxz; exact absurd hzm hnot
        · exact hz


/-- **A computation of at most `N` calls keeps the answers** and adds at most `N` edges, from fewer
than `2^255` edges. -/
theorem ext_of_support {α : Type} {X : OracleComp RandomPermutationOracles α} {N : ℕ}
    (hX : QueryCostAtMost X permutationCallCost N) :
    ∀ (E : PermutationEdges KeccakState), E.length + N < 2 ^ 255 →
      ∀ r ∈ support ((simulateQ lazyRandomPermutationOracles X).run E),
        Ext E r.2 ∧ r.2.length ≤ E.length + N := by
  induction X using OracleComp.inductionOn generalizing N with
  | pure a =>
    intro E _ r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨Ext.refl _, by simp⟩
  | query_bind t k ih =>
    intro E hE r hr
    rw [isWeightBound_query_bind_iff] at hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    obtain ⟨s, hs, hr⟩ := hr
    have hc : permutationCallCost t ≤ N := hX.1
    obtain ⟨h1, h2⟩ := step_ext t E (by omega) s hs
    obtain ⟨h3, h4⟩ := ih s.1 (hX.2 s.1) s.2 (by omega) r hr
    exact ⟨h1.trans h3, by omega⟩


/-! ## A run is the run at a function that agrees with its final edges -/

/-- The oracles answered by a function `g` for the forward calls, in `Id`; a coin is `0` and an
inverse call its argument, which a forward-only computation never asks. -/
def idImpl (g : KeccakState → KeccakState) : QueryImpl RandomPermutationOracles Id
  | .inl n => (pure 0 : Id (Fin (n + 1)))
  | .inr (.forward x) => (pure (g x) : Id KeccakState)
  | .inr (.inverse y) => (pure y : Id KeccakState)

/-- The function of the edges `E`: their forward answers, the default state elsewhere. -/
def gOf (E : PermutationEdges KeccakState) : KeccakState → KeccakState :=
  fun x ↦ (forwardLookup E x).getD default

/-- The function of the edges agrees with them where they are defined. -/
theorem gOf_agrees (E : PermutationEdges KeccakState) :
    ∀ x y, forwardLookup E x = some y → gOf E x = y := fun x y h ↦ by simp [gOf, h]

/-- **A forward-only run is the run in `Id` at any function that agrees with its final edges.** -/
theorem fwdOnly_eval {α : Type} {X : OracleComp RandomPermutationOracles α} (hX : FwdOnly X)
    (g : KeccakState → KeccakState) :
    ∀ (E : PermutationEdges KeccakState) (r : α × PermutationEdges KeccakState),
      r ∈ support ((simulateQ lazyRandomPermutationOracles X).run E) →
      (∀ x y, forwardLookup r.2 x = some y → g x = y) → simulateQ (idImpl g) X = r.1 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro E r hr _
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    rfl
  | query_bind t k ih =>
    intro E r hr hg
    rw [fwdOnly_query_bind] at hX
    rcases t with n | q
    · exact hX.elim
    · rcases q with x | y
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
        obtain ⟨s, hs, hr⟩ := hr
        obtain ⟨-, hlook⟩ := forward_step x E s hs
        have h2 := fwdOnly_ext (hX s.1) s.2 r hr
        have hgx : g x = s.1 := hg x s.1 (h2 x s.1 hlook)
        have hk := ih s.1 (hX s.1) s.2 r hr hg
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map]
        change simulateQ (idImpl g) (k (g x)) = r.1
        rw [hgx]
        exact hk
      · exact hX.elim

/-! ## The computations over the two calls are forward-only -/

/-- A pure computation is forward only. -/
theorem fwdOnly_pure {α : Type} (a : α) : FwdOnly (pure a : OracleComp RandomPermutationOracles α) :=
  trivial

/-- A bind of forward-only computations is forward only. -/
theorem fwdOnly_bind {α β : Type} {X : OracleComp RandomPermutationOracles α}
    {f : α → OracleComp RandomPermutationOracles β} (hX : FwdOnly X) (hf : ∀ a, FwdOnly (f a)) :
    FwdOnly (X >>= f) := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih =>
    rw [bind_assoc, fwdOnly_query_bind]
    rw [fwdOnly_query_bind] at hX
    rcases t with n | q
    · exact hX.elim
    · rcases q with x | y
      · exact fun u ↦ ih u (hX u)
      · exact hX.elim

/-- A permutation query is forward only. -/
theorem fwdOnly_queryPermutation (x : KeccakState) :
    FwdOnly (queryPermutation x) := by
  have := (fwdOnly_query_bind (α := KeccakState) (.inr (.forward x)) pure).2 (fun u ↦ trivial)
  simpa [queryPermutation] using this

/-- Absorbing is forward only. -/
theorem fwdOnly_absorbWith : ∀ (k : ℕ) (state : KeccakState) (data : List UInt8),
    FwdOnly (LeanVM.Protocol.KeccakHash.absorbWith queryPermutation k state data)
  | 0, state, data => by
    simp only [LeanVM.Protocol.KeccakHash.absorbWith, LeanVM.Protocol.KeccakHash.absorbBlockWith]
    exact fwdOnly_queryPermutation _
  | k + 1, state, data => by
    simp only [LeanVM.Protocol.KeccakHash.absorbWith, LeanVM.Protocol.KeccakHash.absorbBlockWith]
    exact fwdOnly_bind (fwdOnly_queryPermutation _) fun _ ↦ fwdOnly_absorbWith k _ _

/-- The Keccak hash is forward only. -/
theorem fwdOnly_keccak256With (data : List UInt8) :
    FwdOnly (LeanVM.Protocol.KeccakHash.keccak256With queryPermutation data) := by
  unfold LeanVM.Protocol.KeccakHash.keccak256With
  exact fwdOnly_bind (fwdOnly_absorbWith _ _ _) fun _ ↦ fwdOnly_pure _

end LeanPcs.Complete

end
