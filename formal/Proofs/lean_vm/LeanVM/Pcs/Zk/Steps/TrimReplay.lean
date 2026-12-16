module

public import LeanVM.Pcs.Zk.Steps.TrimDriver

/-!
# The out-of-domain points are recomputed alike while the freshness flag is down

A computation that only calls the permutation forward, run again on a later state that is good,
finds every answer where the first run left it (`Replays`): the inputs of a good state are
distinct, so no later edge hides an earlier one. The out-of-domain points are such a computation
(`replays_oodPointsWith`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-- An edge of a log with distinct inputs is the answer of the log at its input. -/
theorem fwdLookup_of_mem_nodup {S : Type} [DecidableEq S] :
    ∀ {edges : Common.PermutationEdges S} {x y : S}, (x, y) ∈ edges →
      (edges.map Prod.fst).Nodup → Common.forwardLookup edges x = some y
  | (a, b) :: edges, x, y, hmem, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with h | h
    · cases h
      simp [Common.forwardLookup]
    · have hne : a ≠ x := fun e ↦ hnd.1 (by rw [e]; exact List.mem_map.mpr ⟨(x, y), h, rfl⟩)
      simp only [Common.forwardLookup, hne, ite_false]
      exact fwdLookup_of_mem_nodup h hnd.2

/-- **A computation replays**: run again from a later good state, it returns what it returned
and changes nothing. -/
def Replays {α : Type} (X : OracleComp LSpec α) : Prop :=
  ∀ st y, Reach X st y → Inv st → ∀ st', Ext y.2 st' → Inv st' → st'.2 = false →
    ∀ z, Reach X st' z → z = (y.1, st')

/-- A value replays. -/
theorem replays_pure {α : Type} (a : α) : Replays (pure a : OracleComp LSpec α) := by
  intro st y hy _ st' _ _ _ z hz
  rw [reach_pure] at hy hz
  rw [hz, hy]

/-- A computation that replays, then continuations that replay, replays. -/
theorem Replays.bind {α β : Type} {X : OracleComp LSpec α} {f : α → OracleComp LSpec β}
    (hX : Replays X) (hf : ∀ a, Replays (f a)) : Replays (X >>= f) := by
  intro st y hy hi st' he hi' hflag z hz
  obtain ⟨y1, hy1, hy2, hi1, -, e2⟩ := reach_bind' hy hi
  obtain ⟨z1, hz1, hz2⟩ := reach_bind.mp hz
  have h1 := hX st y1 hy1 hi st' (e2.trans he) hi' hflag z1 hz1
  subst h1
  exact hf y1.1 y1.2 y hy2 hi1 st' he hi' hflag z hz2

/-- A forward step of the simulator leaves its edge. -/
theorem simStep_forward_edge (x : Common.KState) (s : RomState) (hF : FKeys s)
    {v : (Common.KState × RomSim) × RomCache} (hv : v ∈ support (simStep (.forward x) s)) :
    (x, v.1.1) ∈ v.1.2.edges := by
  have hform := simStep_form (.forward x) s hF
  generalize simStep (.forward x) s = step at hform hv
  cases hform with
  | hit _ a h =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    subst hv
    exact Common.mem_of_fwdLookup_eq_some h
  | fresh _ chains hy' hc hch =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨u, -, rfl⟩ := hv
    exact List.mem_cons_self
  | hashed _ m r β hy' hc hch hm =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
    obtain ⟨w, -, ec, -, rfl⟩ := hv
    exact List.mem_cons_self

/-- A forward step of the simulator at an input it holds returns its answer and changes
nothing. -/
theorem simStep_forward_hit (x a : Common.KState) (s : RomState) (hF : FKeys s)
    (hlook : Common.forwardLookup s.1.edges x = some a)
    {v : (Common.KState × RomSim) × RomCache} (hv : v ∈ support (simStep (.forward x) s)) :
    v = ((a, s.1), s.2) := by
  have hform := simStep_form (.forward x) s hF
  generalize simStep (.forward x) s = step at hform hv
  cases hform with
  | hit _ a' h =>
    simp only [support_pure, Set.mem_singleton_iff] at hv
    rw [hv, Option.some.inj (h.symm.trans hlook)]
  | fresh _ chains hy' hc hch =>
    rw [hlook] at hy'
    cases hy'
  | hashed _ m r β hy' hc hch hm =>
    rw [hlook] at hy'
    cases hy'

/-- A call of the permutation leaves its edge. -/
theorem perm_edge {x : KeccakState} {st : RomState × Bool}
    {y : KeccakState × (RomState × Bool)} (hy : Reach (lazyOps.perm x) st y) (hi : Inv st) :
    (KState.toRpm x, KState.toRpm y.1) ∈ y.2.1.1.edges := by
  obtain ⟨r, hr, rfl⟩ := mem_support_withFlag (reach_query.mp hy)
  rw [flatImpl_perm_run, support_map] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  have h := simStep_forward_edge (KState.toRpm x) st.1 hi.keys hv
  rw [← toRpm_ofRpm v.1.1] at h
  exact h

/-- **A call of the permutation replays.** -/
theorem replays_perm (x : KeccakState) : Replays (lazyOps.perm x) := by
  intro st y hy hi st' he hi' hflag z hz
  have hlook := fwdLookup_of_mem_nodup (he.edges.subset (perm_edge hy hi)) (hi'.good hflag).nodup
  obtain ⟨r, hr, rfl⟩ := mem_support_withFlag (reach_query.mp hz)
  rw [flatImpl_perm_run, support_map] at hr
  obtain ⟨v, hv, rfl⟩ := hr
  obtain rfl := simStep_forward_hit (KState.toRpm x) _ st'.1 hi'.keys hlook hv
  refine Prod.ext (ofRpm_toRpm _) (Prod.ext rfl ?_)
  change (st'.2 || violation st'.1 st'.1) = st'.2
  rw [violation_of_edges_eq rfl, Bool.or_false]

/-- A list of computations that replay replays. -/
theorem replays_mapM {α β : Type} (f : α → OracleComp LSpec β) (hf : ∀ a, Replays (f a)) :
    ∀ l : List α, Replays (l.mapM f)
  | [] => by
    rw [List.mapM_nil]
    exact replays_pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact (hf a).bind fun _ ↦ (replays_mapM f hf l).bind fun _ ↦ replays_pure _

/-- The sponge's absorption over the permutation replays. -/
theorem replays_absorbWith : ∀ (k : Nat) (state : KeccakState) (data : List UInt8),
    Replays (absorbWith lazyOps.perm k state data)
  | 0, _, _ => replays_perm _
  | k + 1, _, _ => (replays_perm _).bind fun _ ↦ replays_absorbWith k _ _

/-- Keccak-256 over the permutation replays. -/
theorem replays_keccak256With (data : List UInt8) :
    Replays (keccak256With lazyOps.perm data) :=
  (replays_absorbWith _ _ _).bind fun _ ↦ replays_pure _

/-- **The out-of-domain points replay.** -/
theorem replays_oodPointsWith (shape : Shape) (root : Digest256) :
    Replays (oodPointsWith lazyOps.perm shape root) := by
  unfold oodPointsWith
  exact (replays_mapM _ (fun _ ↦ (replays_keccak256With _).bind fun _ ↦ replays_pure _) _).bind
    fun _ ↦ (replays_mapM _ (fun _ ↦ (replays_keccak256With _).bind fun _ ↦ replays_pure _)
      _).bind fun _ ↦ replays_pure _

/-- The out-of-domain points of the view of a Merkle-lazy opening are recomputed first. -/
theorem reach_lazyProve_ood {shape : Shape} {commitment : Commitment} {claim : PcsClaim shape.n}
    {firstLevels : Array (Array Digest256)} {usedWords : List E × List E → Vector K (2 ^ shape.n)}
    {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    {st : RomState × Bool} {z : (Option Proof × ProveView) × (RomState × Bool)}
    (hz : Reach (lazyProve lazyOps shape commitment claim firstLevels none usedWords) st z) :
    ∃ y, Reach (oodPointsWith lazyOps.perm shape commitment.root) st y ∧
      z.1.2.oodPoints = y.1 := by
  unfold lazyProve at hz
  simp only [Option.mapM_none, pure_bind] at hz
  split at hz
  · obtain ⟨⟨ood, st1⟩, hy1, hz⟩ := reach_bind.mp hz
    refine ⟨_, hy1, ?_⟩
    obtain ⟨⟨seed, st2⟩, -, hz⟩ := reach_bind.mp hz
    obtain ⟨⟨coins, st3⟩, -, hz⟩ := reach_bind.mp hz
    obtain ⟨⟨u, st4⟩, -, hz⟩ := reach_bind.mp hz
    obtain ⟨⟨⟨a, driver⟩, st5⟩, -, hz⟩ := reach_bind.mp hz
    dsimp only at hz
    split at hz
    · rw [reach_pure] at hz
      rw [hz]
    · obtain ⟨⟨res, st6⟩, -, hz⟩ := reach_bind.mp hz
      dsimp only at hz
      split at hz <;>
      · rw [reach_pure] at hz
        rw [hz]
  · next hne => exact (hne _ _ hl).elim

end LeanPcs.Zk

end
