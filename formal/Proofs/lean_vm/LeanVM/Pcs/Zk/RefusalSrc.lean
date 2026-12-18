module

public import LeanVM.Pcs.Zk.Step.LazyOracle
public import LeanVM.Pcs.Zk.Step.HashedLe
public import LeanVM.Pcs.Zk.Step.Fresh

/-!
# The sources of the simulator's edges are distinct

`srcNodup_run_le`: in the run of any computation of the Merkle-lazy game's oracles that makes at
most `n` calls of `H`, `π` and `π⁻¹` (`askCost`), from a state of the simulator whose `N` edges
have distinct sources, the edges at the end have distinct sources but with probability at most
`n (N + n) / 2^1600`.

A forward call adds an edge at an input that had none, and a call it answered before adds none.
An inverse call that is not answered before draws a uniform state as the source of its new edge,
which is the source of one of the at most `N` edges with probability at most `N / 2^1600`.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The edges of a step -/

/-- An input that no edge answers is the source of no edge. -/
theorem not_mem_src_of_forwardLookup_none :
    ∀ (edges : Common.PermutationEdges Common.KState320) (x : Common.KState320),
      Common.forwardLookup edges x = none → x ∉ edges.map Prod.fst
  | [], _, _ => by simp
  | (a, b) :: edges, x, h => by
    rw [forwardLookup_cons] at h
    by_cases hax : a = x
    · simp [hax] at h
    · simp only [hax, ↓reduceIte] at h
      have := not_mem_src_of_forwardLookup_none edges x h
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e ↦ hax e.symm, this⟩

/-- An edge at a state that is the source of none keeps the sources distinct. -/
theorem SrcNodup.cons {σ σ' : RomSim} {a b : Common.KState320} (h : SrcNodup σ)
    (hnot : a ∉ σ.edges.map Prod.fst) (he : σ'.edges = (a, b) :: σ.edges) : SrcNodup σ' := by
  unfold SrcNodup at *
  rw [he, List.map_cons, List.nodup_cons]
  exact ⟨hnot, h⟩

/-- **A forward step of the simulator** adds no edge, or one at an input that had none. -/
theorem simStep_forward_edges (x : Common.KState320) (s : RomSim) (c : RomCache)
    {w : (Common.KState320 × RomSim) × RomCache} (hw : w ∈ support (simStep (.forward x) s c)) :
    w.1.2.edges = s.edges ∨
      ∃ y, w.1.2.edges = (x, y) :: s.edges ∧ Common.forwardLookup s.edges x = none := by
  rcases hx : Common.forwardLookup s.edges x with _ | y
  · rcases hch : Common.chainOf s.chains x with _ | ⟨r, β⟩
    · rw [simStep_of_chain_none c hx hch] at hw
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
      obtain ⟨v, -, rfl⟩ := hw
      exact .inr ⟨_, rfl, rfl⟩
    · rcases hm : Common.padding320.unpad (β ++ [Common.blockTo r x]) with _ | m
      · rw [simStep_of_unpad_none c hx hch hm] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, -, rfl⟩ := hw
        exact .inr ⟨_, rfl, rfl⟩
      · rw [simStep_of_unpad_some c hx hch hm] at hw
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨v, -, ec, -, rfl⟩ := hw
        exact .inr ⟨_, rfl, rfl⟩
  · rw [simStep_hit c hx] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    exact .inl rfl

/-! ## A uniform state is the source of an edge rarely -/

/-- **A uniform state is among the sources of a list of edges** with probability at most the
length of the list over `2^1600`. -/
theorem prEvent_uniform_mem_src_le (edges : Common.PermutationEdges Common.KState320) :
    Pr{let x ← $ᵗ Common.KState320}[x ∈ edges.map Prod.fst] ≤
      ((edges.length : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
  have h := SampleableType.prEvent_uniformSample_exists_eq_le (α := Common.KState320)
    (fun i : Fin (edges.map Prod.fst).length ↦ (edges.map Prod.fst).get i)
  rw [Common.card_kState320] at h
  refine (prEvent_mono _ _ _ fun x hx ↦ ?_).trans (h.trans (le_of_eq ?_))
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hx
    exact ⟨i, hi⟩
  · rw [List.length_map, Nat.cast_pow, Nat.cast_ofNat]

/-! ## One call -/

/-- **A call**: from a state whose edges have distinct sources and number at most `N`, the edges
after it have distinct sources but with probability at most `askCost · N / 2^1600`, and number at
most `N + askCost`. -/
theorem srcNodup_query {s : RomSim} {c : RomCache} {N : Nat} (hs : SrcNodup s)
    (hN : s.edges.length ≤ N) (t : LSpec.Domain) :
    Pr{let w ← runS (liftM (LSpec.query t)) s c}[¬SrcNodup w.1.2] ≤
        ((askCost t * N : ℕ) : ℝ≥0∞) / 2 ^ 1600 ∧
      ∀ w ∈ support (runS (liftM (LSpec.query t)) s c), w.1.2.edges.length ≤ N + askCost t := by
  have hkeep : ∀ (w : (LSpec.Range t × RomSim) × RomCache), w.1.2 = s →
      SrcNodup w.1.2 ∧ w.1.2.edges.length ≤ N + askCost t := fun w hw ↦ by
    rw [hw]
    exact ⟨hs, by omega⟩
  have hzero : (∀ w ∈ support (runS (liftM (LSpec.query t)) s c), w.1.2 = s) →
      Pr{let w ← runS (liftM (LSpec.query t)) s c}[¬SrcNodup w.1.2] ≤
          ((askCost t * N : ℕ) : ℝ≥0∞) / 2 ^ 1600 ∧
        ∀ w ∈ support (runS (liftM (LSpec.query t)) s c), w.1.2.edges.length ≤ N + askCost t := by
    intro h
    refine ⟨?_, fun w hw ↦ (hkeep w (h w hw)).2⟩
    rw [prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ hn (hkeep w (h w hw)).1]
    exact zero_le
  rcases t with (n | data | q) | ⟨data, digest⟩ | leaves
  · refine hzero fun w hw ↦ ?_
    rw [runS_coin] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨i, -, rfl⟩ := hw
    rfl
  · refine hzero fun w hw ↦ ?_
    rw [show (liftM (LSpec.query (.inl (.inr (.inl data)))) : OracleComp LSpec _) =
      lazyOps.hash data from rfl, runS_hash] at hw
    simp only [support_map, Set.mem_image] at hw
    obtain ⟨v, -, rfl⟩ := hw
    rfl
  · cases q with
    | forward x =>
      have hsupp : ∀ w ∈ support (runS (liftM (LSpec.query (.inl (.inr (.inr (.forward x))))))
          s c), SrcNodup w.1.2 ∧ w.1.2.edges.length ≤ N + 1 := by
        intro w hw
        rw [runS_permQuery] at hw
        simp only [support_map, Set.mem_image] at hw
        obtain ⟨v, hv, rfl⟩ := hw
        rcases simStep_forward_edges _ s c hv with he | ⟨y, he, hnone⟩
        · refine ⟨?_, ?_⟩
          · unfold SrcNodup at *
            rw [he]
            exact hs
          · rw [he]
            omega
        · refine ⟨hs.cons (not_mem_src_of_forwardLookup_none _ _ hnone) he, ?_⟩
          rw [he]
          simp only [List.length_cons]
          omega
      refine ⟨?_, fun w hw ↦ (hsupp w hw).2⟩
      rw [prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ hn (hsupp w hw).1]
      exact zero_le
    | inverse y =>
      rcases hy : Common.inverseLookup s.edges (state320Equiv y) with _ | x
      · have e := simStep_inverse_new c hy
        rw [runS_permQuery,
          show RpmVcv.mapQ state320Equiv (.inverse y) = .inverse (state320Equiv y) from rfl, e]
        simp only [bind_pure_comp, Functor.map_map]
        refine ⟨?_, ?_⟩
        · refine (prEvent_mono _ _ _ fun a ha ↦ ?_).trans
            ((prEvent_uniform_mem_src_le s.edges).trans ?_)
          · by_contra h
            exact ha (hs.cons h rfl)
          · exact ENNReal.div_le_div_right (by exact_mod_cast (by simpa [askCost] using hN)) _
        · intro w hw
          simp only [support_map, Set.mem_image] at hw
          obtain ⟨a, -, rfl⟩ := hw
          show s.edges.length + 1 ≤ N + 1
          omega
      · refine hzero fun w hw ↦ ?_
        rw [runS_permQuery] at hw
        simp only [RpmVcv.mapQ, simStep_inverse_hit c hy, support_map, support_pure,
          Set.mem_singleton_iff, Set.mem_image, exists_eq_left] at hw
        subst hw
        rfl
  · refine hzero fun w hw ↦ ?_
    rw [show (liftM (LSpec.query (.inr (.inl (data, digest)))) : OracleComp LSpec _) =
      lazyOps.program data digest from rfl, runS_program] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rfl
  · refine hzero fun w hw ↦ ?_
    rw [show (liftM (LSpec.query (.inr (.inr leaves))) : OracleComp LSpec _) =
      lazyOps.note leaves from rfl, runS_note] at hw
    simp only [support_pure, Set.mem_singleton_iff] at hw
    subst hw
    rfl

/-! ## A computation -/

/-- **The sources of the edges stay distinct.** In the run of a computation of at most `n` calls of
`H`, `π` and `π⁻¹`, from a state whose at most `N` edges have distinct sources, the edges at the end
have distinct sources but with probability at most `n (N + n) / 2^1600`. -/
theorem srcNodup_run_le {α : Type} (X : OracleComp LSpec α) :
    ∀ (n N : ℕ) (s : RomSim) (c : RomCache), Common.QueryCostAtMost X askCost n →
      s.edges.length ≤ N → SrcNodup s →
      Pr{let w ← runS X s c}[¬SrcNodup w.1.2] ≤ ((n * (N + n) : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
  induction X using OracleComp.inductionOn with
  | pure a =>
    intro n N s c _ _ hs
    rw [runS_pure]
    exact (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hn ↦ by
      simp only [support_pure, Set.mem_singleton_iff] at hw
      subst hw
      exact hn hs).trans_le zero_le
  | query_bind t k ih =>
    intro n N s c hX hN hs
    rw [Common.isWeightBound_query_bind_iff] at hX
    obtain ⟨hcost, hk⟩ := hX
    obtain ⟨hstep, hlen⟩ := srcNodup_query (c := c) hs hN t
    rw [runS_bind]
    refine (prEvent_bind_le_prEvent_add_of_support (ε := (((n - askCost t) *
      (N + askCost t + (n - askCost t)) : ℕ) : ℝ≥0∞) / 2 ^ 1600) _ _
        (fun w ↦ ¬SrcNodup w.1.2) _ fun w hw hnot ↦ ?_).trans ?_
    · exact ih w.1.1 (n - askCost t) (N + askCost t) w.1.2 w.2 (hk w.1.1)
        (hlen w hw) (not_not.mp hnot)
    · refine (add_le_add hstep le_rfl).trans ?_
      rw [ENNReal.div_add_div_same, ← Nat.cast_add]
      refine ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _
      have h1 : askCost t ≤ 1 := by
        rcases t with (_ | _ | _) | _ | _ <;> simp [askCost]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h0
      · rw [h0]
        simp
      · rw [h0] at hcost ⊢
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith

end LeanPcs.Zk

end
