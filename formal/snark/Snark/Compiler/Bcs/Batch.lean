/-
  Snark.Compiler.Bcs.Batch

  Batch knowledge soundness (`Snark/Statement/Compiler/BcsBatch.lean`) from knowledge soundness,
  at the same bound, for any argument and extractor; the BCS transformation's and the SNARK's
  batch theorems as its instances; the permutation calls of a batch adversary with its
  verifications.
-/

module

public import Snark.Statement.Compiler.BcsBatch
public import Snark.Compiler.Bcs.Sound
public import Snark.Compiler.Bcs.SnarkIop
public import Snark.Compiler.Bcs.Rpm
public import Common.CostCombinators

/-!
# Batch knowledge soundness from knowledge soundness

`Argument.batchKnowledgeSound_of_knowledgeSound`: a knowledge-soundness bound of an argument for a
straight-line extractor is a batch knowledge-soundness bound for it. The single adversary runs the
batch adversary with its verifications, its queries recorded (it makes the same queries,
`queryCostAtMost_logged`), and outputs the first pair the verifier accepted whose extraction from
the record returns no witness (`firstBreak`). Its transcript is the record (`logged_logged`). The
experiment's verifier on that pair answers as before: the verifier makes forward calls only, each
answered at once where the permutation is recorded, and the verifications after that pair only
record more answers (`Replays`, `Argument.verified_replay`).

The batch adversary pays for its verifications, so the bound is at their calls too:
`Argument.queryCostAtMost_batchRun` counts `Q + k·V·2^30` for an adversary of `Q` calls of its own
and at most `k` pairs (`Argument.queryCostAtMost_verifier`), and
`Argument.BatchKnowledgeSound.le_of_pairs` is the bound at that count.

`bcsBatchKnowledgeSound_holds` and `snarkArgumentBatchKnowledgeSound_holds` are the instances at
`bcsKnowledgeSound_holds` and `snarkArgumentKnowledgeSound_holds`.
-/

namespace Snark

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Iop
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog PermutationEdges queryPermutation
  loggedOracles lazyRandomPermutationOracles runWithRandomPermutation QueryCostAtMost
  permutationCallCost)
open scoped ENNReal

@[expose] public section

/-! ## The record of a run -/

/-- **A run recorded twice from the same transcript records the same queries.** -/
theorem logged_logged {α : Type} (oc : OracleComp RandomPermutationOracles α) :
    ∀ s : OracleQueryLog,
      (simulateQ loggedOracles ((simulateQ loggedOracles oc).run s)).run s =
        (fun r ↦ (r, r.2)) <$> (simulateQ loggedOracles oc).run s := by
  induction oc using OracleComp.inductionOn with
  | pure x => intro s; simp
  | query_bind t k ih =>
    intro s
    simp [loggedOracles, ih]

/-- **The recorded run, against the lazy permutation, is the run**, the record left out. -/
theorem lazy_logged {α : Type} (oc : OracleComp RandomPermutationOracles α) :
    ∀ (s : OracleQueryLog) (E : PermutationEdges KeccakState),
      (fun p : (α × OracleQueryLog) × PermutationEdges KeccakState ↦ (p.1.1, p.2)) <$>
        (simulateQ lazyRandomPermutationOracles ((simulateQ loggedOracles oc).run s)).run E =
      (simulateQ lazyRandomPermutationOracles oc).run E := by
  induction oc using OracleComp.inductionOn with
  | pure x => intro s E; simp
  | query_bind t k ih =>
    intro s E
    rcases t with n | q
    · simp [loggedOracles, lazyRandomPermutationOracles, ih]
    · simp [loggedOracles, lazyRandomPermutationOracles, ih]

/-- **Recording a run makes its queries.** -/
theorem queryCostAtMost_logged {α : Type} {oc : OracleComp RandomPermutationOracles α} {Q : ℕ}
    (h : QueryCostAtMost oc permutationCallCost Q) (s : OracleQueryLog) :
    QueryCostAtMost ((simulateQ loggedOracles oc).run s) permutationCallCost Q := by
  refine Common.isWeightBound_run_simulateQ loggedOracles _ _ (fun t s ↦ ?_) h s
  have e : (loggedOracles t).run s =
      (fun u ↦ (u, s ++ [⟨t, u⟩])) <$> liftM (RandomPermutationOracles.query t) := by
    simp [loggedOracles]
  rw [e]
  exact Common.isWeightBound_map _ (Common.isWeightBound_query _ t)

/-! ## Answering again -/

/-- Every forward answer recorded in `E` is recorded in `E'`. -/
def Extends (E E' : PermutationEdges KeccakState) : Prop :=
  ∀ x y, Common.forwardLookup E x = some y → Common.forwardLookup E' x = some y

theorem Extends.refl (E : PermutationEdges KeccakState) : Extends E E := fun _ _ h ↦ h

theorem Extends.trans {E₁ E₂ E₃ : PermutationEdges KeccakState} (h₁ : Extends E₁ E₂)
    (h₂ : Extends E₂ E₃) : Extends E₁ E₃ := fun x y h ↦ h₂ x y (h₁ x y h)

/-- **A computation that answers again what it answered**: from a state, it records more forward
answers only; and from any state recording the forward answers it ended with, it returns the same
value at once, recording nothing. -/
def Replays {α : Type} (c : StateT (PermutationEdges KeccakState) ProbComp α) : Prop :=
  ∀ E a E', (a, E') ∈ support (c.run E) →
    Extends E E' ∧ ∀ E'', Extends E' E'' → c.run E'' = pure (a, E'')

theorem replays_pure {α : Type} (a : α) :
    Replays (pure a : StateT (PermutationEdges KeccakState) ProbComp α) := by
  intro E b E' h
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨Extends.refl _, fun E'' _ ↦ by simp⟩

theorem replays_bind {α β : Type} {c : StateT (PermutationEdges KeccakState) ProbComp α}
    {f : α → StateT (PermutationEdges KeccakState) ProbComp β} (hc : Replays c)
    (hf : ∀ a, Replays (f a)) : Replays (c >>= f) := by
  intro E b E₂ h
  rw [StateT.run_bind, mem_support_bind_iff] at h
  obtain ⟨⟨a, E₁⟩, h₁, h₂⟩ := h
  obtain ⟨e₁, r₁⟩ := hc E a E₁ h₁
  obtain ⟨e₂, r₂⟩ := hf a E₁ b E₂ h₂
  refine ⟨e₁.trans e₂, fun E'' hE ↦ ?_⟩
  rw [StateT.run_bind, r₁ E'' (e₂.trans hE), pure_bind]
  exact r₂ E'' hE

theorem forwardLookup_cons_self (E : PermutationEdges KeccakState) (x y : KeccakState) :
    Common.forwardLookup ((x, y) :: E) x = some y := by
  simp [Common.forwardLookup]

theorem forwardLookup_cons_of_ne (E : PermutationEdges KeccakState) {x x' : KeccakState}
    (y : KeccakState) (h : x ≠ x') :
    Common.forwardLookup ((x, y) :: E) x' = Common.forwardLookup E x' := by
  simp [Common.forwardLookup, h]

theorem run_forward_of_some {E : PermutationEdges KeccakState} {x y : KeccakState}
    (hl : Common.forwardLookup E x = some y) :
    (lazyPermutationForward x).run E = pure (y, E) := by
  simp only [lazyPermutationForward, Common.lazyRandomPermutation, StateT.run_mk, hl]

theorem mem_support_forward_of_some {E E' : PermutationEdges KeccakState} {x a y : KeccakState}
    (h : (a, E') ∈ support ((lazyPermutationForward x).run E))
    (hl : Common.forwardLookup E x = some y) : a = y ∧ E' = E := by
  simp only [lazyPermutationForward, Common.lazyRandomPermutation, StateT.run_mk] at h
  rw [hl] at h
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact h

theorem mem_support_forward_of_none {E E' : PermutationEdges KeccakState} {x a : KeccakState}
    (h : (a, E') ∈ support ((lazyPermutationForward x).run E))
    (hl : Common.forwardLookup E x = none) : E' = (x, a) :: E := by
  simp only [lazyPermutationForward, Common.lazyRandomPermutation, StateT.run_mk] at h
  rw [hl] at h
  simp only [support_map, Set.mem_image, Prod.mk.injEq] at h
  obtain ⟨y, -, rfl, rfl⟩ := h
  rfl

/-- **A forward call answers again**: its answer is recorded, and a recorded answer is returned at
once. -/
theorem replays_forward (x : KeccakState) : Replays (lazyPermutationForward x) := by
  intro E a E' h
  cases hl : Common.forwardLookup E x with
  | none =>
    obtain rfl := mem_support_forward_of_none h hl
    refine ⟨fun x' y' h' ↦ ?_, fun E'' hE ↦
      run_forward_of_some (hE x _ (forwardLookup_cons_self E x _))⟩
    by_cases hx : x = x'
    · subst hx
      rw [hl] at h'
      cases h'
    · rw [forwardLookup_cons_of_ne E _ hx]
      exact h'
  | some y =>
    obtain ⟨rfl, rfl⟩ := mem_support_forward_of_some h hl
    exact ⟨Extends.refl _, fun E'' hE ↦ run_forward_of_some (hE x _ hl)⟩

theorem replays_absorbWith :
    ∀ (n : ℕ) (s : KeccakState) (d : List UInt8),
      Replays (absorbWith lazyPermutationForward n s d)
  | 0, _, _ => replays_forward _
  | n + 1, _, _ => replays_bind (replays_forward _) fun _ ↦ replays_absorbWith n _ _

theorem replays_keccak256With (d : List UInt8) :
    Replays (keccak256With lazyPermutationForward d) :=
  replays_bind (replays_absorbWith _ _ _) fun _ ↦ replays_pure _

/-- **The two calls over the lazy permutation answer again**, and so does every computation over
them. -/
theorem replays_calls {α : Type} (v : OracleComp KeccakCalls α) :
    Replays (simulateQ keccakCallsOverRandomPermutation v) := by
  induction v using OracleComp.inductionOn with
  | pure a => simpa using replays_pure a
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    refine replays_bind ?_ ih
    rcases t with d | s
    · exact replays_keccak256With d
    · exact replays_forward s

/-- **The verifier answers again.** -/
theorem Argument.replays_verifier (A : Argument) (x : A.Statement) (proof : Proof) :
    Replays (simulateQ lazyRandomPermutationOracles (A.verifier queryPermutation x proof)) := by
  rw [A.verifier_queryPermutation, simulateQ_lazy_keccakCallsOverQueryPermutation]
  exact replays_calls _

/-- **The verifications answer again**: after the verifier ran on a list of pairs, it returns
every pair's verdict again at once from any state recording the answers they ended with. -/
theorem Argument.verified_replay (A : Argument) :
    ∀ (ps : List (A.Statement × Proof)) (E₀ E : PermutationEdges KeccakState)
      (rs : List ((A.Statement × Proof) × Bool)),
      (rs, E) ∈ support ((simulateQ lazyRandomPermutationOracles
        (ps.mapM fun z ↦ (z, ·) <$> A.verifier queryPermutation z.1 z.2)).run E₀) →
      Extends E₀ E ∧ ∀ r ∈ rs, ∀ E'', Extends E E'' →
        (simulateQ lazyRandomPermutationOracles
          (A.verifier queryPermutation r.1.1 r.1.2)).run E'' = pure (r.2, E'')
  | [], E₀, E, rs, h => by
    simp only [List.mapM_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Extends.refl _, by simp⟩
  | z :: ps, E₀, E, rs, h => by
    rw [List.mapM_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨b, E₁⟩, h₁, h⟩ := h
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨bs, E₂⟩, h₂, h₃⟩ := h
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h₃
    obtain ⟨rfl, rfl⟩ := h₃
    rw [simulateQ_map, StateT.run_map, support_map] at h₁
    obtain ⟨⟨acc, E₁'⟩, h₁, hb⟩ := h₁
    simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨e₁, r₁⟩ := A.replays_verifier z.1 z.2 E₀ acc E₁' h₁
    obtain ⟨e₂, r₂⟩ := A.verified_replay ps E₁' E bs h₂
    refine ⟨e₁.trans e₂, fun r hr E'' hE ↦ ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact r₁ E'' (e₂.trans hE)
    · exact r₂ r hr E'' hE

/-! ## The first break -/

/-- The verifier accepted the pair, and the extractor on the transcript `T` returns no witness of
the relation. -/
def Breaks {X : Type} {W : X → Type} (Relation : (x : X) → W x → Prop)
    (extractor : StraightLineExtractor X W) (T : OracleQueryLog) (r : (X × Proof) × Bool) : Prop :=
  r.2 = true ∧ ¬ ∃ w, extractor r.1.1 T r.1.2 = some w ∧ Relation r.1.1 w

open Classical in
/-- **The first break**: the first pair of `rs` that `Breaks` on `T`, or `d` if there is none. -/
noncomputable def firstBreak {X : Type} {W : X → Type} (Relation : (x : X) → W x → Prop)
    (extractor : StraightLineExtractor X W) (d : X × Proof) (rs : List ((X × Proof) × Bool))
    (T : OracleQueryLog) : X × Proof :=
  match rs.find? fun r ↦ decide (Breaks Relation extractor T r) with
  | some r => r.1
  | none => d

theorem firstBreak_spec {X : Type} {W : X → Type} {Relation : (x : X) → W x → Prop}
    {extractor : StraightLineExtractor X W} (d : X × Proof) {rs : List ((X × Proof) × Bool)}
    {T : OracleQueryLog} (h : ∃ r ∈ rs, Breaks Relation extractor T r) :
    ∃ r ∈ rs, Breaks Relation extractor T r ∧ firstBreak Relation extractor d rs T = r.1 := by
  classical
  unfold firstBreak
  cases hf : rs.find? fun r ↦ decide (Breaks Relation extractor T r) with
  | some r =>
    have hp := List.find?_some hf
    exact ⟨r, List.mem_of_find?_eq_some hf, of_decide_eq_true hp, rfl⟩
  | none =>
    obtain ⟨r, hr, hb⟩ := h
    exact absurd (decide_eq_true hb) (List.find?_eq_none.mp hf r hr)

/-! ## The reduction -/

namespace Argument

variable (A : Argument)

/-- **Batch knowledge soundness from knowledge soundness**, at the same bound, for any extractor:
see the module docstring. -/
theorem batchKnowledgeSound_of_knowledgeSound {W : A.Statement → Type}
    {Relation : (x : A.Statement) → W x → Prop} {extractor : StraightLineExtractor A.Statement W}
    {bound : ℕ → ENNReal} (h : A.KnowledgeSound Relation extractor bound) :
    A.BatchKnowledgeSound Relation extractor bound := by
  classical
  intro B Q hQ
  by_cases hX : Nonempty A.Statement
  swap
  · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _
      fun _ _ ⟨o, _, _⟩ ↦ hX ⟨o.statement⟩) zero_le
  obtain ⟨x₀⟩ := hX
  let M := (simulateQ loggedOracles (A.batchRun B)).run []
  let pick : List ((A.Statement × Proof) × Bool) × OracleQueryLog → A.Statement × Proof :=
    fun p ↦ firstBreak Relation extractor (x₀, ⟨[], []⟩) p.1 p.2
  let adv : Adversary A.Statement := (pick <$> M : OracleComp RandomPermutationOracles _)
  refine le_trans ?_ (h adv Q (Common.isWeightBound_map _ (queryCostAtMost_logged hQ [])))
  have hb : A.batchKnowledgeExperiment B =
      (simulateQ lazyRandomPermutationOracles M).run [] >>= fun q ↦
        pure (q.1.1.map fun r ↦ (⟨r.1.1, r.1.2, r.2, q.1.2⟩ : Outcome A.Statement)) := by
    change runWithRandomPermutation (M >>= fun p ↦ pure (p.1.map fun r ↦
      (⟨r.1.1, r.1.2, r.2, p.2⟩ : Outcome A.Statement))) = _
    simp [runWithRandomPermutation, StateT.run'_eq]
  have hadv : (simulateQ loggedOracles adv).run [] = (fun r ↦ (pick r, r.2)) <$> M := by
    simp only [adv, simulateQ_map, StateT.run_map]
    rw [logged_logged, Functor.map_map]
  have hs : A.knowledgeExperiment adv =
      (simulateQ lazyRandomPermutationOracles M).run [] >>= fun q ↦
        (fun v : Bool × PermutationEdges KeccakState ↦
            (⟨(pick q.1).1, (pick q.1).2, v.1, q.1.2⟩ : Outcome A.Statement)) <$>
          (simulateQ lazyRandomPermutationOracles
            (A.verifier queryPermutation (pick q.1).1 (pick q.1).2)).run q.2 := by
    change runWithRandomPermutation ((simulateQ loggedOracles adv).run [] >>= fun p ↦
      A.verifier queryPermutation p.1.1 p.1.2 >>= fun acc ↦
        pure (⟨p.1.1, p.1.2, acc, p.2⟩ : Outcome A.Statement)) = _
    rw [hadv]
    simp [runWithRandomPermutation, StateT.run'_eq]
  rw [hb, hs]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun q hq ↦ ?_
  obtain ⟨⟨rs, T⟩, E⟩ := q
  rw [prEvent_pure]
  split_ifs with hbad
  swap
  · exact zero_le
  have hbreak : ∃ r ∈ rs, Breaks Relation extractor T r := by
    obtain ⟨o, ho, hacc, hw⟩ := hbad
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ho
    exact ⟨r, hr, hacc, hw⟩
  obtain ⟨r, hr, ⟨hacc, hw⟩, hpick⟩ := firstBreak_spec (x₀, ⟨[], []⟩) hbreak
  have hu : (rs, E) ∈ support ((simulateQ lazyRandomPermutationOracles (A.batchRun B)).run []) := by
    rw [← lazy_logged (A.batchRun B) [] [], support_map]
    exact ⟨_, hq, rfl⟩
  rw [batchRun, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hu
  obtain ⟨⟨ps, E₀⟩, -, hu⟩ := hu
  have hv := (A.verified_replay ps E₀ E rs hu).2 r hr E (Extends.refl E)
  have hp : pick (rs, T) = r.1 := hpick
  simp only [hp, hv, map_pure]
  rw [prEvent_pure_prop]
  split_ifs with hc
  · exact le_rfl
  · exact absurd ⟨hacc, hw⟩ hc

/-! ## The calls of a batch adversary with its verifications -/

/-- A query bound through a simulation, each query answered within its weight. -/
theorem _root_.Snark.queryCostAtMost_simulateQ {ι ι' : Type} {spec : OracleSpec.{0, 0} ι}
    {spec' : OracleSpec.{0, 0} ι'} {α : Type} (impl : QueryImpl spec (OracleComp spec'))
    (w : ι → ℕ) (w' : ι' → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t) w' (w t))
    {oa : OracleComp spec α} {Q : ℕ} (h : QueryCostAtMost oa w Q) :
    QueryCostAtMost (simulateQ impl oa) w' Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => simpa using Common.isWeightBound_pure a w' Q
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map]
    exact ((hstep t).bind fun u ↦ ih u (h.2 u)).mono (by omega)

/-- **The verifier's permutation calls**, for a valid seeding: at most `fsVerifierCalls n · 2^30`. -/
theorem queryCostAtMost_verifier (hσ : A.seeding.Valid) {height n bits : ℕ}
    (hres : ∀ x, Resources (A.program x) height n bits) (x : A.Statement) (proof : Proof) :
    QueryCostAtMost (A.verifier queryPermutation x proof) permutationCallCost
      (fsVerifierCalls n * 2 ^ 30) := by
  rw [A.verifier_queryPermutation]
  refine queryCostAtMost_simulateQ _ Rpm.hashBlocks _ (fun t ↦ ?_)
    (A.isWeightBound_verifierCalls hσ hres (x, proof))
  rcases t with d | s
  · have := Common.isWeightBound_absorbWith (Q' := 0)
      (g := fun s : KeccakState ↦ (pure #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2,
        Keccak.lane s 3] : OracleComp RandomPermutationOracles Digest256))
      (fun _ ↦ Common.isWeightBound_pure _ _ _) (d.length / rate) (Vector.replicate 25 0) d
    simpa [Rpm.hashBlocks, keccakCallsOverQueryPermutation, keccak256With, rate] using this
  · exact Common.isWeightBound_query permutationCallCost (.inr (.forward s))

/-- **The calls of a batch adversary with its verifications**: its own `Q`, and the verifier's
`fsVerifierCalls n · 2^30` for each of at most `k` pairs. -/
theorem queryCostAtMost_batchRun (hσ : A.seeding.Valid) {height n bits : ℕ}
    (hres : ∀ x, Resources (A.program x) height n bits)
    {adversary : OracleComp RandomPermutationOracles (List (A.Statement × Proof))}
    {Q k : ℕ} (hA : QueryCostAtMost adversary permutationCallCost Q)
    (hk : ∀ ps ∈ support adversary, ps.length ≤ k) :
    QueryCostAtMost (A.batchRun adversary) permutationCallCost
      (Q + k * (fsVerifierCalls n * 2 ^ 30)) :=
  Common.QueryCostAtMost.bind_of_support hA fun ps hps ↦
    (Common.mapM_cost _ _ (fun z ↦ Common.isWeightBound_map _
      (A.queryCostAtMost_verifier hσ hres z.1 z.2)) ps).mono
      (Nat.mul_le_mul_right _ (hk ps hps))

/-- **The batch bound at the adversary's own calls and the number of pairs**: for an adversary of
`Q` calls of its own and at most `k` pairs, the bound at `Q + k · fsVerifierCalls n · 2^30`. -/
theorem BatchKnowledgeSound.le_of_pairs {W : A.Statement → Type}
    {Relation : (x : A.Statement) → W x → Prop} {extractor : StraightLineExtractor A.Statement W}
    {bound : ℕ → ENNReal} (h : A.BatchKnowledgeSound Relation extractor bound)
    (hσ : A.seeding.Valid) {height n bits : ℕ} (hres : ∀ x, Resources (A.program x) height n bits)
    (adversary : OracleComp RandomPermutationOracles (List (A.Statement × Proof))) {Q k : ℕ}
    (hA : QueryCostAtMost adversary permutationCallCost Q)
    (hk : ∀ ps ∈ support adversary, ps.length ≤ k) :
    Pr{let os ← A.batchKnowledgeExperiment adversary}[
        ∃ o ∈ os, o.accepted ∧ ¬ ∃ w, extractor o.statement o.transcript o.proof = some w ∧
          Relation o.statement w] ≤
      bound (Q + k * (fsVerifierCalls n * 2 ^ 30)) :=
  h adversary _ (A.queryCostAtMost_batchRun hσ hres hA hk)

end Argument

/-! ## The instances -/

/-- **The BCS transformation is batch knowledge sound**: `BcsBatchKnowledgeSound`. -/
theorem bcsBatchKnowledgeSound_holds : BcsBatchKnowledgeSound := by
  intro X W I σ K ε εmax δ E height n hσ hKS hε hK hres
  exact (I.argument σ).batchKnowledgeSound_of_knowledgeSound
    (bcsKnowledgeSound_holds I σ K ε εmax δ E height n hσ hKS hε hK hres)

/-- **The SNARK's argument is batch knowledge sound**: `SnarkArgumentBatchKnowledgeSound`. -/
theorem snarkArgumentBatchKnowledgeSound_holds : SnarkArgumentBatchKnowledgeSound := by
  intro S C dec D cut extract ε δ height n hC hε hS hro hσ hres hprog hfq hext
  exact (S.argument C).batchKnowledgeSound_of_knowledgeSound
    (snarkArgumentKnowledgeSound_holds S C dec cut extract ε δ height n hC hε hS hro hσ hres hprog hfq hext)

end

end Snark
