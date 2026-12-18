module

public import Common.Indiff2.Bound
public import Common.Defs

/-!
# Keccak

In parts:

* Transfer in the two-oracle model: a hash `H` and direct permutation calls `F`
* Keccak-256 in the random-permutation model
-/

@[expose] public section

/-!
## Transfer in the two-oracle model: a hash `H` and direct permutation calls `F`

A protocol such as leanVM calls the permutation `π` in two ways: through the sponge hash (`H`),
and directly, in a Fiat-Shamir duplex (`F`). Its random-oracle-model (ROM) proofs use two
independent oracles: a random oracle `H` and a random function `F` on states, both queried by the
honest parties and by the adversary. In the random-permutation model (RPM) `H` is the sponge over
`π`, `F` is `π`, and the adversary queries `π` and `π⁻¹`.

* `transfer2`: for a game made of an honest part using `H` (`pre`), an adversary `A` using `H`,
  `π`, `π⁻¹` (in the RPM), and an honest part using `H` and `F` (`post`) whose direct calls follow
  the duplex discipline (`Duplex`), the RPM game (`realGame2`) and the ROM game against the ROM
  adversary `advS2 A` (`A` with its permutation queries answered by the simulator `simulator2`,
  which queries `H` and `F`) give every event probabilities within `indiffBound2`.
* `pathsOf_ideal2`: the hash queries the simulator makes for the adversary are `pathsOf` of the
  adversary's permutation transcript, so an extractor reading the ROM adversary's `H` queries runs
  in the RPM on the adversary's own hash queries and `pathsOf` of its permutation transcript.

The duplex discipline: every direct call `F x` absorbs a non-final block (`NF`, a block that no
padding ends with) into the initial state of the sponge or into the answer of an earlier direct
call, keeping the capacity. leanVM's duplex (`crates/verifier/src/transcript.rs`) does: its
initial state is the zero state with lanes `0..8` set, and each duplexing adds (XORs) at most
sixteen lanes into lanes `0..16` of the previous answer, so the absorbed block is zero in lane 16,
the lane of the padding's last byte `0x80`.
-/


open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Common

/-- The two-oracle bound: the sponge's indifferentiability bound plus `q² / |C|` for the direct
calls. -/
noncomputable def indiffBound2 (nS nC q : ℕ) : ℝ≥0∞ :=
  indiffBound nS nC q + q * (q / (nC : ℝ≥0∞))

theorem add_chain_le {a i b f ε δ : ℝ≥0∞} (h1 : a ≤ i + ε) (h2 : i ≤ b + f) (h3 : f ≤ δ) :
    a ≤ b + (ε + δ) :=
  calc a ≤ i + ε := h1
    _ ≤ (b + δ) + ε := add_le_add (h2.trans (add_le_add le_rfl h3)) le_rfl
    _ = b + (ε + δ) := by ring

theorem add_chain_le' {a i b f ε δ : ℝ≥0∞} (h1 : i ≤ a + ε) (h2 : b ≤ i + f) (h3 : f ≤ δ) :
    b ≤ a + (ε + δ) :=
  calc b ≤ i + f := h2
    _ ≤ (a + ε) + δ := add_le_add h1 h3
    _ = a + (ε + δ) := by ring

section Setting

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [SampleableType Dg] [SampleableType E] [SampleableType C]
  (P : Padding Msg (Dg × E)) (iv : SpState Dg E C)

/-! ## Games -/

/-- A ROM computation with `H` only as a two-oracle ROM computation. -/
def hInF : QueryImpl (unifSpec + roSpec Msg Dg)
    (OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)))
  | .inl n => liftM ((unifSpec + hfSpec Msg Dg (SpState Dg E C)).query (.inl n))
  | .inr m => liftM ((unifSpec + hfSpec Msg Dg (SpState Dg E C)).query (.inr (.inl m)))

/-- The two-oracle ROM run: `H` and `F` independent random oracles. -/
noncomputable def romRun2 {α : Type}
    (X : OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) α) :
    ProbComp α :=
  (simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl X).run' ∅

/-- **The duplex discipline** of an honest computation: along every run, every direct call
`F x` is admissible after the answers of the earlier direct calls (`hist`, newest first). -/
def Duplex (NF : (Dg × E) → Prop) {α : Type} :
    OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) α → List (SpState Dg E C) → Prop
  | .pure _, _ => True
  | .liftBind (.inr (.inr x)) k, hist =>
      Admissible iv NF hist x ∧ ∀ y, Duplex NF (k y) (y :: hist)
  | .liftBind _ k, hist => ∀ u, Duplex NF (k u) hist

/-! ## The shadow world of a game is the ROM game -/

theorem run_shadow_hEmbed2 {α : Type} (X : OracleComp (unifSpec + roSpec Msg Dg) α)
    (σ : SimState Dg E C) :
    (simulateQ (shadowImpl P) (simulateQ (hEmbed2 (E := E) (C := C)) X)).run σ =
      (·, σ) <$> simulateQ (hInF (E := E) (C := C)) X := by
  induction X using OracleComp.inductionOn generalizing σ with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run_bind, simulateQ_query_bind]
    rcases t with n | m
    · simp only [hEmbed2, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, shadowImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, ih, hInF]
      simp [map_eq_bind_pure_comp]
      rfl
    · simp only [hEmbed2, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, shadowImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind, ih, hInF]
      simp [map_eq_bind_pure_comp]
      rfl

theorem shadow_comp_advEmbed :
    (shadowImpl (Msg := Msg) P) ∘ₛ (advEmbed (Msg := Msg) (Dg := Dg) (E := E) (C := C)) =
      advImpl2 P := by
  funext t
  rcases t with n | m | q <;> simp [advEmbed, shadowImpl, advImpl2]

theorem run'_shadow_hfEmbed {α : Type}
    (X : OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) α) (σ : SimState Dg E C) :
    (simulateQ (shadowImpl P) (simulateQ (hfEmbed (Msg := Msg)) X)).run' σ = X := by
  induction X using OracleComp.inductionOn generalizing σ with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_query_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind]
    rcases t with n | m | x
    · simp only [hfEmbed, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, shadowImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
        map_bind]
      simp only [← StateT.run'_eq, ih]
      rfl
    · simp only [hfEmbed, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, shadowImpl, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
        map_bind]
      simp only [← StateT.run'_eq, ih]
      rfl
    · simp only [hfEmbed, OracleQuery.input_query, OracleQuery.cont_query, map_bind]
      simp only [← StateT.run'_eq, ih]
      rfl

/-- **The shadow world of a two-oracle game is the ROM game against the simulated adversary.** -/
theorem shadow_rpmGame2 {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) δ) :
    (simulateQ (shadowImpl P) (rpmGame2 pre A post)).run' (SimState.init iv) =
      simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
        advS2 P iv (A x) >>= fun a ↦ post x a := by
  simp only [rpmGame2, advS2, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_shadow_hEmbed2, bind_map_left, map_bind]
  refine bind_congr fun x ↦ ?_
  rw [← QueryImpl.simulateQ_compose, shadow_comp_advEmbed]
  refine bind_congr fun z ↦ ?_
  rw [← StateT.run'_eq, run'_shadow_hfEmbed]

variable [XorCancel Dg] [XorCancel E] [Fintype Dg] [Fintype E] [Fintype C] [P.Lawful]

/-! ## The duplex discipline of a game -/

theorem duplexOK_bind_hEmbed2 (NF : (Dg × E) → Prop) {α δ : Type}
    (X : OracleComp (unifSpec + roSpec Msg Dg) α)
    (f : α → OracleComp (dSpec2 Msg Dg (SpState Dg E C)) δ) (hist : List (SpState Dg E C))
    (hf : ∀ a, DuplexOK iv NF (f a) hist) :
    DuplexOK iv NF (simulateQ (hEmbed2 (E := E) (C := C)) X >>= f) hist := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih =>
    rw [simulateQ_query_bind, bind_assoc]
    rcases t with n | m
    · exact (duplexOK_query_bind_other iv NF (.inl n) (by simp) _ hist).mpr ih
    · exact (duplexOK_query_bind_other iv NF (.inr (.inl m)) (by simp) _ hist).mpr ih

theorem duplexOK_bind_advEmbed (NF : (Dg × E) → Prop) {α δ : Type}
    (X : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    (f : α → OracleComp (dSpec2 Msg Dg (SpState Dg E C)) δ) (hist : List (SpState Dg E C))
    (hf : ∀ a, DuplexOK iv NF (f a) hist) :
    DuplexOK iv NF (simulateQ (advEmbed (Msg := Msg)) X >>= f) hist := by
  induction X using OracleComp.inductionOn with
  | pure a => simpa using hf a
  | query_bind t k ih =>
    rw [simulateQ_query_bind, bind_assoc]
    rcases t with n | m | q
    · exact (duplexOK_query_bind_other iv NF (.inl n) (by simp) _ hist).mpr ih
    · exact (duplexOK_query_bind_other iv NF (.inr (.inl m)) (by simp) _ hist).mpr ih
    · exact (duplexOK_query_bind_other iv NF (.inr (.inr (.inl q))) (by simp) _ hist).mpr ih

theorem duplexOK_hfEmbed (NF : (Dg × E) → Prop) {α : Type}
    (X : OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) α)
    (hist : List (SpState Dg E C)) (hX : Duplex iv NF X hist) :
    DuplexOK iv NF (simulateQ (hfEmbed (Msg := Msg)) X) hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [simulateQ_query_bind]
    rcases t with n | m | x
    · exact (duplexOK_query_bind_other iv NF (.inl n) (by simp) _ hist).mpr
        fun u ↦ ih u hist (hX u)
    · exact (duplexOK_query_bind_other iv NF (.inr (.inl m)) (by simp) _ hist).mpr
        fun u ↦ ih u hist (hX u)
    · exact (duplexOK_query_bind_F iv NF x _ hist).mpr ⟨hX.1, fun y ↦ ih y (y :: hist) (hX.2 y)⟩

theorem duplexOK_rpmGame2 (NF : (Dg × E) → Prop) {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) δ)
    (hpost : ∀ x a, Duplex iv NF (post x a) []) :
    DuplexOK iv NF (rpmGame2 pre A post) [] :=
  duplexOK_bind_hEmbed2 iv NF pre _ [] fun x ↦
    duplexOK_bind_advEmbed iv NF (A x) _ [] fun a ↦ duplexOK_hfEmbed iv NF _ [] (hpost x a)

/-! ## Transfer -/

/-- **Transfer in the two-oracle model.** For a game made of an honest part with `H` (`pre`), an
RPM adversary `A` with `H`, `π`, `π⁻¹`, and an honest part with `H` and direct calls `F`
(`post`) following the duplex discipline for a block predicate `NF` that no padding ends with,
of total cost at most `q` (`queryCost2`: a hash call costs its padded length in blocks, a
permutation query or direct call one), every event has probabilities in the RPM (`realGame2`:
`H` the sponge over `π`, `F = π`) and in the two-oracle ROM against the ROM adversary
`advS2 P iv A` within `indiffBound2 |S| |C| q`. -/
theorem transfer2 (NF : (Dg × E) → Prop) [DecidablePred NF]
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B) {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) δ)
    (hpost : ∀ x a, Duplex iv NF (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post) (queryCost2 (Dg := Dg) P) q) (p : δ → Prop) :
    Pr{let a ← realGame2 P iv (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
          advS2 P iv (A x) >>= fun a ↦ post x a)}[p a] +
          indiffBound2 (Fintype.card (SpState Dg E C)) (Fintype.card C) q ∧
      Pr{let a ← romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
          advS2 P iv (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 P iv (rpmGame2 pre A post)}[p a] +
          indiffBound2 (Fintype.card (SpState Dg E C)) (Fintype.card C) q := by
  set G := rpmGame2 pre A post
  obtain ⟨h1, h1'⟩ := indifferentiability P iv (simulateQ (toOne (E := E) (C := C)) G) q
    (isWeightBound_toOne P G q hq) p
  have h2 := (ideal1_evalDistEq_ideal1F P iv G).prEvent_eq p
  obtain ⟨h3, h3'⟩ := ideal1F_le_shadow P iv NF G p
  have h4 := prEvent_disagree_le P iv NF hNF G (duplexOK_rpmGame2 iv NF pre A post hpost) q hq
  have h5 : (simulateQ (foldRO (shadowImpl P)) G).run' (SimState.init iv, ∅) =
      romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
        advS2 P iv (A x) >>= fun a ↦ post x a) := by
    rw [← run'_simulateQ_foldRO, shadow_rpmGame2]
    rfl
  rw [h5] at h3 h3'
  rw [h2] at h3 h3'
  exact ⟨add_chain_le h1 h3 h4, add_chain_le' h1' h3' h4⟩

/-! ## Hash queries from permutation transcripts -/

omit [XorCancel Dg] [XorCancel E] [Fintype Dg] [Fintype E] [Fintype C] [P.Lawful] in
/-- A step of the two-oracle simulator moves its state by the replayed bookkeeping. -/
theorem simulator2_step_replay (q : PermutationQuery (SpState Dg E C)) (σ : SimState Dg E C) {z}
    (hz : z ∈ support ((simulator2 (Msg := Msg) P q).run σ)) : z.2 = replayStep σ (q, z.1) := by
  cases q with
  | forward x =>
    simp only [simulator2, StateT.run_mk] at hz
    simp only [replayStep]
    split at hz
    · next y hy =>
      simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [hy]
    · next hy =>
      split at hz
      · next s β hch =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨y, -, rfl⟩ := hz
        simp [hy, hch]
      · next hch =>
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
        obtain ⟨y, -, rfl⟩ := hz
        simp [hy, hch]
  | inverse y =>
    simp only [simulator2, StateT.run_mk] at hz
    simp only [replayStep]
    split at hz
    · next x hx =>
      simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz; simp [hx]
    · next hx =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨x, -, rfl⟩ := hz
      simp [hx]

/-- The two-oracle ROM adversary with its permutation transcript logged, oldest first. -/
noncomputable def advImplLog2 : QueryImpl (dSpec Msg Dg (SpState Dg E C))
    (StateT (SimState Dg E C × List (PermutationQuery (SpState Dg E C) × SpState Dg E C))
      (OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)))) :=
  logImpl (simulator2 P) (advImpl2 P)

omit [P.Lawful] in
/-- **The simulator's state is the replay of the transcript**, in the two-oracle model. -/
theorem simulator2_state_eq_replay {α : Type} (A : OracleComp (dSpec Msg Dg (SpState Dg E C)) α)
    {z} (hz : z ∈ support ((simulateQ (advImplLog2 P) A).run (SimState.init iv, []))) :
    z.2.1 = replay iv z.2.2 :=
  logImpl_state_eq_replay iv (simulator2 P) (advImpl2 P) (simulator2_step_replay P)
    (fun _ σ _ hz ↦ snd_eq_of_mem_support_liftM _ σ hz)
    (fun _ σ _ hz ↦ snd_eq_of_mem_support_liftM _ σ hz) A hz

/-- The digests of the two-oracle simulator's rooted paths are cached `H` answers, and stay. -/
theorem simulator2_good (q : PermutationQuery (SpState Dg E C)) (σ : SimState Dg E C)
    (c : HCache Msg Dg (SpState Dg E C)) (hs : ∀ md ∈ simPaths P σ, c (.inl md.1) = some md.2)
    (w : (SpState Dg E C × SimState Dg E C) × HCache Msg Dg (SpState Dg E C))
    (hw : w ∈ support ((simulateQ (hfSpec Msg Dg (SpState Dg E C)).romImpl
      ((simulator2 P q).run σ)).run c)) :
    ∀ md ∈ simPaths P w.1.2, w.2 (.inl md.1) = some md.2 := by
  have hold : ∀ md ∈ simPaths P σ, w.2 (.inl md.1) = some md.2 := fun md hmd ↦
    le_of_mem_support_run _ c hw (hs md hmd)
  cases q with
  | inverse y =>
    rw [simulator2_step_replay P _ _ (fst_mem_support_of_mem_support_rom hw)]
    simp only [replayStep]
    split
    · exact hold
    · exact hold
  | forward x =>
    simp only [simulator2, StateT.run_mk] at hw
    split at hw
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact hold
    · split at hw
      · next s β _ =>
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨⟨y, c₁⟩, hy, rfl⟩ := hw
        intro md hmd
        simp only [simPaths, List.mem_filterMap, List.mem_cons] at hmd
        obtain ⟨p, hp | hp, hpm⟩ := hmd
        · subst hp
          obtain ⟨m', hm', rfl⟩ := Option.map_eq_some_iff.mp hpm
          rw [rootedAnswer2_run_some P hm'] at hy
          simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
            support_uniformSample, Set.mem_univ, true_and] at hy
          obtain ⟨⟨d, c₂⟩, hd, ec, hec⟩ := hy
          simp only [Prod.mk.injEq] at hec
          obtain ⟨rfl, rfl⟩ := hec
          exact (roStep_support _ _ hd).2.1
        · exact hold md (List.mem_filterMap.mpr ⟨p, hp, hpm⟩)
      · simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
          fQuery_run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
        obtain ⟨w₁, -, rfl⟩ := hw
        exact hold

/-- **The hash queries of the adversary's transcript, in the two-oracle ROM**: on every reachable
state of the logged two-oracle ROM adversary, every pair `(m, d)` of `pathsOf` of the
adversary's permutation transcript is the random oracle's cached answer `H m = d`. These are
exactly the `H` queries the simulator made for the adversary (`rootedAnswer2`). -/
theorem pathsOf_ideal2 {α : Type} (A : OracleComp (dSpec Msg Dg (SpState Dg E C)) α) {z}
    (hz : z ∈ support ((simulateQ (foldRO (advImplLog2 P)) A).run
      (((SimState.init iv : SimState Dg E C), []), ∅))) :
    ∀ md ∈ pathsOf P iv z.2.1.2, z.2.2 (.inl md.1) = some md.2 := by
  obtain ⟨hrep, hgood⟩ := logImpl_reachable iv (simulator2 P) (advImpl2 P)
    (fun σ c ↦ ∀ md ∈ simPaths P σ, c (.inl md.1) = some md.2) (simulator2_step_replay P)
    (fun _ σ _ hz ↦ snd_eq_of_mem_support_liftM _ σ hz)
    (fun _ σ _ hz ↦ snd_eq_of_mem_support_liftM _ σ hz)
    (fun _ _ _ h hle md hmd ↦ hle (h md hmd)) (simulator2_good P) (by
      simp only [simPaths, SimState.init, List.filterMap_cons, List.filterMap_nil]
      rcases h : P.unpad [] with _ | a
      · simp
      · exact absurd ((P.unpad_eq_some_iff _ _).mp h) (P.pad_ne_nil a)) A hz
  intro md hmd
  rw [pathsOf, ← hrep] at hmd
  exact hgood md hmd

end Setting

end Common
end

@[expose] public section

/-!
## Keccak-256 in the random-permutation model

The abstract results instantiated at Keccak-256 (`Common.Sponge`): states of 200 bytes, a
capacity of 64 bytes (`|C| = 2^512`), the Keccak padding and the all-zero initial state. A
distinguisher making at most `q` calls to Keccak-f[1600] in all (its own forward and inverse
calls, and the sponge's, one per 136-byte block of every padded message it hashes) tells
Keccak-256 over a random permutation from a random oracle with the simulator with advantage at
most `q² / 2^509` (`keccak_indiffBound_le`).

With direct permutation calls in a duplex (leanVM's Fiat-Shamir transcript), the non-final
blocks are those whose last byte (byte 135, the top byte of lane 16) has its top bit clear
(`keccakNF`): the padding's last byte is `0x80` or `0x81` (`not_keccakNF_of_pad`), while a
duplexing that changes only lanes `0..16` and keeps lanes `16..25` absorbs a block whose lane 16
is zero (`keccakNF_blockTo`). The two-oracle transfer then costs `q² / 2^508`
(`keccak256_transfer2`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

/-- There are 256 bytes. -/
theorem card_uInt8 : Fintype.card UInt8 = 256 := by
  rw [← FinEnum.card_eq_fintypeCard]; rfl

/-- There are `256 ^ n` byte vectors of length `n`. -/
theorem card_vector_uInt8 (n : ℕ) : Fintype.card (Vector UInt8 n) = 256 ^ n := by
  rw [instFintypeVector, Fintype.ofEquiv_card, Fintype.card_fun, card_uInt8, Fintype.card_fin]

/-- The Keccak capacity has `2^512` values. -/
theorem card_kCap : Fintype.card KCap = 2 ^ 512 := by
  rw [card_vector_uInt8, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]

/-- The Keccak state has `2^1600` values. -/
theorem card_kState : Fintype.card KState = 2 ^ 1600 := by
  simp only [KState, SpState, Fintype.card_prod, DigestBytes, KRest, KCap, card_vector_uInt8]
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    ← pow_add]

/-- **The bound for a state of 1600 bits and a capacity of 512 bits**:
`q² / 2^1600 + (q (2q + 1) + q (q + 1)) / 2^512 ≤ q² / 2^509`. -/
theorem indiffBound_le_pow509 {nS nC : ℕ} (hS : nS = 2 ^ 1600) (hC : nC = 2 ^ 512) (q : ℕ) :
    indiffBound nS nC q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  rw [indiffBound, hS, hC]
  have hq : q ≤ q ^ 2 := by nlinarith
  have hN : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 509 * 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← pow_add]
  have hNS : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 1600 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num)
  calc (q : ℝ≥0∞) * (q / ((2 ^ 1600 : ℕ) : ℝ≥0∞)) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞)
      ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        rw [mul_div_assoc', ← Nat.cast_mul, ← pow_two]
        exact ENNReal.div_le_div_left hNS _
    _ = ((q ^ 2 + (q * (2 * q + 1) + q * (q + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add (q ^ 2), ENNReal.add_div]
    _ ≤ ((8 * q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        nlinarith
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
        rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 509 : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- **The Keccak-256 bound**: `indiffBound ≤ q² / 2^509`. -/
theorem keccak_indiffBound_le (q : ℕ) :
    indiffBound (Fintype.card KState) (Fintype.card KCap) q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
  indiffBound_le_pow509 card_kState card_kCap q

/-! ## The two-oracle model -/

/-- A **non-final** Keccak block: its last byte (byte 135 of the state) has its top bit clear. -/
def keccakNF (B : KBlock) : Prop := B.2[103] < 0x80

instance : DecidablePred keccakNF := fun B ↦ by unfold keccakNF; infer_instance

/-- The last block of a message padded with a suffix byte whose top bit is clear is final: its
last byte is `0x80` or the suffix byte with its top bit set. -/
theorem not_keccakNF_of_padBytesWith {suffix : UInt8} (hs : ¬ (suffix ^^^ 0x80 < 0x80))
    (m : List UInt8) (β : List KBlock) (B : KBlock)
    (h : toBlocks (padBytesWith suffix m) = β ++ [B]) : ¬ keccakNF B := by
  have hb : blocksToBytes (toBlocks (padBytesWith suffix m)) = padBytesWith suffix m :=
    blocksToBytes_toBlocks _ (by rw [padBytesWith_length]; omega)
  have h1 : (padBytesWith suffix m).getLast? = some B.2[103] := by
    rw [← hb, h]
    simp [blocksToBytes, KBlock.toBytes, List.getLast?_eq_getElem?]
  obtain ⟨l, b, hl, hb'⟩ :
      ∃ l b, padBytesWith suffix m = l ++ [b] ∧ (b = suffix ^^^ 0x80 ∨ b = 0x80) := by
    unfold padBytesWith
    split_ifs
    · exact ⟨m, _, rfl, Or.inl rfl⟩
    · exact ⟨m ++ [suffix] ++ List.replicate (134 - m.length % 136) 0, 0x80, rfl, Or.inr rfl⟩
  rw [hl, List.getLast?_concat, Option.some_inj] at h1
  unfold keccakNF
  rw [← h1]
  rcases hb' with rfl | rfl
  · exact hs
  · decide

/-- The last block of a padded message is final: its last byte is `0x80` or `0x81`. -/
theorem not_keccakNF_of_pad (m : List UInt8) (β : List KBlock) (B : KBlock)
    (h : keccakPadding.pad m = β ++ [B]) : ¬ keccakNF B :=
  not_keccakNF_of_padBytesWith (suffix := 0x01) (by decide) m β B h

/-- A duplexing that keeps byte 135 and the capacity absorbs a non-final block. -/
theorem keccakNF_blockTo (y x : KState) (h : x.1.2[103] = y.1.2[103]) :
    keccakNF (blockTo y x) := by
  simp only [keccakNF, blockTo, rxor]
  change (Vector.zipWith (· ^^^ ·) y.1.2 x.1.2)[103] < 0x80
  rw [Vector.getElem_zipWith, h, UInt8.xor_self]
  decide

/-- **The two-oracle bound for a state of 1600 bits and a capacity of 512 bits**:
`indiffBound2 ≤ q² / 2^508`. -/
theorem indiffBound2_le_pow508 {nS nC : ℕ} (hS : nS = 2 ^ 1600) (hC : nC = 2 ^ 512) (q : ℕ) :
    indiffBound2 nS nC q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  rw [indiffBound2]
  have h2 : (q : ℝ≥0∞) * (q / (nC : ℝ≥0∞)) ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
    rw [hC, mul_div_assoc', ← pow_two, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) _
  calc _ ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
        add_le_add (indiffBound_le_pow509 hS hC q) h2
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
        rw [← ENNReal.add_div, ← two_mul, show (2 : ℝ≥0∞) ^ 509 = 2 * 2 ^ 508 by
          rw [← pow_succ']]
        exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

/-- **The two-oracle Keccak-256 bound**: `indiffBound2 ≤ q² / 2^508`. -/
theorem keccak_indiffBound2_le (q : ℕ) :
    indiffBound2 (Fintype.card KState) (Fintype.card KCap) q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 508 :=
  indiffBound2_le_pow508 card_kState card_kCap q

section Transfer

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- **The two-oracle ROM-to-RPM transfer for a sponge of 1600 bits with a capacity of 512**
(`transfer2` with its bound evaluated): for a lawful padding `P` whose last blocks are not `NF`, a
game with an honest part hashing through `H`, an adversary with `H`, `π` and `π⁻¹`, and an honest
part hashing through `H` and calling `F = π` in a duplex (`Duplex iv NF`), of cost `q` in all, has
every event's probabilities in the RPM and in the two-oracle ROM against `advS2 P iv A` within
`q² / 2^508`. -/
theorem transfer2_pow508 (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)
    (NF : (Dg × E) → Prop) [DecidablePred NF]
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B)
    (hS : Fintype.card (SpState Dg E C) = 2 ^ 1600) (hC : Fintype.card C = 2 ^ 512)
    {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) δ)
    (hpost : ∀ x a, Duplex iv NF (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post) (queryCost2 (Dg := Dg) P) q) (p : δ → Prop) :
    Pr{let a ← realGame2 P iv (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
          advS2 P iv (A x) >>= fun a ↦ post x a)}[p a] + (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let a ← romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
          advS2 P iv (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 P iv (rpmGame2 pre A post)}[p a] + (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  obtain ⟨h1, h2⟩ := transfer2 P iv NF hNF pre A post hpost q hq p
  exact ⟨h1.trans (by gcongr; exact indiffBound2_le_pow508 hS hC q),
    h2.trans (by gcongr; exact indiffBound2_le_pow508 hS hC q)⟩

end Transfer

/-- **The two-oracle ROM-to-RPM transfer for Keccak-256**: for a game with an honest part
hashing through `H`, an adversary with `H`, `π` and `π⁻¹`, and an honest part hashing through
`H` and calling `F = π` in a duplex (`Duplex keccakNF`, e.g. by `keccakNF_blockTo`), of cost `q`
in all, every event has probabilities in the RPM and in the two-oracle ROM against
`advS2 keccakPadding KState.zero A` within `q² / 2^508`. -/
theorem keccak256_transfer2 {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec (List UInt8) DigestBytes) β)
    (A : β → OracleComp (dSpec (List UInt8) DigestBytes KState) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec (List UInt8) DigestBytes KState) δ)
    (hpost : ∀ x a, Duplex KState.zero keccakNF (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post) (queryCost2 (Dg := DigestBytes) keccakPadding) q)
    (p : δ → Prop) :
    Pr{let a ← realGame2 keccakPadding KState.zero (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 keccakPadding KState.zero (A x) >>= fun a ↦ post x a)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 keccakPadding KState.zero (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 keccakPadding KState.zero (rpmGame2 pre A post)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 :=
  transfer2_pow508 keccakPadding KState.zero keccakNF not_keccakNF_of_pad card_kState card_kCap
    pre A post hpost q hq p

end Common
end
