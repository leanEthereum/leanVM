module

public import LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor
public import LeanVM.Protocol.EndToEnd.Sound.SkelTargets
public import LeanVM.Protocol.EndToEnd.Sound.RoundBad
public import LeanVM.Protocol.EndToEnd.Sound.Statements
public import LeanVM.Protocol.Whir.Params.Slack
import LeanVM.Protocol.Compile.Rom.Encoding
import LeanVM.Protocol.Compile.Rom.Extract

/-!
# A lifted round is rarely bad

The extractor lifts the rounds its replay over the adversary's log `ℓ₀` does not know
(`NoBadOK`): those past its stuck point where `ℓ₀` gives the seed, every round where it does not
(`extractorReplay`, `blindReplay`). A lifted round `g` is bad at its challenge only if the
challenge, drawn past `ℓ₀`, lies among the round's bad challenges, at most its list
(`card_roundBadA_le`). That set is fixed by `ℓ₀`, `π` and the rounds before `g` when the
challenge's permutation is first queried, so each round is a target (`NBData.target`) of
`prEvent_logged2_grindTargetsOn_le`, and the error is at most `liftError`
(`prEvent_logged2_noBadOK_le`).

* `nbData`: what `ℓ₀` and `π` fix: the extractor's replay, its trace (the true one in shape and
  final polynomial), the ladder; the start state is read on the log the targets are read on
  (`startOn`).
* `hitPast_of_not_noBad`: without failure, where the true trace has a bad lifted round, a
  permutation entry past `ℓ₀` hits a target. Where `ℓ₀` gives the seed, the replay over `ℓ₀`
  stops at an input missing from it, at or before the round's challenge (`replayUpToS_spec`);
  where it does not, the seed's answer is past `ℓ₀` (`seed_fresh`), and so is every challenge's
  permutation after it (`hitPast_of_skTarget`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Rom
open OracleComp OracleSpec Finset
open scoped ENNReal

@[expose] public section

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ## Steps of a replay -/

section Steps

variable {F : KeccakState → Option KeccakState}

/-- A replay's prefix replays to its history's prefix. -/
theorem skelReplay_take_of {sk : List Op} {cs : List E} {s : VerifierProgramState} {h : List Ev}
    {s' : VerifierProgramState} (hr : skelReplay F sk cs s = some (h, s')) {m : ℕ}
    (hm : m ≤ sk.length) : ∃ s₁, skelReplay F (sk.take m) cs s = some (h.take m, s₁) := by
  have happ := skelReplay_append F (sk.take m) (sk.drop m) cs s
  rw [List.take_append_drop, hr] at happ
  rcases h1 : skelReplay F (sk.take m) cs s with _ | ⟨h₁, s₁⟩
  · rw [h1] at happ
    cases happ
  · rw [h1, Option.bind_some] at happ
    obtain ⟨r', -, he⟩ := Option.map_eq_some_iff.mp happ.symm
    simp only [Prod.mk.injEq] at he
    have hl := length_skelReplay F _ _ _ h1
    rw [List.length_take, min_eq_left hm] at hl
    exact ⟨s₁, by rw [← he.1, List.take_left' hl]⟩

/-- The replay of one more operation. -/
theorem skelReplay_take_succ {sk : List Op} {cs : List E} {s : VerifierProgramState} {m : ℕ}
    {h₁ : List Ev} {s₁ : VerifierProgramState} (h1 : skelReplay F (sk.take m) cs s = some (h₁, s₁))
    {op : Op} (hop : sk[m]? = some op) :
    skelReplay F (sk.take (m + 1)) cs s =
      (opStep F op (ctxAfter cs h₁) s₁).map fun r ↦ (h₁ ++ [r.1], r.2) := by
  rw [List.take_add_one, hop, Option.toList_some, skelReplay_append, h1, Option.bind_some,
    skelReplay_cons]
  rcases opStep F op (ctxAfter cs h₁) s₁ with _ | r <;> rfl

/-- **A replay's step at index `m`**: from the state after the first `m` operations, the
operation there returns its event, the history's `m`-th. -/
theorem step_of_skelReplay {sk : List Op} {cs : List E} {s : VerifierProgramState} {h : List Ev}
    {s' : VerifierProgramState} (hr : skelReplay F sk cs s = some (h, s')) {m : ℕ} {op : Op}
    (hop : sk[m]? = some op) {h₁ : List Ev} {s₁ : VerifierProgramState}
    (h1 : skelReplay F (sk.take m) cs s = some (h₁, s₁)) :
    ∃ r, opStep F op (ctxAfter cs h₁) s₁ = some r ∧ h[m]? = some r.1 ∧
      skelReplay F (sk.take (m + 1)) cs s = some (h₁ ++ [r.1], r.2) := by
  have hm : m < sk.length := (List.getElem?_eq_some_iff.mp hop).1
  obtain ⟨s₂, h2⟩ := skelReplay_take_of hr (m := m + 1) (by omega)
  rw [skelReplay_take_succ h1 hop] at h2
  obtain ⟨r, hst, he⟩ := Option.map_eq_some_iff.mp h2
  simp only [Prod.mk.injEq] at he
  refine ⟨r, hst, ?_, by rw [skelReplay_take_succ h1 hop, hst, Option.map_some]⟩
  have hl := length_skelReplay F _ _ _ h1
  rw [List.length_take, min_eq_left hm.le] at hl
  have := congrArg (·[m]?) he.1
  simp only [List.getElem?_take, Nat.lt_succ_self, ↓reduceIte] at this
  rw [← this, List.getElem?_append_right (by omega), hl, Nat.sub_self]
  rfl

/-- **A read's step keeps no challenge waiting**: it needs none before, and its absorption keeps
it. -/
theorem opStep_read_ground {cs : List E} {s : VerifierProgramState}
    {r : Ev × VerifierProgramState} (hst : opStep F .read cs s = some r) :
    r.2.sponge.ground = none := by
  simp only [opStep] at hst
  split at hst
  · rename_i x rest hs hg
    obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hst
    show sp.ground = none
    unfold absorb at hsp
    by_cases hc : s.sponge.pending.length = rateScalars
    · simp only [hc, ↓reduceIte, duplex, bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq] at hsp
      obtain ⟨sp1, ⟨u, -, rfl⟩, rfl⟩ := hsp
      exact hg
    · simp only [hc, ↓reduceIte, bind, pure, Option.bind_some, Option.some.injEq] at hsp
      subst hsp
      exact hg
  · cases hst

/-- **A sample's step where no challenge waits**: a squeeze at `t`, answered by `u`. -/
theorem opStep_sample_fresh {cs : List E} {s : VerifierProgramState}
    (hg : s.sponge.ground = none) {r : Ev × VerifierProgramState}
    (hst : opStep F .sample cs s = some r) :
    ∃ t u, opChalIn F .sample s = some t ∧ F t = some u ∧ r.1 = .sample (challengeOf u) := by
  simp only [opStep, squeeze, hg, bind, duplex, Option.bind_eq_some_iff, pure,
    Option.map_eq_some_iff] at hst
  obtain ⟨c, ⟨sp, ⟨u, hu, hsp⟩, hc⟩, rfl⟩ := hst
  obtain rfl := Option.some.inj hsp
  obtain rfl := Option.some.inj hc
  exact ⟨duplexInput s.sponge, u, by simp [opChalIn, hg], hu, rfl⟩

/-- **An operation's inputs are among a longer prefix's.** -/
theorem opIn_subset_skelIn_take {sk : List Op} {cs : List E} {s : VerifierProgramState} {st m : ℕ}
    {h₀ : List Ev} {s₀ : VerifierProgramState} (h0 : skelReplay F (sk.take st) cs s = some (h₀, s₀))
    {op : Op} (hop : sk[st]? = some op) (hm : st < m) {x : KeccakState}
    (hx : x ∈ opIn F op (ctxAfter cs h₀) s₀) : x ∈ skelIn F (sk.take m) cs s := by
  have h0' : skelReplay F ((sk.take m).take st) cs s = some (h₀, s₀) := by
    rwa [List.take_take, min_eq_left hm.le]
  rw [skelIn_take_drop h0']
  refine List.mem_append_right _ ?_
  obtain ⟨hst, he⟩ := List.getElem?_eq_some_iff.mp hop
  have hd : (sk.take m).drop st = op :: (sk.take m).drop (st + 1) := by
    rw [List.drop_eq_getElem_cons (by simp; omega)]
    simp [he]
  rw [hd]
  simp only [skelIn]
  exact List.mem_append_left _ hx

/-- **Where a partial replay stops**: the stuck operation at the index of the events performed,
which the operations before it replay to. -/
theorem stuck_get {sk : List Op} {cs : List E} {s : VerifierProgramState} {op : Op}
    {rest : List Op} (hop : (skelReplayUpTo F sk cs s).2.1 = op :: rest) :
    sk[(skelReplayUpTo F sk cs s).1.length]? = some op ∧
      skelReplay F (sk.take (skelReplayUpTo F sk cs s).1.length) cs s =
        some ((skelReplayUpTo F sk cs s).1, (skelReplayUpTo F sk cs s).2.2) := by
  obtain ⟨hsplit, hdone⟩ := skelReplayUpTo_spec F sk cs s
  refine ⟨?_, hdone⟩
  have hl := length_skelReplay F _ _ _ hdone
  set n := (skelReplayUpTo F sk cs s).1.length with hn
  rw [hsplit, List.getElem?_append_right (by omega), ← hl, Nat.sub_self, hop]
  rfl

end Steps

/-! ## What the adversary's log fixes -/

/-- The start state of the seed a log's answers give, if they give it. -/
def startOn (bc : List K) (pd : Digest256) (π : Proof) (ℓ : Log 4) : Option VerifierProgramState :=
  ((leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ)).map (startState π)

/-- **The data the targets are read off**: the start state on a log, the extractor's replay, its
trace and the ladder. -/
structure NBData where
  start : Log 4 → Option VerifierProgramState
  u : UpTo
  t : WhirTrace
  config : List Whir.Level

/-- **What `ℓ₀` and `π` fix**: the extractor's replay over `ℓ₀`'s answers (blind where they do
not give the seed), its trace, the ladder of its sizes; the start state is read on the log the
targets are read on. -/
def nbData (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log 4) : Option NBData :=
  (extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀)).bind fun u ↦
  (decBody u.sizes.1 u.sizes.2 u.body).bind fun t ↦
  (Whir.ladder u.sizes.1.stackLog u.sizes.2).map fun config ↦ ⟨startOn bc pd π, u, t, config⟩

namespace NBData

variable (d : NBData)

/-- The cut verifier's skeleton. -/
def sk : List Op := skSizes ++ skBody d.u.sizes.1 d.u.sizes.2

/-- Where the levels' skeleton starts in it. -/
def off : ℕ := skSizes.length + (skBodyHead d.u.sizes.1 d.u.sizes.2).length

/-- Where the rounds start in the levels' skeleton. -/
def starts : List ℕ := roundStarts d.u.sizes.1.stackLog 0 0 d.config

/-- The levels' codes. -/
def codes : ℕ → LevelCode := codesOf d.u.sizes.1.stackLog d.u.sizes.2

/-- The rounds the extractor knows. -/
def kn : ℕ := d.u.knownRounds

/-- The challenges of the rounds before round `g`, read off a history. -/
def rounds (h : List Ev) (g : ℕ) : List E :=
  (d.starts.take g).map fun q ↦ (decRound (h.drop (d.off + q))).getD 0

variable (D : ExactDecoder) (cs : List (ℕ × ℕ × Word))

open Classical in
/-- **Round `g`'s bad challenges**, the rounds before it read off a history. -/
noncomputable def badA (g : ℕ) (h : List Ev) : Finset E :=
  univ.filter fun α ↦ RoundBad D d.codes cs d.t 0 g (d.rounds h g) α

/-- **The targets**: round `g`'s challenge, from the first unknown round on, on the replay from the
start state the log gives. -/
noncomputable def target (ℓ : Log 4) (g : ℕ) : Option GrindTarget :=
  if d.kn ≤ g then d.starts[g]?.bind fun q ↦ (d.start ℓ).bind fun s0 ↦
    skTarget (lookF ℓ) d.sk [] s0 (d.off + q + 2) (d.badA D cs g) else none

/-- Round `g`'s list bound. -/
def cap (g : ℕ) : ℕ := roundCap (fun i _ ↦ (d.codes i).listMax) d.t 0 g

/-- **The targets' weights**: `2^-192` a tuple of the round's list. -/
noncomputable def weight (g : ℕ) : ℝ≥0∞ :=
  if d.kn ≤ g then (d.cap g : ℝ≥0∞) * 2⁻¹ ^ 192 else 0

end NBData

/-- The words of the extractor's replay's roots. -/
noncomputable def wordsOf (ℓ₀ : Log 4) (u : UpTo) : List (ℕ × ℕ × Word) :=
  rootWords (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u

/-! ## The shape of the data -/

theorem admissible_of_ladder {μ R : ℕ} {config : List Whir.Level}
    (h : Whir.ladder μ R = some config) : Whir.Admissible μ R := by
  unfold Whir.ladder at h
  split_ifs at h with hadm
  · exact hadm

/-- **The trace's shape** from its levels' decoding. -/
theorem decLevels_shape (logN : ℕ) {codes : ℕ → LevelCode} {ε : ℝ≥0∞} :
    ∀ (index A : ℕ) (levels : List Whir.Level) {h : List Ev} {tr : WhirTrace},
      decLevels logN index A levels h = some tr → LadderOK codes ε index levels →
        TraceShape codes (index + levels.length) tr index
  | _, _, [], h, tr, hd, _ => by simp [decLevels] at hd
  | index, A, [level], h, tr, hd, hok => by
    simp only [decLevels] at hd
    obtain ⟨rounds, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨folded, -, rfl⟩ := Option.map_eq_some_iff.mp hd
    exact ⟨by simp, by rw [(decFolds_get hr).1, hok.1]⟩
  | index, A, level :: next :: rest, h, tr, hd, hok => by
    simp only [decLevels] at hd
    obtain ⟨rounds, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨tr', htr', rfl⟩ := Option.map_eq_some_iff.mp hd
    refine ⟨by rw [(decFolds_get hr).1, hok.1], ?_⟩
    have := decLevels_shape logN (index + 1) (A + level.fold) (next :: rest) htr' hok.2.2.2
    rwa [show index + 1 + (next :: rest).length = index + (level :: next :: rest).length by
      simp; omega] at this

theorem chainChecks_length : ∀ (κp : ℕ) (cs : List Cert) (cfg : List Whir.Level),
    chainChecks κp cs cfg = true → cs.length = cfg.length
  | _, [], _, h => by simp [chainChecks] at h
  | _, [_], [], h => by simp [chainChecks] at h
  | _, [_], [_], _ => rfl
  | _, [_], _ :: _ :: _, h => by simp [chainChecks] at h
  | _, _ :: _ :: _, [], h => by simp [chainChecks] at h
  | _, _ :: _ :: _, [_], h => by simp [chainChecks] at h
  | κp, c :: c' :: rest, cf :: cf' :: crest, h => by
    simp only [chainChecks, Bool.and_eq_true] at h
    simp [chainChecks_length _ (c' :: rest) (cf' :: crest) h.2]

/-- **The facts of the data**: the ladder is admissible, as long as the levels' certificates, the
trace has its shape, a start for every round. -/
theorem nbData_shape {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log 4} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    Whir.Admissible d.u.sizes.1.stackLog d.u.sizes.2 ∧
      d.config.length = (certsOf d.u.sizes.1.stackLog d.u.sizes.2).length ∧
      TraceShape d.codes d.config.length d.t 0 ∧
      (traceRounds d.t).length = d.starts.length := by
  unfold nbData at hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hadm := admissible_of_ladder hc
  obtain ⟨cfg, c, rest, hc', hl, hch, -⟩ := shapeOK_facts (shapeOK_of_admissible hadm)
  rw [hc] at hc'
  cases hc'
  obtain ⟨level, crest, F⟩ := level0Facts (shapeOK_of_admissible hadm)
  have hcfg := F.hc
  rw [hc] at hcfg
  cases hcfg
  unfold decBody decWhirCut at ht
  rw [hc, Option.bind_some] at ht
  refine ⟨hadm, by rw [hl, chainChecks_length _ _ _ hch], ?_, (decLevels_rounds _ 0 0 _ ht).1⟩
  have := decLevels_shape _ 0 0 _ ht F.hA
  rwa [Nat.zero_add] at this

/-! ## The targets' weights -/

/-- **The targets' weights are at most the lift's error.** -/
theorem sum_weight_le {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log 4} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    ∑ g ∈ range d.starts.length, d.weight g ≤ liftError := by
  obtain ⟨hadm, hlen, hsh, hR⟩ := nbData_shape hd
  calc ∑ g ∈ range d.starts.length, d.weight g
      ≤ ∑ g ∈ range d.starts.length, (d.cap g : ℝ≥0∞) * 2⁻¹ ^ 192 := sum_le_sum fun g _ ↦ by
        unfold NBData.weight
        split_ifs
        · exact le_rfl
        · exact zero_le
    _ = ((∑ g ∈ range d.starts.length, d.cap g : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
        rw [Nat.cast_sum, sum_mul]
    _ ≤ ((2 ^ 19 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 192 := by
        gcongr
        rw [← hR]
        unfold NBData.cap
        rw [sum_roundCap _ d.t 0 hsh, Nat.sub_zero, hlen]
        simp only [Nat.zero_add, NBData.codes]
        rw [← roundListSum_eq]
        exact roundListSum_le hadm
    _ = liftError := rfl

/-! ## A bad lifted round hits a target -/

/-- The skeleton's operations in a round: two reads, then its challenge. -/
theorem sk_ops {d : NBData} {config : List Whir.Level}
    (hc : Whir.ladder d.u.sizes.1.stackLog d.u.sizes.2 = some config) (hdc : d.config = config)
    {g q : ℕ} (hq : d.starts[g]? = some q) :
    d.sk[d.off + q + 1]? = some .read ∧ d.sk[d.off + q + 2]? = some .sample := by
  have hbody : skBody d.u.sizes.1 d.u.sizes.2 =
      skBodyHead d.u.sizes.1 d.u.sizes.2 ++ skLevels d.u.sizes.1.stackLog 0 0 config := by
    simp [skBody, skBodyHead, skWhir, hc, List.append_assoc]
  have key : ∀ c < 3, d.sk[d.off + q + c]? = skFoldRound[c]? := fun c hc3 ↦ by
    rw [NBData.sk, NBData.off, hbody, show skSizes.length +
      (skBodyHead d.u.sizes.1 d.u.sizes.2).length + q + c = skSizes.length +
        ((skBodyHead d.u.sizes.1 d.u.sizes.2).length + (q + c)) by omega,
      getElem?_append_add, getElem?_append_add]
    rw [NBData.starts, hdc] at hq
    exact skLevels_ops _ 0 0 config g q hq c hc3
  exact ⟨(key 1 (by omega)).trans rfl, (key 2 (by omega)).trans rfl⟩

variable {X : Type} {σ : Seeds X} {ℓ : Log 4}

/-- **The seed is fresh**: without failure, where the log's answers give the seed and a prefix
`ℓ₀`'s do not, the seed's permutation entry `j₀` is past `ℓ₀`, and the log's answers before every
later entry give the seed. The hash's entry is past `ℓ₀`, or the permutation's input is missing
from `ℓ₀`; the hash's entry comes before the permutation's, which carries its answer. -/
theorem seed_fresh {ℓ₀ ℓ : Log 4} (hf : ¬ Fail σ.refsOf ℓ) (hpre : ℓ₀ <+: ℓ) {bc : List K}
    {pd : Digest256} {seed : KeccakState}
    (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed)
    (hs₀ : (leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀) = none) :
    ∃ j₀, ℓ₀.length ≤ j₀ ∧ OutAt ℓ j₀ seed ∧ ∀ k, j₀ < k →
      (leanVmSeed bc pd).run (lookH (ℓ.take k)) (lookF (ℓ.take k)) = some seed := by
  rw [leanVmSeed_run_option] at hseed hs₀
  obtain ⟨d, hd, hF⟩ := Option.bind_eq_some_iff.mp hseed
  obtain ⟨iH, hiH, heH, hnH⟩ := (lookH_eq_some_iff _ _ _).mp hd
  obtain ⟨j, hj, hej, hnj⟩ := (lookF_eq_some_iff _ _ _).mp hF
  have hHj : iH < j := lt_of_laneDigest hf hiH hj heH hej (capOf_seedInput d pd)
    (laneDigest_seedInput d pd)
  refine ⟨j, ?_, ⟨hj, _, hej⟩, fun k hk ↦ ?_⟩
  · rcases hH₀ : lookH ℓ₀ (versionTag ++ bc.flatMap K.toBytes) with _ | d₀
    · -- The hash's entry is past `ℓ₀`.
      have hle : ℓ₀.length ≤ iH := by
        by_contra hlt
        have h := lookH_take_of_first hiH heH hnH (Nat.lt_of_not_le hlt)
        rw [← List.prefix_iff_eq_take.mp hpre, hH₀] at h
        cases h
      omega
    · -- The permutation's input is missing from `ℓ₀`.
      have hd₀ : d₀ = d := by
        have h := lookH_of_prefix hpre hH₀
        rw [hd] at h
        exact (Option.some.inj h).symm
      subst hd₀
      rw [hH₀, Option.bind_some] at hs₀
      exact le_of_firstAt_none hpre ⟨hj, seed, hej, hnj⟩ hs₀
  · rw [leanVmSeed_run_option, lookH_take_of_first hiH heH hnH (by omega), Option.bind_some]
    exact (FirstAt.lookF_take ⟨hj, seed, hej, hnj⟩ hk).trans hF

/-- **Where the replay starts**: the seed's answer is at an entry `i₀`, the log's answers give the
start state on every prefix extending `ℓ₀` past `i₀`, and `i₀` is past `ℓ₀` where `ℓ₀`'s answers
do not give the seed. -/
theorem start_facts (hf : ¬ Fail σ.refsOf ℓ) {ℓ₀ : Log 4} (hpre : ℓ₀ <+: ℓ) {bc : List K}
    {pd : Digest256} {π : Proof} {seed : KeccakState}
    (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed) :
    ∃ i₀, OutAt ℓ i₀ seed ∧
      (∀ ℓ', ℓ₀ <+: ℓ' → ℓ' <+: ℓ → i₀ < ℓ'.length →
        startOn bc pd π ℓ' = some (startState π seed)) ∧
      ((leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀) = some seed ∨ ℓ₀.length ≤ i₀) := by
  rcases hs₀ : (leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀) with _ | seed₀
  · obtain ⟨j₀, hj₀, hout, hk⟩ := seed_fresh hf hpre hseed hs₀
    refine ⟨j₀, hout, fun ℓ' _ h2 h3 ↦ ?_, Or.inr hj₀⟩
    rw [startOn, List.prefix_iff_eq_take.mp h2, hk _ h3, Option.map_some]
  · have hss : seed₀ = seed := by
      obtain ⟨ℓ₁, rfl⟩ := hpre
      rw [seed_run_append hs₀ ℓ₁] at hseed
      exact Option.some.inj hseed
    subst hss
    have hseed' := hseed
    rw [leanVmSeed_run_option] at hseed'
    obtain ⟨dg, -, hsd⟩ := Option.bind_eq_some_iff.mp hseed'
    obtain ⟨i₀, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ seed₀).mp hsd
    refine ⟨i₀, ⟨hi, _, hei⟩, fun ℓ' h1 _ _ ↦ ?_, Or.inl rfl⟩
    obtain ⟨ℓ₁, rfl⟩ := h1
    rw [startOn, seed_run_append hs₀ ℓ₁, Option.map_some]

/-- **A bad lifted round hits a target**: without failure, on the data `d` of the prefix `ℓ₀`,
where the true replay of the cut verifier over the log `ℓ` returns its trace and the trace has a
bad lifted round, a permutation entry past `ℓ₀` hits a target of `d`. Where `ℓ₀` gives the seed,
the replay over `ℓ₀` stops at an input missing from it, at or before the round's challenge
(`replayUpToS_spec`); where it does not, the seed's answer is past `ℓ₀` (`seed_fresh`) and every
challenge after it is fresh. -/
theorem hitPast_of_not_noBad (D : ExactDecoder) (hf : ¬ Fail σ.refsOf ℓ) {ℓ₀ : Log 4} (hpre : ℓ₀ <+: ℓ)
    {bc : List K} {pd : Digest256} {π : Proof} {d : NBData} (hd : nbData bc pd π ℓ₀ = some d)
    {seed : KeccakState} (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed)
    {a : Verifier.Layout × ℕ} {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) =
      some ((true, (a, tr)), s'))
    (hnb : ¬ NoBadTrace D (codesOf a.1.stackLog a.2) (wordsOf ℓ₀ d.u) d.u.knownRounds tr 0) :
    HitPastG (GrindTargetHit (fun ℓ' g ↦ d.target D (wordsOf ℓ₀ d.u) ℓ' g)) ℓ₀.length ℓ := by
  classical
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  -- The data.
  unfold nbData at hd
  obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  set s0 := startState π seed with hs0
  -- The extractor's trace agrees with the true one in its known rounds.
  obtain ⟨u', t', hu', hsz, -, ht', hagree⟩ := extractorReplay_cut hpre hseed hrep
  rw [hu] at hu'
  cases hu'
  subst hsz
  rw [ht] at ht'
  cases ht'
  obtain ⟨g, r, hkn, hget, hbad⟩ := exists_roundBad D _ _ tr t 0 _ hagree hnb
  obtain ⟨hs, s₁, hb, h₁, ha, h₂, hdec⟩ := replayU_cut_split hrep
  have hctx : ctxAfter [] hs = [] := ctxAfter_skelReplay_reads _ _ _ _ h₁
  have hfull : skelReplay (lookF ℓ) (skSizes ++ skBody u.sizes.1 u.sizes.2) [] s0 =
      some (hs ++ hb, s') := by
    rw [skelReplay_append, h₁, Option.bind_some, hctx, h₂, Option.map_some]
  have hls : hs.length = skSizes.length := length_skelReplay _ _ _ _ h₁
  -- The round's start and its challenge in the history.
  have hdec' := hdec
  unfold decBody decWhirCut at hdec'
  rw [hc, Option.bind_some] at hdec'
  obtain ⟨hlr, hrounds⟩ := decLevels_rounds _ 0 0 _ hdec'
  obtain ⟨q, hq, hdr⟩ := hrounds g r hget
  set D' : NBData := ⟨startOn bc pd π, u, t, config⟩ with hD'
  have hq' : D'.starts[g]? = some q := hq
  obtain ⟨hopR, hopA⟩ := sk_ops (d := D') hc rfl hq'
  set off := D'.off with hoff
  have hoff' : off = hs.length + (skBodyHead u.sizes.1 u.sizes.2).length := by
    rw [hoff, NBData.off, hls]
  have hHdrop : ∀ q', (hs ++ hb).drop (off + q') =
      (hb.drop (skBodyHead u.sizes.1 u.sizes.2).length).drop q' := fun q' ↦ by
    rw [hoff', Nat.add_assoc, ← List.drop_drop, List.drop_left]
    simp only [List.drop_drop]
  have hdr' : decRound ((hs ++ hb).drop (off + q)) = some r := by rw [hHdrop]; exact hdr
  unfold decRound at hdr'
  simp only [List.getElem?_drop] at hdr'
  -- The round's last read and its challenge on the true replay.
  have hfull' : skelReplay (lookF ℓ) D'.sk [] s0 = some (hs ++ hb, s') := hfull
  set mA := off + q + 2 with hmA
  have hlenSK : mA < D'.sk.length := (List.getElem?_eq_some_iff.mp hopA).1
  obtain ⟨sR, hR1⟩ := skelReplay_take_of hfull' (m := off + q + 1) (by omega)
  obtain ⟨rR, hstR, -, hR2⟩ := step_of_skelReplay hfull' hopR hR1
  obtain ⟨sA, hA⟩ := skelReplay_take_of hfull' (m := mA) (by omega)
  have hsA : sA = rR.2 := by
    rw [show off + q + 1 + 1 = mA by omega, hA] at hR2
    exact (Prod.mk.inj (Option.some.inj hR2)).2
  have hgA : sA.sponge.ground = none := by rw [hsA]; exact opStep_read_ground hstR
  obtain ⟨rA, hstA, hHA, -⟩ := step_of_skelReplay hfull' hopA hA
  obtain ⟨tA, uA, htA, huA, hevA⟩ := opStep_sample_fresh hgA hstA
  have hαA : r = challengeOf uA := by
    rw [hHA, hevA] at hdr'
    exact (Option.some.inj hdr').symm
  -- The rounds before `g`, read off a prefix of the history.
  have hroundsEq : ∀ m, off + q ≤ m →
      (traceRounds tr).take g = D'.rounds ((hs ++ hb).take m) g := fun m hm ↦ by
    refine List.ext_getElem? fun n' ↦ ?_
    simp only [NBData.rounds, List.getElem?_take, List.getElem?_map]
    split_ifs with hn'
    · have hn'R : n' < (traceRounds tr).length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        omega
      rw [List.getElem?_eq_getElem hn'R]
      obtain ⟨q', hq'', hdr''⟩ := hrounds n' _ (List.getElem?_eq_getElem hn'R)
      have hsep := roundStarts_sep _ 0 0 config n' g q' q hq'' hq hn'
      have hq''' : D'.starts[n']? = some q' := hq''
      rw [hq''', Option.map_some, decRound_take (by omega), hHdrop, hdr'']
      rfl
    · rfl
  have hbadT : RoundBad D D'.codes (wordsOf ℓ₀ u) t 0 g
      (D'.rounds ((hs ++ hb).take mA) g) (challengeOf uA) := by
    rw [← hroundsEq mA (by omega), ← roundBad_take, ← hαA]
    exact hbad
  -- Where the replay starts.
  obtain ⟨i₀, hout, hstart, hfr⟩ := start_facts (π := π) hf hpre hseed
  -- The round's challenge is a hit where it is drawn past `ℓ₀`.
  have hα : (ℓ₀.length ≤ i₀ ∨ ∃ xm ∈ skelIn (lookF ℓ) (D'.sk.take mA) [] s0 ++
      opPreIn .sample sA ++ [tA], lookF ℓ₀ xm = none) →
      HitPastG (GrindTargetHit (fun ℓ' g ↦ D'.target D (wordsOf ℓ₀ u) ℓ' g)) ℓ₀.length ℓ :=
    fun hfresh ↦ hitPast_of_skTarget hf hpre hfull' hout hopA hA htA huA hfresh
      (D'.badA D (wordsOf ℓ₀ u) g) (by simp [opBits, powOk, Nat.mod_one])
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadT⟩) _ g fun ℓ' h1 h2 h3 ↦ by
        simp only [NBData.target, show D'.kn ≤ g from hkn, ↓reduceIte, hq', Option.bind_some]
        rw [show D'.start ℓ' = some s0 from hstart ℓ' h1 h2 h3, Option.bind_some]
  rcases hfr with hseed₀ | hfr
  swap
  · exact hα (Or.inl hfr)
  -- `ℓ₀` gives the seed: where the replay over `ℓ₀` stops.
  have hu₀ : replayUpToS (lookF ℓ₀) bc s0 = some u := by
    simpa only [extractorReplay, hseed₀] using hu
  obtain ⟨k, hk, -, hns, hst0⟩ := replayUpToS_spec hF h₁ ha h₂
  rw [hu₀] at hk
  have hkk : u.known = k := by rw [Option.some.inj hk]
  set headLen := (skBodyHead u.sizes.1 u.sizes.2).length with hhead
  have hknv : u.knownRounds = levelsKnown u.sizes.1.stackLog 0 0 config (k - headLen) := by
    simp only [UpTo.knownRounds, bodyKnown, hc, hkk]
    rfl
  have hkbound : k < headLen + q + 3 := by
    by_contra hcon
    push Not at hcon
    have := (lt_levelsKnown_iff _ 0 0 config (k - headLen) g q hq).mpr (by omega)
    rw [← hknv] at this
    have hkn' : u.knownRounds ≤ g := hkn
    omega
  have hoffv : off = skSizes.length + headLen := by rw [hoff', hls]
  have hSKtake : ∀ j, D'.sk.take (skSizes.length + j) =
      skSizes ++ (skBody u.sizes.1 u.sizes.2).take j := fun j ↦ by
    rw [NBData.sk, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  by_cases hs1 : (skelReplayUpTo (lookF ℓ₀) skSizes [] s0).2.1 = []
  · obtain ⟨hk1, hk2⟩ := hns hs1
    by_cases hs2 : (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).2.1 = []
    · exfalso
      have hkb := hk2 hs2
      have hkn' := decBody_known hdec
      have h1 : (traceRounds tr).length ≤ u.knownRounds := by
        rw [UpTo.knownRounds, hkk, hkb]
        exact hkn'
      have h2 := (List.getElem?_eq_some_iff.mp hget).1
      have hkn'' : u.knownRounds ≤ g := hkn
      omega
    obtain ⟨op₀, rest₀, hop₀⟩ := List.exists_cons_of_ne_nil hs2
    obtain ⟨xm, hxm, hmiss⟩ := skelReplayUpTo_missing hF h₂ hop₀
    obtain ⟨hget₂, hdone₂⟩ := stuck_get hop₀
    rw [← hk1] at hget₂ hdone₂
    have hctx₂ : ctxAfter [] (hs ++ (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).1)
        = ctxAfter [] (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).1 := by
      unfold ctxAfter at hctx ⊢
      rw [List.foldl_append, hctx]
    have hpre₂ : skelReplay (lookF ℓ) (D'.sk.take (skSizes.length + k)) [] s0 =
        some (hs ++ (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).1,
          (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).2.2) := by
      rw [hSKtake, skelReplay_append, h₁, Option.bind_some, hctx, skelReplay_mono hF hdone₂,
        Option.map_some]
    have hopst : D'.sk[skSizes.length + k]? = some op₀ := by
      simp only [NBData.sk]
      rw [getElem?_append_add]
      exact hget₂
    rw [← hctx₂] at hxm
    rcases Nat.lt_or_ge (skSizes.length + k) mA with hlt | hge
    · exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_left _
        (opIn_subset_skelIn_take hpre₂ hopst hlt hxm)), hmiss⟩)
    · have heq : skSizes.length + k = mA := by omega
      rw [heq] at hpre₂ hopst
      rw [hopA] at hopst
      obtain rfl := (Option.some.inj hopst).symm
      rw [hA] at hpre₂
      obtain rfl := (Prod.mk.inj (Option.some.inj hpre₂)).2
      rw [opIn_eq_of_chalIn htA] at hxm
      rcases List.mem_append.mp hxm with h | h
      · exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_right _ h), hmiss⟩)
      · exact hα (Or.inr ⟨xm, List.mem_append_right _ h, hmiss⟩)
  · obtain ⟨op₀, rest₀, hop₀⟩ := List.exists_cons_of_ne_nil hs1
    obtain ⟨xm, hxm, hmiss⟩ := skelReplayUpTo_missing hF h₁ hop₀
    obtain ⟨hget₀, hdone₀⟩ := stuck_get hop₀
    have hstlt := (List.getElem?_eq_some_iff.mp hget₀).1
    have hpre₀ : skelReplay (lookF ℓ) (D'.sk.take (skelReplayUpTo (lookF ℓ₀) skSizes [] s0).1.length)
        [] s0 = some ((skelReplayUpTo (lookF ℓ₀) skSizes [] s0).1,
          (skelReplayUpTo (lookF ℓ₀) skSizes [] s0).2.2) := by
      simp only [NBData.sk]
      rw [List.take_append_of_le_length hstlt.le]
      exact skelReplay_mono hF hdone₀
    have hop₀' : D'.sk[(skelReplayUpTo (lookF ℓ₀) skSizes [] s0).1.length]? = some op₀ := by
      simp only [NBData.sk]
      rw [List.getElem?_append_left hstlt]
      exact hget₀
    exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_left _
      (opIn_subset_skelIn_take hpre₀ hop₀' (by omega) hxm)), hmiss⟩)

/-! ## The bound -/

/-- **The data's facts**: the replay's trace and ladder. -/
theorem nbData_spec {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log 4} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    decBody d.u.sizes.1 d.u.sizes.2 d.u.body = some d.t ∧
      Whir.ladder d.u.sizes.1.stackLog d.u.sizes.2 = some d.config ∧
      d.start = startOn bc pd π := by
  unfold nbData at hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨ht, hc, rfl⟩

/-- **The bad sets are at most the rounds' lists.** -/
theorem card_bad_le {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log 4} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) (D : ExactDecoder) (cs : List (ℕ × ℕ × Word)) (g : ℕ)
    (h : List Ev) : (d.badA D cs g h).card ≤ d.cap g := by
  obtain ⟨hadm, -, hsh, -⟩ := nbData_shape hd
  exact card_roundBadA_le (capL := fun i _ ↦ (d.codes i).listMax)
    (fun i j m Q _ hj ↦ card_tlist_round_le hadm (by omega) Q) d.t 0 g _ hsh

/-- The targets of the logged experiment's adversary output `p`. -/
noncomputable def nbTargets {α : Type} (D : ExactDecoder) (bc : α → List K) (pd : α → Digest256)
    (π : α → Proof) (p : α × Log 4) (ℓ : Log 4) (g : ℕ) : Option GrindTarget :=
  (nbData (bc p.1) (pd p.1) (π p.1) p.2).bind fun d ↦ d.target D (wordsOf p.2 d.u) ℓ g

/-- Their indices. -/
noncomputable def nbIndices {α : Type} (bc : α → List K) (pd : α → Digest256) (π : α → Proof)
    (p : α × Log 4) : Finset ℕ :=
  match nbData (bc p.1) (pd p.1) (π p.1) p.2 with
  | some d => range d.starts.length
  | none => ∅

/-- Their weights. -/
noncomputable def nbWeights {α : Type} (bc : α → List K) (pd : α → Digest256) (π : α → Proof)
    (p : α × Log 4) (g : ℕ) : ℝ≥0∞ :=
  match nbData (bc p.1) (pd p.1) (π p.1) p.2 with
  | some d => d.weight g
  | none => 0

/-- **A lifted round is bad with probability at most `liftError`**: in the logged experiment,
the probability that the verifier's log does not extend the adversary's, or that, without
failure, a lifted round of the true trace is bad, is at most `liftError`. Where the adversary's
answers do not give the seed, every round is lifted. -/
theorem prEvent_logged2_noBadOK_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (D : ExactDecoder) (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail leanVmSeeds.refsOf w.2.2 ∧ ¬ NoBadOK D (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 w.2.2)] ≤
      liftError := by
  classical
  have hT : ∀ p ℓ e g t, p.2 <+: ℓ → nbTargets D bc pd π p ℓ g = some t →
      nbTargets D bc pd π p (ℓ ++ [e]) g = some t := by
    intro p ℓ e g t _ h
    unfold nbTargets at h ⊢
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hd, Option.bind_some]
    obtain ⟨-, -, hst⟩ := nbData_spec hd
    simp only [NBData.target] at h ⊢
    split_ifs at h ⊢
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s0, hs0, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hq, Option.bind_some]
    have hs0' : d.start (ℓ ++ [e]) = some s0 := by
      rw [hst] at hs0 ⊢
      unfold startOn at hs0 ⊢
      obtain ⟨seed, hseed, rfl⟩ := Option.map_eq_some_iff.mp hs0
      rw [seed_run_append hseed, Option.map_some]
    rw [hs0', Option.bind_some]
    exact skTarget_mono (fun x v hx ↦ lookF_append_of_some hx _) h
  have hJ : ∀ p ℓ g t, p.2 <+: ℓ → nbTargets D bc pd π p ℓ g = some t →
      g ∈ nbIndices bc pd π p := by
    intro p ℓ g t _ h
    unfold nbTargets at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbIndices, hd]
    simp only [NBData.target] at h
    split_ifs at h
    obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp h
    exact mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1
  have hε : ∀ p ℓ g t, p.2 <+: ℓ → nbTargets D bc pd π p ℓ g = some t →
      2⁻¹ ^ min t.bits 64 * t.bad.card * 2⁻¹ ^ 192 ≤ nbWeights bc pd π p g := by
    intro p ℓ g t _ h
    unfold nbTargets at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbWeights, hd]
    obtain ⟨-, hc, -⟩ := nbData_spec hd
    simp only [NBData.target] at h
    split_ifs at h with hk
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s0, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, hopA⟩ := sk_ops hc rfl hq
    unfold skTarget at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', -, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hopA] at hop
    obtain rfl := Option.some.inj hop
    simp only [NBData.weight, hk, ↓reduceIte, opBits, Nat.zero_min, pow_zero, one_mul]
    gcongr
    exact_mod_cast card_bad_le hd D (wordsOf p.2 d.u) g r.1
  have hB : ∀ p, ∑ g ∈ nbIndices bc pd π p, nbWeights bc pd π p g ≤ liftError := by
    intro p
    rcases hd : nbData (bc p.1) (pd p.1) (π p.1) p.2 with _ | d
    · simp [nbIndices, hd]
    · simp only [nbIndices, nbWeights, hd]
      exact sum_weight_le hd
  refine (prEvent_mono_of_support _ _ _ fun w _ h ↦ ?_).trans
    (prEvent_logged2_grindTargetsOn_le A V QV hV (nbIndices bc pd π) (nbTargets D bc pd π) hT hJ
      (nbWeights bc pd π) hε liftError hB)
  rcases h with h | ⟨hf, hnb⟩
  · exact Or.inl h
  by_cases hpre : w.1.2 <+: w.2.2
  swap
  · exact Or.inl hpre
  right
  simp only [NoBadOK, not_forall] at hnb
  obtain ⟨u, seed, a, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  obtain ⟨u', t, hu', hsz, -, ht, -⟩ := extractorReplay_cut hpre hseed hrep
  rw [hx] at hu'
  cases hu'
  subst hsz
  have ht' := ht
  unfold decBody decWhirCut at ht'
  obtain ⟨config, hc, -⟩ := Option.bind_eq_some_iff.mp ht'
  have hd : nbData (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 =
      some ⟨startOn (bc w.1.1) (pd w.1.1) (π w.1.1), u, t, config⟩ := by
    simp only [nbData, hx, Option.bind_some, ht, hc, Option.map_some]
  have hTd : nbTargets D bc pd π w.1 = fun ℓ' g ↦
      (⟨startOn (bc w.1.1) (pd w.1.1) (π w.1.1), u, t, config⟩ : NBData).target D
        (wordsOf w.1.2 u) ℓ' g := by
    funext ℓ' g
    simp only [nbTargets, hd, Option.bind_some]
  rw [hTd]
  exact hitPast_of_not_noBad D hf hpre hd hseed hrep hnb

end
end LeanVM.Protocol.EndToEnd.Sound
