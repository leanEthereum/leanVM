module

public import Zkvm.EndToEnd.Sound.AgreementExtractor
public import Zkvm.EndToEnd.Sound.SkelTargets
public import Zkvm.EndToEnd.Sound.RoundBad
public import Zkvm.EndToEnd.Sound.Statements
public import Pcs.Whir.Params.Slack

/-!
# A lifted round is rarely bad

The extractor lifts the rounds its replay over the adversary's log `ℓ₀` does not know
(`NoBadOK`). A lifted round `g` is bad at its challenges only if its `α`, drawn with the round's
`7`-bit proof of work past `ℓ₀`, lies among the round's bad `α`s, at most its list
(`card_roundBadA_le`); or, at the first lifted round when the replay stops at its `β`, if its `β`
lies among the bad `β`s at the known `α`. Both sets are fixed by `ℓ₀`, `π` and the rounds before
`g` when the challenge's permutation is first queried, so each round is a target
(`NBData.target`) of `prEvent_logged2_grindTargetsOn_le`, and the error is at most `Pcs.Whir.Sound.liftError`
(`prEvent_logged2_noBadOK_le`).

* `nbData`: what `ℓ₀` and `π` fix: the start state, the extractor's replay, its trace (the true
  one in shape, high parts and final polynomial), the ladder.
* `hitPast_of_not_noBad`: without failure, where the true trace has a bad lifted round, a
  permutation entry past `ℓ₀` hits a target. The replay over `ℓ₀` stops at an input missing from
  it, at or before the round's proof of work, or at its `β`'s squeeze (`replayUpToS_spec`), so
  that permutation's answer is fresh (`hitPast_of_skTarget`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common Common.Parameters Common.Transcript Iop Pcs.Parameters Pcs.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  Snark.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  Pcs.Whir.Sound LeanVM.Protocol.Whir.Params Pcs.Whir.Params Common.KeccakHash
open Snark (replayU)
open Snark (KeccakCalls)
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

/-- **A grind's step**: its nonce is absorbed and permuted at `t`, answered by `u`; the proof of
work reads `u`'s lane `2`, and `u`'s challenge waits. -/
theorem opStep_grind {cs : List E} {s : VerifierProgramState} {b : ℕ}
    {r : Ev × VerifierProgramState} (hst : opStep F (.grind b) cs s = some r) :
    ∃ t u n rest c, opChalIn F (.grind b) s = some t ∧ F t = some u ∧
      takeScalar s.proof = some (n, rest) ∧ s.sponge.ground = none ∧
      absorbNonce (m := Option) F s.sponge n = some c ∧ c.1 = Common.Keccak.lane u 2 ∧
      r.2.sponge.ground = some (challengeOf u) := by
  simp only [opStep] at hst
  split at hst
  · rename_i n rest hs hg
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hst
    have hc' := hc
    simp only [absorbNonce, bind, Option.bind_eq_some_iff, pure, duplex, Option.some.injEq] at hc'
    obtain ⟨sp1, hsp1, sp2, ⟨u, hu, hsp2⟩, hce⟩ := hc'
    subst hsp2
    subst hce
    exact ⟨duplexInput sp1, u, n, rest, _, by simp only [opChalIn, hs, hg, hsp1, Option.map_some],
      hu, hs, hg, hc, rfl, rfl⟩
  · cases hst

/-- A sample's step where a grind's challenge waits returns it, and none waits after. -/
theorem opStep_sample_ground {cs : List E} {s : VerifierProgramState} {c : E}
    (hg : s.sponge.ground = some c) {r : Ev × VerifierProgramState}
    (hst : opStep F .sample cs s = some r) : r.1 = .sample c ∧ r.2.sponge.ground = none := by
  simp only [opStep, squeeze, hg, pure, Option.map_some, Option.some.injEq] at hst
  subst hst
  exact ⟨rfl, rfl⟩

/-- A sample's step where a grind's challenge waits always returns. -/
theorem opStep_sample_ground_some {cs : List E} {s : VerifierProgramState} {c : E}
    (hg : s.sponge.ground = some c) : opStep F .sample cs s ≠ none := by
  simp [opStep, squeeze, hg, pure]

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

/-- **The data the targets are read off**: the start state, the extractor's replay, its trace and
the ladder. -/
structure NBData where
  s0 : VerifierProgramState
  u : UpTo
  t : WhirTrace
  config : List Whir.Level

/-- **What `ℓ₀` and `π` fix**: the seed's start state, the extractor's replay over `ℓ₀`'s answers,
its trace, the ladder of its sizes. -/
def nbData (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ : Log) : Option NBData :=
  ((leanVmSeed bc pd).run (lookH ℓ₀) (lookF ℓ₀)).bind fun seed ↦
  (replayUpToS (lookF ℓ₀) bc (startState π seed)).bind fun u ↦
  (decBody u.sizes.1 u.sizes.2 u.body).bind fun t ↦
  (Whir.ladder u.sizes.1.stackLog u.sizes.2).map fun config ↦ ⟨startState π seed, u, t, config⟩

/-- A challenge a history's event carries, `0` elsewhere. -/
def alphaAt (h : List Ev) (i : ℕ) : E := (h[i]?.bind Ev.sampleVal).getD 0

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

/-- The rounds before round `g`, read off a history. -/
def rounds (h : List Ev) (g : ℕ) : List FoldRound :=
  (d.starts.take g).map fun q ↦ (decRound (h.drop (d.off + q))).getD ⟨0, 0⟩

variable (D : NearDecoder) (cs : List (ℕ × ℕ × Word))

open Classical in
/-- **Round `g`'s bad `α`s**, the rounds before it read off a history. -/
noncomputable def badA (g : ℕ) (h : List Ev) : Finset E :=
  univ.filter fun α ↦ ∃ β, RoundBad D d.codes cs d.t 0 g (d.rounds h g) α β

open Classical in
/-- **Round `g`'s bad `β`s** at its `α`, the rounds before it and its `α`, at the start `q`, read
off a history. -/
noncomputable def badB (g q : ℕ) (h : List Ev) : Finset E :=
  univ.filter fun β ↦ RoundBad D d.codes cs d.t 0 g (d.rounds h g) (alphaAt h (d.off + q + 5)) β

/-- **The targets**: round `g`'s proof of work from the first unknown round on, and the first
unknown round's `β` squeeze. -/
noncomputable def target (ℓ : Log) : ℕ × Bool → Option GrindTarget
  | (g, false) => if d.kn ≤ g then d.starts[g]?.bind fun q ↦
      skTarget (lookF ℓ) d.sk [] d.s0 (d.off + q + 4) (d.badA D cs g) else none
  | (g, true) => if g = d.kn then d.starts[g]?.bind fun q ↦
      skTarget (lookF ℓ) d.sk [] d.s0 (d.off + q + 6) (d.badB D cs g q) else none

/-- Round `g`'s list bound. -/
def cap (g : ℕ) : ℕ := roundCap (fun i j ↦ roundList (d.codes i) j) d.t 0 g

/-- **The targets' weights**: `2^-135` a tuple for a proof of work, `2^-128` for the `β`. -/
noncomputable def weight : ℕ × Bool → ℝ≥0∞
  | (g, false) => if d.kn ≤ g then 2⁻¹ ^ 7 * (d.cap g : ℝ≥0∞) * 2⁻¹ ^ 128 else 0
  | (g, true) => if g = d.kn then (d.cap g : ℝ≥0∞) * 2⁻¹ ^ 128 else 0

end NBData

/-- The words of the extractor's replay's roots. -/
noncomputable def wordsOf (ℓ₀ : Log) (u : UpTo) : List (ℕ × ℕ × Word) :=
  rootWords (lookH ℓ₀) (Snark.Extraction.supportKeys (lookH ℓ₀)) u

/-! ## The shape of the data -/

theorem admissible_of_ladder {μ R : ℕ} {config : List Whir.Level}
    (h : Whir.ladder μ R = some config) : Whir.Admissible μ R := by
  unfold Whir.ladder at h
  split_ifs at h with hadm
  · exact hadm

theorem chainChecks_length : ∀ (κp : ℕ) (lvs : List Lv) (cfg : List Whir.Level),
    chainChecks κp lvs cfg = true → lvs.length = cfg.length
  | _, [], _, h => by simp [chainChecks] at h
  | _, [_], [], h => by simp [chainChecks] at h
  | _, [_], [_], _ => rfl
  | _, [_], _ :: _ :: _, h => by simp [chainChecks] at h
  | _, _ :: _ :: _, [], h => by simp [chainChecks] at h
  | _, _ :: _ :: _, [_], h => by simp [chainChecks] at h
  | κp, lv :: lv' :: rest, c :: c' :: crest, h => by
    simp only [chainChecks, Bool.and_eq_true] at h
    simp [chainChecks_length _ (lv' :: rest) (c' :: crest) h.2]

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
    exact ⟨by simp, by rw [(decRounds_get hr).1, hok.1]⟩
  | index, A, level :: next :: rest, h, tr, hd, hok => by
    simp only [decLevels] at hd
    obtain ⟨rounds, hr, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨high, -, hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨tr', htr', rfl⟩ := Option.map_eq_some_iff.mp hd
    refine ⟨by rw [(decRounds_get hr).1, hok.1], ?_⟩
    have := decLevels_shape logN (index + 1) (A + level.fold) (next :: rest) htr' hok.2.2.2
    rwa [show index + 1 + (next :: rest).length = index + (level :: next :: rest).length by
      simp; omega] at this

/-- **The facts of the data**: the ladder is admissible, the trace has its shape, its levels are
the shape's. -/
theorem nbData_shape {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    Whir.Admissible d.u.sizes.1.stackLog d.u.sizes.2 ∧
      d.config.length = (levelsOf d.u.sizes.1.stackLog d.u.sizes.2).length ∧
      TraceShape d.codes d.config.length d.t 0 ∧
      (traceRounds d.t).length = d.starts.length := by
  unfold nbData at hd
  obtain ⟨seed, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hadm := admissible_of_ladder hc
  obtain ⟨cfg, lv, rest, hc', hl, hch, -⟩ := shapeOK_facts (shapeOK_of_admissible hadm)
  rw [hc] at hc'
  cases hc'
  obtain ⟨level, crest, F⟩ := level0Facts (shapeOK_of_admissible hadm)
  have hcfg := F.hc
  rw [hc] at hcfg
  cases hcfg
  unfold decBody decWhirCut at ht
  rw [hc, Option.bind_some] at ht
  refine ⟨hadm, by rw [hl, chainChecks_length _ _ _ hch], ?_, ?_⟩
  · have := decLevels_shape _ 0 0 _ ht F.hA
    rwa [Nat.zero_add] at this
  · exact (decLevels_rounds _ 0 0 _ ht).1

/-! ## The targets' weights -/

/-- A round's list bound is at most every round's cap, along a trace of the shape. -/
theorem roundCap_le {codes : ℕ → LevelCode} {capL : ℕ → ℕ → ℕ} {L M : ℕ}
    (hM : ∀ i j, i < L → j < (codes i).ℓ → capL i j ≤ M) :
    ∀ (t : WhirTrace) (i g : ℕ), TraceShape codes L t i → g < (traceRounds t).length →
      roundCap capL t i g ≤ M
  | .final rounds _, i, g, ⟨hL, hl⟩, hg => hM i g (by omega) (by simp [traceRounds] at hg; omega)
  | .mid rounds _ rest, i, g, ⟨hl, hr⟩, hg => by
    have := hr.lt
    by_cases hlt : g < rounds.length
    · simp only [roundCap, hlt, ↓reduceIte]
      exact hM i g (by omega) (by omega)
    · simp only [roundCap, hlt, ↓reduceIte]
      refine roundCap_le hM rest (i + 1) _ hr ?_
      simp only [traceRounds, List.length_append] at hg
      omega

/-- **The targets' weights are at most the lift's error.** -/
theorem sum_weight_le {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    ∑ i ∈ range d.starts.length ×ˢ (univ : Finset Bool), d.weight i ≤ Pcs.Whir.Sound.liftError := by
  obtain ⟨hadm, hlen, hsh, hR⟩ := nbData_shape hd
  rw [sum_product]
  simp only [Fintype.sum_bool, NBData.weight]
  rw [sum_add_distrib, Pcs.Whir.Sound.liftError]
  refine (add_comm _ _).le.trans (add_le_add ?_ ?_)
  · -- The proofs of work: every round's list, `2^-135` a tuple.
    calc ∑ g ∈ range d.starts.length, (if d.kn ≤ g then 2⁻¹ ^ 7 * (d.cap g : ℝ≥0∞) * 2⁻¹ ^ 128
          else 0)
        ≤ ∑ g ∈ range d.starts.length, (d.cap g : ℝ≥0∞) * 2⁻¹ ^ 135 := by
          refine sum_le_sum fun g _ ↦ ?_
          split_ifs
          · rw [show (2 : ℝ≥0∞)⁻¹ ^ 135 = 2⁻¹ ^ 7 * 2⁻¹ ^ 128 by rw [← pow_add]]
            ring_nf
            rfl
          · exact zero_le
      _ = ((∑ g ∈ range d.starts.length, d.cap g : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 135 := by
          rw [Nat.cast_sum, sum_mul]
      _ ≤ ((4938 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 135 := by
          gcongr
          rw [← hR]
          unfold NBData.cap
          rw [sum_roundCap _ d.t 0 hsh, Nat.sub_zero, hlen]
          simp only [Nat.zero_add, NBData.codes]
          rw [← roundListSum_eq]
          exact roundListSum_le hadm
  · -- The `β`: one round's list, `2^-128` a tuple.
    rw [sum_ite_eq']
    split_ifs with hk
    · gcongr
      refine roundCap_le (L := d.config.length) (fun i j hi hj ↦ ?_) d.t 0 _ hsh
        (by rw [hR]; exact mem_range.mp hk)
      exact roundList_le hadm (by omega) hj
    · exact zero_le

/-! ## A bad lifted round hits a target -/

/-- The skeleton's operations at a round's start. -/
theorem sk_ops {d : NBData} {config : List Whir.Level}
    (hc : Whir.ladder d.u.sizes.1.stackLog d.u.sizes.2 = some config) (hdc : d.config = config)
    {g q : ℕ} (hq : d.starts[g]? = some q) :
    d.sk[d.off + q + 4]? = some (.grind Whir.foldGrindingBits) ∧
      d.sk[d.off + q + 5]? = some .sample ∧ d.sk[d.off + q + 6]? = some .sample := by
  have hbody : skBody d.u.sizes.1 d.u.sizes.2 =
      skBodyHead d.u.sizes.1 d.u.sizes.2 ++ skLevels d.u.sizes.1.stackLog 0 0 config := by
    simp [skBody, skBodyHead, skWhir, hc, List.append_assoc]
  have key : ∀ c < 7, d.sk[d.off + q + c]? = skFoldRound[c]? := fun c hc7 ↦ by
    rw [NBData.sk, NBData.off, hbody, show skSizes.length +
      (skBodyHead d.u.sizes.1 d.u.sizes.2).length + q + c = skSizes.length +
        ((skBodyHead d.u.sizes.1 d.u.sizes.2).length + (q + c)) by omega,
      getElem?_append_add, getElem?_append_add]
    rw [NBData.starts, hdc] at hq
    exact skLevels_ops _ 0 0 config g q hq c hc7
  refine ⟨(key 4 (by omega)).trans ?_, (key 5 (by omega)).trans ?_, (key 6 (by omega)).trans ?_⟩ <;>
    decide

variable {X : Type} {σ : Seeds X} {ℓ : Log}

/-- **A bad lifted round hits a target**: without failure, on the data `d` of the prefix `ℓ₀`,
where the true replay of the cut verifier over the log `ℓ` returns its trace and the trace has a
bad lifted round, a permutation entry past `ℓ₀` hits a target of `d`. -/
theorem hitPast_of_not_noBad (D : NearDecoder) (hf : ¬ Fail σ ℓ) {ℓ₀ : Log} (hpre : ℓ₀ <+: ℓ)
    {bc : List K} {pd : Digest256} {π : Proof} {d : NBData} (hd : nbData bc pd π ℓ₀ = some d)
    {seed : KeccakState} (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed)
    {a : Verifier.Layout × ℕ} {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) =
      some ((true, (a, tr)), s'))
    (hnb : ¬ NoBadTrace D (codesOf a.1.stackLog a.2) (wordsOf ℓ₀ d.u) d.u.knownRounds tr 0) :
    HitPastG (GrindTargetHit (fun ℓ' i ↦ d.target D (wordsOf ℓ₀ d.u) ℓ' i)) ℓ₀.length ℓ := by
  classical
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  -- The data.
  obtain ⟨hadm, -, hsh, hR⟩ := nbData_shape hd
  unfold nbData at hd
  obtain ⟨seed₀, hseed₀, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hss : seed₀ = seed := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    rw [seed_run_append hseed₀ ℓ₁] at hseed
    exact Option.some.inj hseed
  subst hss
  dsimp only at hR hsh hadm ⊢
  set s0 := startState π seed₀ with hs0
  -- The true replay, and the extractor's trace agreeing with it.
  obtain ⟨u', t', hu', hsz, -, ht', hagree⟩ := replayUpToS_cut hF hrep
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
  -- The round's start and its challenges in the history.
  have hdec' := hdec
  unfold decBody decWhirCut at hdec'
  rw [hc, Option.bind_some] at hdec'
  obtain ⟨hlr, hrounds⟩ := decLevels_rounds _ 0 0 _ hdec'
  obtain ⟨q, hq, hdr⟩ := hrounds g r hget
  set D' : NBData := ⟨s0, u, t, config⟩ with hD'
  have hq' : D'.starts[g]? = some q := hq
  obtain ⟨hopG, hopA, hopB⟩ := sk_ops (d := D') hc rfl hq'
  set off := D'.off with hoff
  have hoff' : off = hs.length + (skBodyHead u.sizes.1 u.sizes.2).length := by
    rw [hoff, NBData.off, hls]
  have hHdrop : ∀ q', (hs ++ hb).drop (off + q') =
      (hb.drop (skBodyHead u.sizes.1 u.sizes.2).length).drop q' := fun q' ↦ by
    rw [hoff', Nat.add_assoc, ← List.drop_drop, List.drop_left]
    simp only [List.drop_drop]
  -- The round's challenges in the history.
  have hdr' : decRound ((hs ++ hb).drop (off + q)) = some r := by rw [hHdrop]; exact hdr
  rw [decRound_eq_getElem] at hdr'
  obtain ⟨α₀, hα₀, hdr'⟩ := Option.bind_eq_some_iff.mp hdr'
  obtain ⟨β₀, hβ₀, hr⟩ := Option.map_eq_some_iff.mp hdr'
  subst hr
  simp only [List.getElem?_drop] at hα₀ hβ₀
  -- The steps of the round's proof of work and samples on the true replay.
  have hfull' : skelReplay (lookF ℓ) D'.sk [] s0 = some (hs ++ hb, s') := hfull
  set mA := off + q + 4 with hmA
  have hopA' : D'.sk[mA + 1]? = some .sample := by
    rw [show mA + 1 = D'.off + q + 5 by omega]; exact hopA
  have hopB' : D'.sk[mA + 2]? = some .sample := by
    rw [show mA + 2 = D'.off + q + 6 by omega]; exact hopB
  have hlenSK : mA + 2 < D'.sk.length := (List.getElem?_eq_some_iff.mp hopB').1
  obtain ⟨sA, hA⟩ := skelReplay_take_of hfull' (m := mA) (by omega)
  obtain ⟨rG, hstG, -, hA1⟩ := step_of_skelReplay hfull' hopG hA
  obtain ⟨tA, uA, n, rest, c, htA, huA, hts, hgr, hcA, hc1, hgA⟩ := opStep_grind hstG
  obtain ⟨rA, hstA, hHA, hA2⟩ := step_of_skelReplay hfull' hopA' hA1
  obtain ⟨hevA, hgA'⟩ := opStep_sample_ground hgA hstA
  obtain ⟨rB, hstB, hHB, -⟩ := step_of_skelReplay hfull' hopB' hA2
  obtain ⟨tB, uB, htB, huB, hevB⟩ := opStep_sample_fresh hgA' hstB
  have hαA : α₀ = challengeOf uA := by
    rw [show off + q + 5 = mA + 1 by omega, hHA, hevA] at hα₀
    exact (Option.some.inj hα₀).symm
  have hβB : β₀ = challengeOf uB := by
    rw [show off + q + 6 = mA + 2 by omega, hHB, hevB] at hβ₀
    exact (Option.some.inj hβ₀).symm
  -- Every proof of work passes on the true replay.
  obtain ⟨hist, hafter, hsk⟩ := skelReplay_of_replayU (lookF ℓ) _ s0 [] hrep
  have hfits := fits_leanVmProgramCut bc pd hafter
  have hsk' := hsk _ hfits
  have hPow := powOk_of_replayU _ s0 [] hist _ hrep hfits hsk'
  have hpowA : powOk (opBits (.grind Whir.foldGrindingBits)) (Common.Keccak.lane uA 2) = true := by
    rw [← hc1]
    exact grindPass_of_powOk hPow hA hopG n rest c hts hgr hcA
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
      (D'.rounds ((hs ++ hb).take mA) g) (challengeOf uA) (challengeOf uB) := by
    rw [← hroundsEq mA (by omega), ← roundBad_take, ← hαA, ← hβB]
    exact hbad
  -- The chain starts at the seed's answer.
  obtain ⟨i₀, hout⟩ : ∃ i₀, OutAt ℓ i₀ s0.sponge.state := by
    rw [leanVmSeed_run_option] at hseed
    obtain ⟨dg, -, hsd⟩ := Option.bind_eq_some_iff.mp hseed
    obtain ⟨i₀, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ seed₀).mp hsd
    exact ⟨i₀, hi, _, hei⟩
  -- The target of the round's proof of work, and of its `β`.
  have hα : ∀ xm, xm ∈ skelIn (lookF ℓ) (D'.sk.take mA) [] s0 ++
      opPreIn (.grind Whir.foldGrindingBits) sA ++ [tA] → lookF ℓ₀ xm = none →
      HitPastG (GrindTargetHit (fun ℓ' i ↦ D'.target D (wordsOf ℓ₀ u) ℓ' i)) ℓ₀.length ℓ :=
    fun xm hxm hmiss ↦ hitPast_of_skTarget hf hpre hfull' hout hopG hA htA huA hxm hmiss
      (D'.badA D (wordsOf ℓ₀ u) g) hpowA
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hbadT⟩)
      _ (g, false) fun ℓ' _ ↦ by
        simp only [NBData.target, show D'.kn ≤ g from hkn, ↓reduceIte, hq', Option.bind_some]
        rfl
  have hopB'' : D'.sk[mA + 1 + 1]? = some .sample := hopB'
  have hβ : g = D'.kn → ∀ xm, xm ∈ skelIn (lookF ℓ) (D'.sk.take (mA + 1 + 1)) [] s0 ++
      opPreIn .sample rA.2 ++ [tB] → lookF ℓ₀ xm = none →
      HitPastG (GrindTargetHit (fun ℓ' i ↦ D'.target D (wordsOf ℓ₀ u) ℓ' i)) ℓ₀.length ℓ := by
    intro hgk xm hxm hmiss
    obtain ⟨s₂, hT2⟩ := skelReplay_take_of hfull' (m := mA + 1 + 1) (by omega)
    rw [hA2] at hT2
    have hh₂ := (Prod.mk.inj (Option.some.inj hT2)).1
    have hbadB : RoundBad D D'.codes (wordsOf ℓ₀ u) t 0 g
        (D'.rounds ((hs ++ hb).take (mA + 1 + 1)) g)
        (alphaAt ((hs ++ hb).take (mA + 1 + 1)) (D'.off + q + 5)) (challengeOf uB) := by
      have hal : alphaAt ((hs ++ hb).take (mA + 1 + 1)) (D'.off + q + 5) = α₀ := by
        have hlt5 : D'.off + q + 5 < mA + 1 + 1 := by omega
        rw [alphaAt, List.getElem?_take]
        simp only [hlt5, ↓reduceIte]
        rw [show D'.off + q + 5 = mA + 1 by omega, hHA, hevA, hαA]
        rfl
      rw [hal, ← hroundsEq (mA + 1 + 1) (by omega), ← roundBad_take, ← hβB]
      exact hbad
    refine hitPast_of_skTarget hf hpre hfull' hout hopB'' hA2 htB huB hxm hmiss
      (D'.badB D (wordsOf ℓ₀ u) g q) (by simp [opBits, powOk, Nat.mod_one]) ?_ _ (g, true) fun ℓ' _ ↦ ?_
    · rw [hh₂]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadB⟩
    · simp only [NBData.target, hgk, ↓reduceIte]
      rw [← hgk, hq', Option.bind_some, show D'.off + q + 6 = mA + 1 + 1 by omega]
  -- Where the replay over `ℓ₀` stops.
  obtain ⟨k, hk, -, hns, hst0⟩ := replayUpToS_spec hF h₁ ha h₂
  rw [hu] at hk
  have hkk : u.known = k := by rw [Option.some.inj hk]
  set headLen := (skBodyHead u.sizes.1 u.sizes.2).length with hhead
  have hknv : u.knownRounds = levelsKnown u.sizes.1.stackLog 0 0 config (k - headLen) := by
    simp only [UpTo.knownRounds, bodyKnown, hc, hkk]
    rfl
  have hkbound : k < headLen + q + 7 := by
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
    rcases lt_trichotomy (skSizes.length + k) mA with hlt | heq | hgt
    · exact hα xm (List.mem_append_left _ (List.mem_append_left _
        (opIn_subset_skelIn_take hpre₂ hopst hlt hxm))) hmiss
    · rw [heq] at hpre₂ hopst
      rw [hopG] at hopst
      obtain rfl := (Option.some.inj hopst).symm
      rw [hA] at hpre₂
      obtain rfl := (Prod.mk.inj (Option.some.inj hpre₂)).2
      rw [opIn_eq_of_chalIn htA] at hxm
      rcases List.mem_append.mp hxm with h | h
      · exact hα xm (List.mem_append_left _ (List.mem_append_right _ h)) hmiss
      · exact hα xm (List.mem_append_right _ h) hmiss
    · rcases (show skSizes.length + k = mA + 1 ∨ skSizes.length + k = mA + 1 + 1 by omega)
        with h1 | h2
      · exfalso
        rw [h1] at hpre₂ hopst
        rw [hopA'] at hopst
        obtain rfl := (Option.some.inj hopst).symm
        rw [hA1] at hpre₂
        have hs22 := (Prod.mk.inj (Option.some.inj hpre₂)).2
        have hstuck := skelReplayUpTo_stuck (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁ hop₀
        rw [← hs22] at hstuck
        exact opStep_sample_ground_some hgA hstuck
      · have hgk : g = D'.kn := by
          refine le_antisymm ?_ hkn
          rcases Nat.eq_zero_or_pos g with hg0 | hgpos
          · omega
          have hgR : g - 1 < D'.starts.length := by
            have := (List.getElem?_eq_some_iff.mp hq').1
            omega
          obtain ⟨q', hq''⟩ : ∃ q', D'.starts[g - 1]? = some q' :=
            ⟨_, List.getElem?_eq_getElem hgR⟩
          have hsep := roundStarts_sep _ 0 0 config (g - 1) g q' q hq'' hq (by omega)
          have := (lt_levelsKnown_iff _ 0 0 config (k - headLen) (g - 1) q' hq'').mpr
            (by omega)
          rw [← hknv] at this
          show g ≤ u.knownRounds
          omega
        rw [h2] at hpre₂ hopst
        rw [hopB''] at hopst
        obtain rfl := (Option.some.inj hopst).symm
        rw [hA2] at hpre₂
        rw [← (Prod.mk.inj (Option.some.inj hpre₂)).2, opIn_eq_of_chalIn htB] at hxm
        exact hβ hgk xm (List.mem_append_right _ (by simpa [opPreIn] using hxm)) hmiss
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
    exact hα xm (List.mem_append_left _ (List.mem_append_left _
      (opIn_subset_skelIn_take hpre₀ hop₀' (by omega) hxm))) hmiss

/-! ## The bound -/

/-- **The data's facts**: the start state of the seed, the replay, its trace and ladder. -/
theorem nbData_spec {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    decBody d.u.sizes.1 d.u.sizes.2 d.u.body = some d.t ∧
      Whir.ladder d.u.sizes.1.stackLog d.u.sizes.2 = some d.config := by
  unfold nbData at hd
  obtain ⟨seed, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  exact ⟨ht, hc⟩

/-- A round's list at its threshold is at most its bound. -/
theorem card_tlist_cap {μ R : ℕ} (hadm : Whir.Admissible μ R) (i j m : ℕ)
    (Q : (Fin (m + 1) → Bool) → Fin (codesOf μ R i).n → E) (hi : i < (levelsOf μ R).length)
    (hj : j < (codesOf μ R i).ℓ) :
    (tlist (codesOf μ R i).dom Q ((codesOf μ R i).thr (j + 1) - 1) (codesOf μ R i).deg).card ≤
      roundList (codesOf μ R i) j := by
  refine (card_le_card fun U hU ↦ ?_).trans (card_tlist_round_le hadm hi j Q)
  obtain ⟨h1, h2⟩ := (mem_tlist _ _ _ _ _).mp hU
  refine (mem_tlist _ _ _ _ _).mpr ⟨h1, le_trans ?_ h2⟩
  simp only [LevelCode.thr]
  omega

/-- **The bad sets are at most the rounds' lists.** -/
theorem card_bad_le {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) (D : NearDecoder) (cs : List (ℕ × ℕ × Word)) (g q : ℕ)
    (h : List Ev) :
    (d.badA D cs g h).card ≤ d.cap g ∧ (d.badB D cs g q h).card ≤ d.cap g := by
  obtain ⟨hadm, hlen, hsh, -⟩ := nbData_shape hd
  have hcap : ∀ i j m (Q : (Fin (m + 1) → Bool) → Fin (d.codes i).n → E), i < d.config.length →
      j < (d.codes i).ℓ →
      (tlist (d.codes i).dom Q ((d.codes i).thr (j + 1) - 1) (d.codes i).deg).card ≤
        roundList (d.codes i) j := fun i j m Q hi hj ↦
    card_tlist_cap hadm i j m Q (by rw [← hlen]; exact hi) hj
  exact ⟨card_roundBadA_le hcap d.t 0 g _ hsh, card_roundBadB_le hcap _ d.t 0 g _ hsh⟩

/-- The targets of the logged experiment's adversary output `p`. -/
noncomputable def nbTargets {α : Type} (D : NearDecoder) (bc : α → List K) (pd : α → Digest256)
    (π : α → Proof) (p : α × Log) (ℓ : Log) (i : ℕ × Bool) : Option GrindTarget :=
  (nbData (bc p.1) (pd p.1) (π p.1) p.2).bind fun d ↦ d.target D (wordsOf p.2 d.u) ℓ i

/-- Their indices. -/
noncomputable def nbIndices {α : Type} (bc : α → List K) (pd : α → Digest256) (π : α → Proof)
    (p : α × Log) : Finset (ℕ × Bool) :=
  match nbData (bc p.1) (pd p.1) (π p.1) p.2 with
  | some d => range d.starts.length ×ˢ univ
  | none => ∅

/-- Their weights. -/
noncomputable def nbWeights {α : Type} (bc : α → List K) (pd : α → Digest256) (π : α → Proof)
    (p : α × Log) (i : ℕ × Bool) : ℝ≥0∞ :=
  match nbData (bc p.1) (pd p.1) (π p.1) p.2 with
  | some d => d.weight i
  | none => 0

/-- **A lifted round is bad with probability at most `liftError`**: in the logged experiment,
the probability that the verifier's log does not extend the adversary's, or that, without
failure, a lifted round of the true trace is bad, is at most `Pcs.Whir.Sound.liftError`. -/
theorem prEvent_logged2_noBadOK_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (D : NearDecoder) (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail leanVmSeeds w.2.2 ∧ ¬ NoBadOK D (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 w.2.2)] ≤
      Pcs.Whir.Sound.liftError := by
  classical
  have hT : ∀ p ℓ e i g, p.2 <+: ℓ → nbTargets D bc pd π p ℓ i = some g →
      nbTargets D bc pd π p (ℓ ++ [e]) i = some g := by
    intro p ℓ e i g _ h
    unfold nbTargets at h ⊢
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hd, Option.bind_some]
    obtain ⟨g', b⟩ := i
    cases b <;> simp only [NBData.target] at h ⊢ <;> split_ifs at h ⊢ <;>
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h <;> rw [hq, Option.bind_some] <;>
      exact skTarget_mono (fun x v hx ↦ lookF_append_of_some hx _) h
  have hJ : ∀ p ℓ i g, p.2 <+: ℓ → nbTargets D bc pd π p ℓ i = some g →
      i ∈ nbIndices bc pd π p := by
    intro p ℓ i g _ h
    unfold nbTargets at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbIndices, hd]
    obtain ⟨g', b⟩ := i
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_univ _⟩
    cases b <;> simp only [NBData.target] at h <;> split_ifs at h <;>
      obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp h <;>
      exact (List.getElem?_eq_some_iff.mp hq).1
  have hε : ∀ p ℓ i g, p.2 <+: ℓ → nbTargets D bc pd π p ℓ i = some g →
      2⁻¹ ^ min g.bits 64 * g.bad.card * 2⁻¹ ^ 128 ≤ nbWeights bc pd π p i := by
    intro p ℓ i g _ h
    unfold nbTargets at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbWeights, hd]
    obtain ⟨hdec, hc⟩ := nbData_spec hd
    obtain ⟨g', b⟩ := i
    cases b <;> simp only [NBData.target] at h <;> split_ifs at h with hk <;>
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h <;>
      obtain ⟨⟨hopG, -, hopB⟩, hcard⟩ := And.intro (sk_ops hc rfl hq)
        (card_bad_le hd D (wordsOf p.2 d.u) g' q) <;>
      unfold skTarget at h <;>
      obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h <;>
      obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h <;>
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h
    · rw [hopG] at hop
      obtain rfl := Option.some.inj hop
      simp only [NBData.weight, hk, ↓reduceIte, opBits, Whir.foldGrindingBits]
      rw [show min 7 64 = 7 from rfl]
      gcongr
      exact_mod_cast (hcard r.1).1
    · rw [hopB] at hop
      obtain rfl := Option.some.inj hop
      simp only [NBData.weight, hk, ↓reduceIte, opBits, Nat.zero_min, pow_zero, one_mul]
      gcongr
      rw [← hk]
      exact_mod_cast (hcard r.1).2
  have hB : ∀ p, ∑ i ∈ nbIndices bc pd π p, nbWeights bc pd π p i ≤ Pcs.Whir.Sound.liftError := by
    intro p
    rcases hd : nbData (bc p.1) (pd p.1) (π p.1) p.2 with _ | d
    · simp [nbIndices, hd]
    · simp only [nbIndices, nbWeights, hd]
      exact sum_weight_le hd
  refine (prEvent_mono_of_support _ _ _ fun w _ h ↦ ?_).trans
    (prEvent_logged2_grindTargetsOn_le A V QV hV (nbIndices bc pd π) (nbTargets D bc pd π) hT hJ
      (nbWeights bc pd π) hε Pcs.Whir.Sound.liftError hB)
  rcases h with h | ⟨hf, hnb⟩
  · exact Or.inl h
  by_cases hpre : w.1.2 <+: w.2.2
  swap
  · exact Or.inl hpre
  right
  simp only [NoBadOK, not_forall] at hnb
  obtain ⟨u, seed, a, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  have hF : ∀ x v, lookF w.1.2 x = some v → lookF w.2.2 x = some v := by
    obtain ⟨ℓ₁, h⟩ := hpre
    rw [← h]
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  unfold extractorReplay at hx
  obtain ⟨seed₀, hseed₀, hx⟩ := Option.bind_eq_some_iff.mp hx
  have hss : seed₀ = seed := by
    obtain ⟨ℓ₁, h⟩ := hpre
    rw [← h, seed_run_append hseed₀ ℓ₁] at hseed
    exact Option.some.inj hseed
  subst hss
  obtain ⟨u', t, hu', hsz, -, ht, -⟩ := replayUpToS_cut hF hrep
  rw [hx] at hu'
  cases hu'
  subst hsz
  have ht' := ht
  unfold decBody decWhirCut at ht'
  obtain ⟨config, hc, -⟩ := Option.bind_eq_some_iff.mp ht'
  have hd : nbData (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 =
      some ⟨startState (π w.1.1) seed₀, u, t, config⟩ := by
    simp only [nbData, hseed₀, Option.bind_some, hx, ht, hc, Option.map_some]
  have hTd : nbTargets D bc pd π w.1 = fun ℓ' i ↦
      (⟨startState (π w.1.1) seed₀, u, t, config⟩ : NBData).target D (wordsOf w.1.2 u) ℓ' i := by
    funext ℓ' i
    simp only [nbTargets, hd, Option.bind_some]
  rw [hTd]
  exact hitPast_of_not_noBad D hf hpre hd hseed hrep hnb

end
end LeanVM.Protocol.EndToEnd.Sound
