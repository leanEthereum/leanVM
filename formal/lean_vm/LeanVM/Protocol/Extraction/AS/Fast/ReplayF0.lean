module

public import LeanVM.Protocol.Extraction.AS.Fast.Forward
public import LeanVM.Protocol.Rpm.ExtractF
public import LeanVM.Protocol.Extraction.AS.Fast.Replay

/-!
# The transcript's `F` answers, in the dictionary

`RpmVcv.fwdF0` (the forward queries the simulator answers by querying `F`) on the dictionary's table
`tagFwd`, written by the transcript's replay as it goes: a forward query at an input no edge holds,
whose capacity's newest path extended by the block to the input pads no message (`booksD`), books
its answer (`f0StepD`) before the replay's step (`replayStepD`, together `replayF0StepD`).

* `Sim.congr`, `WF.congr`: the replay's simulation and invariant read only the replay's tables, so
  a write to another table keeps them; the replay with the bookings simulates `ReplayFast`
  (**`replayF0D_sim`**).
* `booksD_eq`: on a dictionary simulating the transcript's replay, `booksD` is `RpmVcv.answersByF`
  (`RpmVcv.answersByF_block`: a path's bytes are whole blocks, so the test is on the last block,
  `unpadLenP`).
* **`fwdD_replayF0D`**: from a dictionary whose replay tables and `tagFwd` are empty, `fwdD` of the
  replay is `RpmVcv.fwdF0`.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction.Fast Common

@[expose] public section

/-! ## The bookings -/

/-- **Whether the replay books a forward query at `x`**: no edge holds `x`, and the newest path of
`x`'s capacity, if any, extended by the block to `x`, pads no message. -/
def booksD (d : Dict) (x : KeccakState) : Bool :=
  d.get (tagKey tagIn (packState x)) == 0 &&
    (d.get (tagKey tagCap (capKey x)) == 0 ||
      (unpadLenP (d.get (nodeKey (d.get (tagKey tagCap (capKey x)) - 1) 0)) (packState x)).isNone)

/-- A forward query's booking into `tagFwd`. -/
def f0StepD (d : Dict) : PermutationQuery KeccakState × KeccakState → Dict
  | (.forward x, y) =>
    if booksD d x then d.set (tagKey tagFwd (packState x)) (packState y + 1) else d
  | (.inverse _, _) => d

/-- The replay's step after the booking. -/
def replayF0StepD (d : Dict) (n : ℕ) (q : PermutationQuery KeccakState × KeccakState) :
    Dict × ℕ :=
  replayStepD (f0StepD d q) n q

/-- **The transcript's replay with its `F` answers booked**, oldest query first. -/
def replayF0D : List (PermutationQuery KeccakState × KeccakState) → Dict → ℕ → Dict × ℕ
  | [], d, n => (d, n)
  | q :: qs, d, n =>
    match replayStepD (f0StepD d q) n q with
    | (d, n) => replayF0D qs d n

theorem replayF0D_cons (q : PermutationQuery KeccakState × KeccakState)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict) (n : ℕ) :
    replayF0D (q :: qs) d n = replayF0D qs (replayF0StepD d n q).1 (replayF0StepD d n q).2 := rfl

theorem replayF0D_append (L : List (PermutationQuery KeccakState × KeccakState))
    (q : PermutationQuery KeccakState × KeccakState) : ∀ (d : Dict) (n : ℕ),
    replayF0D (L ++ [q]) d n =
      replayF0StepD (replayF0D L d n).1 (replayF0D L d n).2 q := by
  induction L with
  | nil => intro d n; rfl
  | cons e L ih => intro d n; exact ih _ _

theorem keeps_f0StepD (d : Dict) (q : PermutationQuery KeccakState × KeccakState) :
    Keeps [tagFwd] d (f0StepD d q) := by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse z => exact Keeps.refl _ _
  | forward x =>
    simp only [f0StepD]
    split
    · exact Keeps.set (by decide) List.mem_cons_self _ _ _
    · exact Keeps.refl _ _

theorem keeps_replayF0D (T : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (n : ℕ) : Keeps (tagFwd :: replayTags) d (replayF0D T d n).1 := by
  induction T generalizing d n with
  | nil => exact Keeps.refl _ _
  | cons q T ih =>
    rw [replayF0D_cons]
    exact (((keeps_f0StepD d q).mono (by simp)).trans
      ((keeps_replayStepD _ n q).mono (by simp))).trans (ih _ _)

/-! ## The replay's tables -/

/-- Two dictionaries that agree on the replay's tables. -/
def SameReplay (d d' : Dict) : Prop := ∀ t ∈ replayTags, ∀ k, d'.get (tagKey t k) = d.get (tagKey t k)

theorem SameReplay.of_keeps {ts : List ℕ} {d d' : Dict} (h : Keeps ts d d')
    (hts : ∀ t ∈ ts, t < 256 ∧ t ∉ replayTags) : SameReplay d d' := fun t ht k ↦ by
  have h256 : t < 256 := by simp [replayTags, tagIn, tagOut, tagCap, tagNode] at ht; omega
  exact h t h256 (fun hm ↦ (hts t hm).2 ht) k

theorem SameReplay.nodeD {d d' : Dict} (h : SameReplay d d') : nodeD d' = nodeD d := by
  funext j
  simp only [LeanVM.Extraction.AS.Direct.nodeD, nodeKey, h tagNode (by simp)]

theorem SameReplay.view {d d' : Dict} (h : SameReplay d d') (B i : ℕ) :
    view d' B i = view d B i := by
  rw [Direct.view, Direct.view, h.nodeD, pathBytesD_of_nodeD h.nodeD]

theorem Sim.congr {B : ℕ} {τ : ReplayFast} {d d' : Dict} {n : ℕ} (hs : Sim B τ d n)
    (h : SameReplay d d') : Sim B τ d' n :=
  ⟨fun x ↦ by rw [hs.fwd, h tagIn (by simp)],
    fun y ↦ by rw [hs.inv, h tagOut (by simp)],
    fun s ↦ by simp only [hs.caps, capView, h tagCap (by simp), h.view],
    by rw [hs.paths, views, views, show view d' B = view d B from funext (h.view B)]⟩

theorem WF.congr {d d' : Dict} {n : ℕ} (hw : WF d n) (h : SameReplay d d') : WF d' n := by
  have hn := h.nodeD
  have hp : ∀ i, pathBytesD d' i [] = pathBytesD d i [] := fun i ↦ by
    rw [pathBytesD_of_nodeD hn]
  refine ⟨fun i h0 hi ↦ ?_, fun i hi ↦ ?_, fun k hk ↦ ?_, fun i hi j hj he ↦ ?_⟩
  · rw [hn, h tagIn (by simp)]; exact hw.node i h0 hi
  · rw [hn, hp]; exact hw.len i hi
  · rw [h tagCap (by simp)] at hk ⊢; rw [hn]; exact hw.cap k hk
  · rw [hp, hp] at he; exact hw.inj i hi j hj he

theorem sameReplay_f0StepD (d : Dict) (q : PermutationQuery KeccakState × KeccakState) :
    SameReplay d (f0StepD d q) :=
  SameReplay.of_keeps (keeps_f0StepD d q) fun t ht ↦ by
    simp only [List.mem_singleton] at ht; subst ht; decide

/-- **The replay with the bookings simulates `ReplayFast`'s**, keeping the invariant. -/
theorem replayF0D_sim {B : ℕ} (T : List (PermutationQuery KeccakState × KeccakState))
    {τ : ReplayFast} {d : Dict} {n : ℕ} (hs : Sim B τ d n) (hw : WF d n) :
    Sim B (T.foldl (ReplayFast.step B) τ) (replayF0D T d n).1 (replayF0D T d n).2 ∧
      WF (replayF0D T d n).1 (replayF0D T d n).2 := by
  induction T generalizing τ d n with
  | nil => exact ⟨hs, hw⟩
  | cons q T ih =>
    rw [List.foldl_cons, replayF0D_cons]
    have hs' := hs.congr (sameReplay_f0StepD d q)
    have hw' := hw.congr (sameReplay_f0StepD d q)
    exact ih (hs'.step hw' q) (hw'.step q)

/-! ## The bookings are the simulator's -/

/-- **The dictionary's booking is the simulator's**, on a dictionary simulating the replay `σ`
of whole blocks. -/
theorem booksD_eq {B : ℕ} {σ : TranscriptReplay} {τ : ReplayFast} {d : Dict} {n : ℕ}
    (hστ : ReplayFast.Sim B σ τ) (hs : Sim B τ d n)
    (hσ : ∀ p ∈ σ.spongePaths, p.2.length % rate = 0) (x : KeccakState) :
    booksD d x = RpmVcv.answersByF σ x := by
  rw [RpmVcv.answersByF_block hσ x]
  have hf : (Common.forwardLookup σ.edges x).isNone = (d.get (tagKey tagIn (packState x)) == 0) := by
    have h1 := hστ.fwd x
    rw [hs.fwd] at h1
    rw [← Option.not_isSome, ← h1, bne, Bool.not_not]
  have hc := hστ.caps (x.toList.drop 17)
  rw [hs.caps x, capView] at hc
  unfold booksD
  rw [hf]
  congr 1
  rcases hfd : σ.spongePaths.find? (fun p ↦ p.1.toList.drop 17 = x.toList.drop 17) with
    _ | ⟨s, bs⟩
  · rw [hfd] at hc ⊢
    by_cases h0 : d.get (tagKey tagCap (capKey x)) = 0
    · simp [h0]
    · simp [h0] at hc
  · rw [hfd] at hc ⊢
    by_cases h0 : d.get (tagKey tagCap (capKey x)) = 0
    · simp [h0] at hc
    · simp only [h0, ↓reduceIte, Option.map_some, Option.some.injEq, view, Prod.mk.injEq] at hc
      have hs' : s = (nodeD d (d.get (tagKey tagCap (capKey x)) - 1)).out := hc.1.symm
      have hb : (d.get (tagKey tagCap (capKey x)) == 0) = false := by simp [h0]
      rw [hb, Bool.false_or, unpadLenP_eq, unpackState_packState, Option.isNone_map,
        keccakUnpaddedFast_eq, hs']
      rfl

/-- The fold's replay and its paths' bytes, whole blocks. -/
theorem spongePaths_mod (T : List (PermutationQuery KeccakState × KeccakState)) :
    ∀ p ∈ (T.foldl TranscriptReplay.step ⟨[], [(Vector.replicate 25 0, [])]⟩).spongePaths,
      p.2.length % rate = 0 :=
  RpmVcv.spongePaths_length_mod T

/-- **The table answers as the transcript's `F` answers**, from a dictionary whose replay tables
and `tagFwd` are empty. -/
theorem fwdD_replayF0D (T : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    (hf : ∀ t ∈ replayTags, Fresh d t) (hF : Fresh d tagFwd) :
    fwdD (replayF0D T (replayInitD d).1 (replayInitD d).2).1 = RpmVcv.fwdF0 T := by
  suffices h : ∀ L : List (PermutationQuery KeccakState × KeccakState),
      Sim 0 (L.foldl (ReplayFast.step 0) ReplayFast.init)
        (replayF0D L (replayInitD d).1 (replayInitD d).2).1
        (replayF0D L (replayInitD d).1 (replayInitD d).2).2 ∧
      WF (replayF0D L (replayInitD d).1 (replayInitD d).2).1
        (replayF0D L (replayInitD d).1 (replayInitD d).2).2 ∧
      fwdD (replayF0D L (replayInitD d).1 (replayInitD d).2).1 = RpmVcv.fwdF0 L from (h T).2.2
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨Sim.init _ hf, WF.init hf, funext fun z ↦ ?_⟩
    have h0 : (replayInitD d).1.get (tagKey tagFwd (packState z)) = 0 := by
      rw [replayInitD, get_set_ne_tag _ (by decide) (by decide) (by decide)]
      exact hF _
    simp [replayF0D, fwdD, h0, RpmVcv.fwdF0]
  | append_singleton L q ih =>
    obtain ⟨hs, hw, hfw⟩ := ih
    rw [replayF0D_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize replayF0D L (replayInitD d).1 (replayInitD d).2 = r at hs hw hfw ⊢
    obtain ⟨dL, nL⟩ := r
    dsimp only at hs hw hfw ⊢
    have hs' := hs.congr (sameReplay_f0StepD dL q)
    have hw' := hw.congr (sameReplay_f0StepD dL q)
    refine ⟨hs'.step hw' q, hw'.step q, ?_⟩
    have hk : fwdD (replayF0StepD dL nL q).1 = fwdD (f0StepD dL q) := by
      funext z
      unfold replayF0StepD fwdD
      rw [keeps_replayStepD _ nL q tagFwd (by decide) (by decide)]
    rw [hk]
    obtain ⟨q, y⟩ := q
    cases q with
    | inverse w =>
      funext z
      rw [RpmVcv.fwdF0_append_inverse, ← hfw]
      rfl
    | forward x =>
      funext z
      rw [RpmVcv.fwdF0_append_forward, ← booksD_eq
        (ReplayFast.Sim.foldl L (ReplayFast.Sim.init 0)) hs (spongePaths_mod L) x]
      simp only [f0StepD]
      by_cases hb : booksD dL x
      · simp only [hb, ↓reduceIte, fwdD_set, Bool.true_and, decide_eq_true_eq]
        by_cases hxz : x = z
        · simp [hxz]
        · simp [hxz, hfw]
      · simp [hb, hfw]

end

end LeanVM.Extraction.AS.Direct
