module

public import Zkvm.Extraction.AgreementSet.Fast.FinishL
public import Zkvm.Extraction.AgreementSet.Fast.UpTo
public import Zkvm.Extraction.AgreementSet.Fast.HashIndex
public import Zkvm.Extraction.AgreementSet.TopL
public import Zkvm.Extraction.AgreementSet.Fast.Forward
public import Snark.Rpm.ExtractF
public import Zkvm.Extraction.AgreementSet.Fast.Replay
import Snark.Sponge.KeccakHash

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

namespace LeanVM.Extraction.AgreementSet.Direct

open Common.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Snark.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction.Fast Common
open Cost.Ram Common.Transcript Iop Snark Snark.Extraction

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
  simp only [LeanVM.Extraction.AgreementSet.Direct.nodeD, nodeKey, h tagNode (by simp)]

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

end LeanVM.Extraction.AgreementSet.Direct

/-!
# The extractor with lifted rounds, fast form

`extractML` (`AgreementSet/TopL.lean`) with every table in one dictionary: the first forward answers in
table `tagHash` (`fwdHStepD`), the transcript's replay booking its `F` answers in `tagFwd`
(`replayF0D`), the seed (`seedHD`: the bytecode's digest through the first forward answers, the
seed's permutation through the `F` answers), the cut verifier's replay up to the stuck
point and the rest read without the sponge on the lite layout (`upToF`: `skelReplayUpToD`,
`skelBlindD`, the known rounds from the body skeleton's length, `bodyKnownS`), the body's trace
(`decBodyL`), and the finish (`finishFL`).

**`extractFL_eq`**: from `Dict.empty`, the fast extractor is `extractML`.
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open Common.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open Common.KeccakHash Snark.KeccakHash LeanVM.Protocol.Verifier Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound Pcs.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Ram Common
open _root_.Pcs.Prover (hatTable)
open Cost.Ram Common.Transcript Iop Snark Snark.Extraction Pcs.Parameters
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The replay up to the stuck point, fast form**: the announced sizes' skeleton up to the stuck
point and its rest read without the sponge, the sizes, then the body's skeleton likewise, or, stuck
in the sizes, the whole body read without the sponge; the sizes, the body's history on values,
its known rounds and the roots. -/
def upToF (d : Dict) (bc : List K) (s : ReplayState) :
    Option ((LayoutLite × ℕ) × List EvP × ℕ × List (Digest256 × ℕ × ℕ × ℕ)) :=
  let u₁ := skelReplayUpToD d skSizes [] s
  match skelBlindD u₁.2.1 u₁.2.2.proof u₁.2.2.roots with
  | none => none
  | some b₁ =>
    match decSizesL bc (u₁.1 ++ b₁.1) with
    | none => none
    | some a =>
      let sk := skBodyL a.1 a.2
      match u₁.2.1 with
      | [] =>
        let u₂ := skelReplayUpToD d sk [] u₁.2.2
        match skelBlindD u₂.2.1 u₂.2.2.proof u₂.2.2.roots with
        | none => none
        | some b₂ => some (a, u₂.1 ++ b₂.1, bodyKnownS sk.length a.1.stackLog a.2 u₂.1.length, b₂.2.2)
      | _ :: _ =>
        match skelBlindD sk b₁.2.1 b₁.2.2 with
        | none => none
        | some b₂ => some (a, b₂.1, 0, b₂.2.2)

/-- **The transcript's first forward answers**, into table `tagHash`. -/
def fwdHIndexD : List (PermutationQuery KeccakState × KeccakState) → Dict → Dict
  | [], d => d
  | q :: qs, d => fwdHIndexD qs (fwdHStepD d q)

theorem fwdHIndexD_eq : ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict),
    fwdHIndexD qs d = qs.foldl fwdHStepD d
  | [], _ => rfl
  | q :: qs, d => fwdHIndexD_eq qs (fwdHStepD d q)

/-- **The extractor with lifted rounds, fast form**, its tables in `d`: the dictionary it leaves,
the execution. -/
def extractFDL (d : Dict) (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Dict × Option (Execution prog) :=
  let ht := hatTable
  let dc := derivConsts
  let kc := KConsts.std
  let d := fwdHIndexD qs d
  let bc := bytecodeWordsF prog
  match replayInitD d with
  | (d, n) =>
    match replayF0D qs d n with
    | (d, n) =>
      match seedHD d bc (publicInputDigest input) with
      | none => (d, none)
      | some seed =>
        match upToF d bc ⟨⟨seed, [], none⟩, π, []⟩ with
        | none => (d, none)
        | some u =>
          match decBodyL u.1.1 u.1.2 u.2.1 with
          | none => (d, none)
          | some tr => finishFL prog input ht dc kc d n u.2.2.1 u.1.1 u.1.2 tr u.2.2.2

/-- The sizes a replay up to the stuck point returns are those a history's checks admit. -/
theorem sizes_of_replayUpToS {F : KeccakState → Option KeccakState} {bc : List K}
    {s : VerifierProgramState} {u : UpTo} (h : replayUpToS F bc s = some u) :
    ∃ hist, decSizes bc hist = some u.sizes := by
  unfold replayUpToS at h
  obtain ⟨b₁, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨_, ha.trans ?_⟩
  split_ifs at h
  · obtain ⟨b₂, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  · obtain ⟨b₂, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem built_of_decSizes {bc : List K} {hist : List Ev} {a : Layout × ℕ}
    (h : decSizes bc hist = some a) : ∃ lm rows, buildLayout bc lm rows = some a.1 := by
  unfold decSizes at h
  obtain ⟨ann, -, h⟩ := Option.bind_eq_some_iff.mp h
  exact built_of_sizesOf h

theorem bodyKnown_zero {bc : List K} {lm : ℕ} {rows : List ℕ} {layout : Layout}
    (h : buildLayout bc lm rows = some layout) (ρ : ℕ) : bodyKnown layout ρ 0 = 0 := by
  rw [bodyKnown_built h]
  exact Nat.le_zero.mp (bodyKnownL_le _ ρ 0)

/-- **The fast replay up to the stuck point is the replay's**, on the lite layout and values. -/
theorem upToF_eq (d : Dict) (bc : List K) (s : VerifierProgramState) :
    upToF d bc (.of s) = (replayUpToS (fwdD d) bc s).map fun u ↦
      ((layoutLite u.sizes.1, u.sizes.2), u.body.map Ev.pair, u.knownRounds, u.roots) := by
  unfold upToF replayUpToS
  rw [skelReplayUpToD_eq]
  obtain ⟨h₁, sk₁, s₁⟩ := skelReplayUpTo (fwdD d) skSizes [] s
  simp only [upToD, ReplayState.of]
  rw [skelBlindD_eq]
  rcases skelBlind sk₁ s₁.proof s₁.roots with _ | ⟨hb₁, rest₁, roots₁⟩
  · rfl
  simp only [Option.map_some, Option.bind_some]
  rw [show h₁.map Ev.pair ++ hb₁.map Ev.pair = (h₁ ++ hb₁).map Ev.pair from
    (List.map_append ..).symm, decSizesL_eq, ← decSizes_eq]
  rcases ha : decSizes bc (h₁ ++ hb₁) with _ | a
  · rfl
  obtain ⟨lm, rows, hb⟩ := built_of_decSizes ha
  simp only [Option.map_some, Option.bind_some]
  rw [← skBody_built hb]
  cases sk₁ with
  | nil =>
    simp only [↓reduceIte]
    rw [show ({ sponge := s₁.sponge, proof := s₁.proof, roots := s₁.roots } : ReplayState) =
      ReplayState.of s₁ from rfl, skelReplayUpToD_eq]
    simp only [upToD]
    generalize skelReplayUpTo (fwdD d) (skBody a.1 a.2) [] s₁ = u₂
    obtain ⟨h₂, sk₂, s₂⟩ := u₂
    rw [skelBlindD_eq]
    dsimp only [ReplayState.of]
    rcases hbl : skelBlind sk₂ s₂.proof s₂.roots with _ | ⟨hb₂, rest₂, roots₂⟩
    · simp
    · simp [UpTo.knownRounds, skBody_built hb, bodyKnownS_eq, bodyKnown_built hb]
  | cons op rest =>
    simp only [reduceCtorEq, ↓reduceIte]
    rw [skelBlindD_eq]
    rcases hbl : skelBlind (skBody a.1 a.2) rest₁ roots₁ with _ | ⟨hb₂, rest₂, roots₂⟩
    · simp
    · simp [UpTo.knownRounds, bodyKnown_zero hb]

theorem keeps_foldl_fwdHStepD :
    ∀ (qs : List (PermutationQuery KeccakState × KeccakState)) (d : Dict),
      Keeps [tagHash] d (qs.foldl fwdHStepD d)
  | [], _ => Keeps.refl _ _
  | q :: qs, d => (keeps_fwdHStepD d q).trans (keeps_foldl_fwdHStepD qs _)

/-- **The fast extractor is `extractML`**, from the empty dictionary. -/
theorem extractFL_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    (extractFDL Dict.empty prog input qs π).2 = extractML prog input qs π := by
  have hH : fwdHD (qs.foldl fwdHStepD Dict.empty) = fwdF (fwdIndex qs) :=
    fwdHD_foldl qs fun _ ↦ rfl
  have hk₀ := keeps_foldl_fwdHStepD qs Dict.empty
  have hf₀ : ∀ t < 256, t ≠ tagHash → Fresh (qs.foldl fwdHStepD Dict.empty) t := fun t ht hn ↦
    hk₀.fresh ht (by simpa using hn) fun _ ↦ rfl
  have hfr : ∀ t ∈ replayTags, Fresh (qs.foldl fwdHStepD Dict.empty) t := fun t ht ↦
    hf₀ t (by simp [replayTags, tagIn, tagOut, tagCap, tagNode] at ht; omega)
      (by simp [replayTags, tagIn, tagOut, tagCap, tagNode] at ht; simp only [tagHash]; omega)
  set d₀ := qs.foldl fwdHStepD Dict.empty with hd₀
  have hF := fwdD_replayF0D qs hfr (hf₀ tagFwd (by decide) (by decide))
  have hS : ∀ B, Sim B (qs.foldl (ReplayFast.step B) ReplayFast.init)
      (replayF0D qs (replayInitD d₀).1 (replayInitD d₀).2).1
      (replayF0D qs (replayInitD d₀).1 (replayInitD d₀).2).2 := fun B ↦
    (replayF0D_sim qs (Sim.init B hfr) (WF.init hfr)).1
  have hW := (replayF0D_sim (B := 0) qs (Sim.init 0 hfr) (WF.init hfr)).2
  have hk₁ := (Keeps.set (ts := tagFwd :: replayTags) (by decide) (by simp) d₀ _ _).trans
    (keeps_replayF0D qs (replayInitD d₀).1 (replayInitD d₀).2)
  have hH' : fwdHD (replayF0D qs (replayInitD d₀).1 (replayInitD d₀).2).1 = fwdF (fwdIndex qs) := by
    rw [← hH]
    funext x
    unfold fwdHD
    rw [hk₁ tagHash (by decide) (by decide)]
  have hp := hk₁.fresh (t := tagPre) (by decide) (by decide) (hf₀ tagPre (by decide) (by decide))
  have hm := hk₁.fresh (t := tagMem) (by decide) (by decide) (hf₀ tagMem (by decide) (by decide))
  have hc := hk₁.fresh (t := tagCode) (by decide) (by decide) (hf₀ tagCode (by decide) (by decide))
  have hs : ∀ seed, (⟨⟨seed, [], none⟩, π, []⟩ : ReplayState) = .of (startState π seed) :=
    fun _ ↦ rfl
  unfold extractFDL extractML
  simp only [fwdHIndexD_eq, ← hd₀]
  generalize replayF0D qs (replayInitD d₀).1 (replayInitD d₀).2 = r at hF hS hW hH' hp hm hc
  obtain ⟨d, n⟩ := r
  dsimp only at hF hS hW hH' hp hm hc ⊢
  rw [seedHD_eq, hH', hF, bytecodeWordsF_eq]
  cases seedWithHash (keccak256With (m := Option) (fwdF (fwdIndex qs))) (RpmVcv.fwdF0 qs)
    (bytecodeWords prog) (publicInputDigest input) with
  | none => rfl
  | some seed =>
    simp only [Option.bind_some, hs seed, upToF_eq, hF]
    rcases hu : replayUpToS (RpmVcv.fwdF0 qs) (bytecodeWords prog) (startState π seed) with _ | u
    · rfl
    obtain ⟨hist, ha⟩ := sizes_of_replayUpToS hu
    obtain ⟨lm, rows, hb⟩ := built_of_decSizes ha
    have hadm : Whir.Admissible (layoutLite u.sizes.1).stackLog u.sizes.2 := by
      have h := admissible_of_decSizesL (bc := bytecodeWords prog) (h := hist.map Ev.pair)
        (a := (layoutLite u.sizes.1, u.sizes.2)) (by rw [decSizesL_eq, ← decSizes_eq, ha]; rfl)
      exact h
    simp only [Option.map_some, Option.bind_some]
    rw [← decBodyP_built hb, ← decBody_eq]
    cases decBody u.sizes.1 u.sizes.2 u.body with
    | none => rfl
    | some tr =>
      simp only [Option.bind_some]
      rw [finishFL_eq prog input qs hS hW hp hm hc _ _ _ _ _ hadm, finishLL_eq]

end

end LeanVM.Extraction.AgreementSet.Direct
