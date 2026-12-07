module

public import LeanVM.Protocol.Extraction.AS.Fast.FinishL
public import LeanVM.Protocol.Extraction.AS.Fast.UpTo
public import LeanVM.Protocol.Extraction.AS.Fast.HashIndex
public import LeanVM.Protocol.Extraction.AS.TopL
public import LeanVM.Protocol.Extraction.AS.Fast.ReplayF0

/-!
# The extractor with lifted rounds, fast form

`extractML` (`AS/TopL.lean`) with every table in one dictionary: the first forward answers in
table `tagHash` (`fwdHStepD`), the transcript's replay booking its `F` answers in `tagFwd`
(`replayF0D`), the seed (`seedHD`: the bytecode's digest through the first forward answers, the
seed's permutation through the `F` answers), the cut verifier's replay up to the stuck
point and the rest read without the sponge on the lite layout (`upToF`: `skelReplayUpToD`,
`skelBlindD`, the known rounds from the body skeleton's length, `bodyKnownS`), the body's trace
(`decBodyL`), and the finish (`finishFL`).

**`extractFL_eq`**: from `Dict.empty`, the fast extractor is `extractML`.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Fast
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Ram Common
open LeanVM.Prover (hatTable)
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

end LeanVM.Extraction.AS.Direct
