/-
  LeanVM.Protocol.Compile.Rom.Replay

  The replay of a verifier program: the extracted run without commitments' words and with openings
  returned unverified, under partial permutation answers, and the permutation inputs it makes.
-/

module

public import LeanVM.Protocol.Compile.Rom.History
public import LeanVM.Protocol.Extraction.Skip

/-!
# The replay

The agreement-set extractor reads the challenges of an accepted run off the adversary's
permutation queries. It needs no hash: commitments are absorbed as their roots, and openings,
which the sponge never absorbs, are read off the proof's bytes unverified (`skipOpening`).

* `replayU F p s`: `xrun` with the permutation answered by `F`, without the history, the
  commitments' words or the openings' authentication; it records nothing (`Read`).
* `replayIn F p s`: the permutation inputs the replay makes, in order.
* `replayU_of_xrun`: where `xrun` returns, the replay returns the same value and state, nothing
  recorded.
* `replayU_congr`: answers that agree on the replay's inputs give the same replay.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

@[expose] public section

section Replay

variable (F : KeccakState → Option KeccakState)

/-- **The replay**: `xrun` with the permutation answered by `F`, the openings unverified, no
history, nothing recorded. -/
def replayU {α : Type} : VerifierProgram α → VerifierProgramState → Option (α × VerifierProgramState)
  | .ret a, s => some (a, s)
  | .fail, _ => none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => (absorb (m := Option) F s.sponge x dsObserve).bind fun sp ↦
      replayU (k x) { s with sponge := sp, proof := rest }
    | _, _ => none
  | .sample k, s => (squeeze (m := Option) F s.sponge).bind fun r ↦
      replayU (k r.1) { s with sponge := r.2 }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => (absorbNonce (m := Option) F s.sponge n).bind fun r ↦
      if powOk bits r.1 then replayU k { s with sponge := r.2, proof := rest } else none
    | _, _ => none
  | .commit height width row k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none => match takeScalar rest0 with
      | some (x1, rest) => (absorb (m := Option) F s.sponge x0 dsObserve).bind fun sp0 ↦
        (absorb (m := Option) F sp0 x1 dsObserve).bind fun sp1 ↦
        replayU k { s with sponge := sp1, proof := rest,
                           roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)] }
      | none => none
    | _, _ => none
  | .query i ps k, s => match s.roots[i]? with
    | some (_, height, width, row) => match skipOpening height width row ps s.proof with
      | some (rows, rest) => replayU (k rows) { s with proof := rest }
      | none => none
    | none => none

/-- The permutation inputs of absorbing a scalar: the waiting queue's, if it is full. -/
def absorbIn (sp : Sponge) : List KeccakState :=
  if sp.pending.length = rateScalars then [duplexInput sp] else []

/-- The permutation inputs of a squeeze: none if a grind's challenge waits. -/
def squeezeIn (sp : Sponge) : List KeccakState :=
  match sp.ground with
  | some _ => []
  | none => [duplexInput sp]

/-- **The replay's permutation inputs**, in order, up to where it stops. -/
def replayIn {α : Type} : VerifierProgram α → VerifierProgramState → List KeccakState
  | .ret _, _ => []
  | .fail, _ => []
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => absorbIn s.sponge ++
      match absorb (m := Option) F s.sponge x dsObserve with
      | some sp => replayIn (k x) { s with sponge := sp, proof := rest }
      | none => []
    | _, _ => []
  | .sample k, s => squeezeIn s.sponge ++
      match squeeze (m := Option) F s.sponge with
      | some r => replayIn (k r.1) { s with sponge := r.2 }
      | none => []
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => absorbIn s.sponge ++
      match absorb (m := Option) F s.sponge n dsPowNonce with
      | some sp => [duplexInput sp] ++
        match absorbNonce (m := Option) F s.sponge n with
        | some r => if powOk bits r.1 then replayIn k { s with sponge := r.2, proof := rest } else []
        | none => []
      | none => []
    | _, _ => []
  | .commit height width row k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none => match takeScalar rest0 with
      | some (x1, rest) => absorbIn s.sponge ++
        match absorb (m := Option) F s.sponge x0 dsObserve with
        | some sp0 => absorbIn sp0 ++
          match absorb (m := Option) F sp0 x1 dsObserve with
          | some sp1 =>
            replayIn k { s with sponge := sp1, proof := rest,
                                roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)] }
          | none => []
        | none => []
      | none => []
    | _, _ => []
  | .query i ps k, s => match s.roots[i]? with
    | some (_, height, width, row) => match skipOpening height width row ps s.proof with
      | some (rows, rest) => replayIn (k rows) { s with proof := rest }
      | none => []
    | none => []

/-! ## The sponge under agreeing answers -/

variable {F}

theorem absorb_congr {F' : KeccakState → Option KeccakState} {sp : Sponge} (x : E) (tag : ℕ)
    (h : ∀ y ∈ absorbIn sp, F' y = F y) :
    absorb (m := Option) F' sp x tag = absorb (m := Option) F sp x tag := by
  unfold absorb absorbIn at *
  split_ifs with hp
  · simp only [duplex, h (duplexInput sp) (by simp [hp])]
  · rfl

theorem squeeze_congr {F' : KeccakState → Option KeccakState} {sp : Sponge}
    (h : ∀ y ∈ squeezeIn sp, F' y = F y) :
    squeeze (m := Option) F' sp = squeeze (m := Option) F sp := by
  unfold squeeze squeezeIn at *
  split
  · rfl
  · rename_i hg
    simp only [hg] at h
    simp only [duplex, h (duplexInput sp) (by simp)]

theorem absorbNonce_congr {F' : KeccakState → Option KeccakState} {sp sp' : Sponge} (n : E)
    (habs : absorb (m := Option) F sp n dsPowNonce = some sp')
    (h : ∀ y ∈ absorbIn sp ++ [duplexInput sp'], F' y = F y) :
    absorbNonce (m := Option) F' sp n = absorbNonce (m := Option) F sp n := by
  unfold absorbNonce
  rw [absorb_congr n dsPowNonce fun y hy ↦ h y (List.mem_append_left _ hy)]
  simp only [bind, habs, Option.bind_some, duplex,
    h (duplexInput sp') (List.mem_append_right _ (List.mem_singleton_self _))]

/-! ## The replay of an extracted run -/

/-- Where the extracted run returns, the replay from the same state with any record returns the
same value and state, that record kept. -/
private theorem replayU_of_xrun_read (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) (read : Read) {a : α}
      {s' : VerifierProgramState} {hist : List Ev},
      xrun H F p s h = some (a, s', hist) →
        replayU F p { s with read := read } = some (a, { s' with read := read })
  | .ret a, s, h, read, _, _, _, hx => by
    simp only [xrun, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    rfl
  | .fail, s, h, read, _, _, _, hx => by simp [xrun] at hx
  | .read k, s, h, read, _, _, _, hx => by
    simp only [xrun] at hx
    simp only [replayU]
    split at hx
    · rename_i x rest hs hg
      simp only [hs, hg]
      obtain ⟨sp, hsp, hx⟩ := Option.bind_eq_some_iff.mp hx
      rw [hsp, Option.bind_some]
      exact replayU_of_xrun_read H F (k x) _ _ read hx
    · simp at hx
  | .sample k, s, h, read, _, _, _, hx => by
    simp only [xrun] at hx
    simp only [replayU]
    obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.mp hx
    rw [hr, Option.bind_some]
    exact replayU_of_xrun_read H F (k r.1) _ _ read hx
  | .grind bits k, s, h, read, _, _, _, hx => by
    simp only [xrun] at hx
    simp only [replayU]
    split at hx
    · rename_i n rest hs hg
      simp only [hs, hg]
      obtain ⟨r, hr, hx⟩ := Option.bind_eq_some_iff.mp hx
      rw [hr, Option.bind_some]
      split_ifs at hx ⊢ with hp
      exact replayU_of_xrun_read H F k _ _ read hx
    · simp at hx
  | .commit height width row k, s, h, read, _, _, _, hx => by
    simp only [xrun] at hx
    simp only [replayU]
    split at hx
    · rename_i x0 rest0 hs hg
      simp only [hs, hg]
      split at hx
      · rename_i x1 rest hs1
        simp only [hs1]
        obtain ⟨sp0, hsp0, hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨sp1, hsp1, hx⟩ := Option.bind_eq_some_iff.mp hx
        rw [hsp0, Option.bind_some, hsp1, Option.bind_some]
        exact replayU_of_xrun_read H F k _ _ read hx
      · simp at hx
    · simp at hx
  | .query i ps k, s, h, read, _, _, _, hx => by
    simp only [xrun] at hx
    simp only [replayU]
    split at hx
    · rename_i root height width row hr
      simp only [hr]
      split at hx
      · rename_i openings rest ho
        rw [skipOpening_of_openWithHash H ho]
        exact replayU_of_xrun_read H F (k _) _ _ read hx
      · simp at hx
    · simp at hx

/-- **Where the extracted run returns, the replay returns the same value and state**, nothing
recorded. -/
theorem replayU_of_xrun (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    {α : Type} (p : VerifierProgram α) (s : VerifierProgramState) (h : List Ev) {a : α}
    {s' : VerifierProgramState} {hist : List Ev} (hx : xrun H F p s h = some (a, s', hist)) :
    replayU F p s = some (a, { s' with read := s.read }) :=
  replayU_of_xrun_read H F p s h s.read hx

/-- **Answers that agree on the replay's inputs give the same replay.** -/
theorem replayU_congr {F F' : KeccakState → Option KeccakState} {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState),
      (∀ x ∈ replayIn F p s, F' x = F x) → replayU F' p s = replayU F p s
  | .ret _, _, _ => rfl
  | .fail, _, _ => rfl
  | .read k, s, h => by
    simp only [replayU, replayIn] at h ⊢
    split
    · rename_i x rest hs hg
      simp only [hs, hg] at h
      rw [absorb_congr x dsObserve fun y hy ↦ h y (List.mem_append_left _ hy)]
      rcases hsp : absorb (m := Option) F s.sponge x dsObserve with _ | sp
      · rfl
      · simp only [Option.bind_some]
        rw [hsp] at h
        exact replayU_congr (k x) _ fun y hy ↦ h y (List.mem_append_right _ hy)
    · rfl
  | .sample k, s, h => by
    simp only [replayU, replayIn] at h ⊢
    rw [squeeze_congr fun y hy ↦ h y (List.mem_append_left _ hy)]
    rcases hr : squeeze (m := Option) F s.sponge with _ | r
    · rfl
    · simp only [Option.bind_some]
      rw [hr] at h
      exact replayU_congr (k r.1) _ fun y hy ↦ h y (List.mem_append_right _ hy)
  | .grind bits k, s, h => by
    simp only [replayU, replayIn] at h ⊢
    split
    · rename_i n rest hs hg
      simp only [hs, hg] at h
      rcases hsp : absorb (m := Option) F s.sponge n dsPowNonce with _ | sp
      · have : absorbNonce (m := Option) F' s.sponge n = none := by
          unfold absorbNonce
          rw [absorb_congr n dsPowNonce fun y hy ↦ h y (List.mem_append_left _ hy), hsp]
          rfl
        have h2 : absorbNonce (m := Option) F s.sponge n = none := by
          unfold absorbNonce; rw [hsp]; rfl
        simp only [this, h2, Option.bind_none]
      · rw [hsp] at h
        rw [absorbNonce_congr n hsp fun y hy ↦ by
          rcases List.mem_append.mp hy with hy | hy
          · exact h y (List.mem_append_left _ hy)
          · exact h y (List.mem_append_right _ (List.mem_append_left _ hy))]
        rcases hr : absorbNonce (m := Option) F s.sponge n with _ | r
        · rfl
        · simp only [Option.bind_some]
          rw [hr] at h
          split_ifs with hp
          · simp only [hp, ↓reduceIte] at h
            exact replayU_congr k _ fun y hy ↦
              h y (List.mem_append_right _ (List.mem_append_right _ hy))
          · rfl
    · rfl
  | .commit height width row k, s, h => by
    simp only [replayU, replayIn] at h ⊢
    split
    · rename_i x0 rest0 hs hg
      simp only [hs, hg] at h
      split
      · rename_i x1 rest hs1
        simp only [hs1] at h
        rw [absorb_congr x0 dsObserve fun y hy ↦ h y (List.mem_append_left _ hy)]
        rcases hsp0 : absorb (m := Option) F s.sponge x0 dsObserve with _ | sp0
        · rfl
        · simp only [Option.bind_some]
          simp only [hsp0] at h
          rw [absorb_congr x1 dsObserve fun y hy ↦
            h y (List.mem_append_right _ (List.mem_append_left _ hy))]
          rcases hsp1 : absorb (m := Option) F sp0 x1 dsObserve with _ | sp1
          · rfl
          · simp only [Option.bind_some]
            simp only [hsp1] at h
            exact replayU_congr k _ fun y hy ↦
              h y (List.mem_append_right _ (List.mem_append_right _ hy))
      · rfl
    · rfl
  | .query i ps k, s, h => by
    simp only [replayU, replayIn] at h ⊢
    split
    · rename_i root height width row hr
      simp only [hr] at h
      split
      · rename_i rows rest ho
        simp only [ho] at h
        exact replayU_congr (k rows) _ h
      · rfl
    · rfl

/-! ## Replays on more answers -/

theorem absorb_answered {sp sp' : Sponge} {x : E} {tag : ℕ}
    (h : absorb (m := Option) F sp x tag = some sp') : ∀ y ∈ absorbIn sp, ∃ v, F y = some v := by
  intro y hy
  unfold absorbIn at hy
  split_ifs at hy with hp
  · rw [List.mem_singleton] at hy
    subst hy
    rcases hF : F (duplexInput sp) with _ | v
    · simp [absorb, hp, duplex, hF, bind] at h
    · exact ⟨v, rfl⟩
  · simp at hy

theorem squeeze_answered {sp : Sponge} {r : E × Sponge} (h : squeeze (m := Option) F sp = some r) :
    ∀ y ∈ squeezeIn sp, ∃ v, F y = some v := by
  intro y hy
  unfold squeezeIn at hy
  split at hy
  · simp at hy
  · rename_i hg
    rw [List.mem_singleton] at hy
    subst hy
    rcases hF : F (duplexInput sp) with _ | v
    · simp [squeeze, hg, duplex, hF, bind] at h
    · exact ⟨v, rfl⟩

/-- **A returning replay's permutation inputs are answered.** -/
theorem replayU_answered {α : Type} :
    ∀ (p : VerifierProgram α) (s : VerifierProgramState) {r : α × VerifierProgramState},
      replayU F p s = some r → ∀ x ∈ replayIn F p s, ∃ v, F x = some v
  | .ret _, _, _, _ => fun _ hx ↦ by simp [replayIn] at hx
  | .fail, _, _, h => by simp [replayU] at h
  | .read k, s, _, h => by
    simp only [replayU] at h
    simp only [replayIn]
    split at h
    · obtain ⟨sp, hsp, h⟩ := Option.bind_eq_some_iff.mp h
      rw [hsp]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact absorb_answered hsp x hx
      · exact replayU_answered _ _ h x hx
    · simp at h
  | .sample k, s, _, h => by
    simp only [replayU] at h
    simp only [replayIn]
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hr]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact squeeze_answered hr x hx
    · exact replayU_answered _ _ h x hx
  | .grind bits k, s, _, h => by
    simp only [replayU] at h
    simp only [replayIn]
    split at h
    · rename_i n rest _ _
      obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with hp
      have hr' := hr
      simp only [absorbNonce, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hr'
      obtain ⟨sp1, hsp1, sp2, hsp2, -⟩ := hr'
      rw [hsp1]
      simp only [hr, hp, ↓reduceIte]
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact absorb_answered hsp1 x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [List.mem_singleton] at hx
        subst hx
        simp only [duplex, bind, Option.bind_eq_some_iff] at hsp2
        obtain ⟨v, hv, -⟩ := hsp2
        exact ⟨v, hv⟩
      · exact replayU_answered _ _ h x hx
    · simp at h
  | .commit height width row k, s, _, h => by
    simp only [replayU] at h
    simp only [replayIn]
    split at h
    · split at h
      · obtain ⟨sp0, hsp0, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨sp1, hsp1, h⟩ := Option.bind_eq_some_iff.mp h
        rw [hsp0]
        simp only [hsp1]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact absorb_answered hsp0 x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact absorb_answered hsp1 x hx
        · exact replayU_answered _ _ h x hx
      · simp at h
    · simp at h
  | .query i _ k, s, _, h => by
    simp only [replayU] at h
    simp only [replayIn]
    split at h
    · split at h
      · exact replayU_answered _ _ h
      · simp at h
    · simp at h

/-- **A replay returns the same on answers that extend its own.** -/
theorem replayU_mono {F' : KeccakState → Option KeccakState} {α : Type} {p : VerifierProgram α}
    {s : VerifierProgramState} {r : α × VerifierProgramState} (h : replayU F p s = some r)
    (hF : ∀ x v, F x = some v → F' x = some v) : replayU F' p s = some r := by
  rw [replayU_congr p s fun x hx ↦ ?_]
  · exact h
  · obtain ⟨v, hv⟩ := replayU_answered p s h x hx
    rw [hv, hF x v hv]

theorem absorb_mono {F' : KeccakState → Option KeccakState} {sp sp' : Sponge} {x : E} {tag : ℕ}
    (h : absorb (m := Option) F sp x tag = some sp') (hF : ∀ y v, F y = some v → F' y = some v) :
    absorb (m := Option) F' sp x tag = some sp' := by
  rw [absorb_congr x tag fun y hy ↦ ?_]
  · exact h
  · obtain ⟨v, hv⟩ := absorb_answered h y hy
    rw [hv, hF y v hv]

end Replay

end
end LeanVM.Protocol.Compile.Rom
