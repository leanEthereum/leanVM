/-
  Guest.Functions.Common.Bytes

  A run of the verifier on a proof's bytes is a typed run on the scalars and the openings it
  records.
-/

module

import Guest.Functions.Common.Phase
import Snark.Rom.OpenPruned
public import Iop.RoundByRound.Prog
import Snark.Sponge.KeccakHash
import Common.KeccakLanes
public import Guest.Functions.Common.Typed
public import Spec.Iop.Sumcheck

/-!
# From the bytes to a typed run

* `openPhase_of_openWithHash`: an opening read off the bytes (`openWithHash`) is an opened phase.
* **`runTyped_of_run`**: a run on the bytes is a typed run on the scalars and the openings it
  records (`Read`), to the same value and sponge, whatever follows them.
* `NoCommitA`: a program with no `commit` and no `query`; its run on scalars' bytes
  (`streamBytes`) is its typed run on the scalars (`NoCommitA.run_streamBytes`,
  `NoCommitA.runProof_streamBytes`).
-/

@[expose] public section

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile
open Common.Transcript Iop Snark Snark.KeccakHash Snark.Rom
open Common Common.Parameters

variable (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)

/-- **An opening read off the bytes is an opened phase**, of the commitment's shape. -/
theorem openPhase_of_openWithHash {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {bytes rest : Bytes} {ops : List Opening}
    (h : openWithHash (m := Id) H root height width row ps bytes = some (ops, rest)) :
    Id.run (openPhaseWithHash (m := Id) H root height width row ps ops) =
      some (ops.map (·.leaf)) := by
  obtain ⟨⟨leafAt, pathAt, rfl⟩, -, hok⟩ := openWithHash_id H h
  have hidx : (ps.map fun q ↦ (⟨q, leafAt q, pathAt q⟩ : Opening)).map Opening.leafIndex = ps := by
    simp [Function.comp_def]
  refine openPhase_eq_leaves H (by simp) (fun o ho ↦ ?_) (fun k hk ho ↦ ?_) hidx
  · obtain ⟨words, -, hw⟩ := (hok o ho).1
    rw [hw]
    simp
  have := (hok _ (List.getElem_mem ho)).2
  simp only [List.getElem_map] at this ⊢
  exact this

/-- A `sample` runs the continuation on the challenge squeezed. -/
theorem runWithHash_sample {α : Type} (k : E → VerifierProgram α) (s : VerifierProgramState) :
    runWithHash (m := Id) H F (.sample k) s =
      runWithHash (m := Id) H F (k (squeeze (m := Id) F s.sponge).1)
        { s with sponge := (squeeze (m := Id) F s.sponge).2 } := rfl

/-- **A run on the bytes is a typed run on the scalars and the openings it records**, to the same
value, sponge and roots, whatever follows them. -/
theorem runTyped_of_run {α : Type} : ∀ (p : VerifierProgram α) (s : VerifierProgramState)
    (r : α × VerifierProgramState), runWithHash (m := Id) H F p s = some r →
    ∃ (xs : List E) (os : List (List Opening)),
      r.2.read.scalars = s.read.scalars ++ xs ∧ r.2.read.openings = s.read.openings ++ os ∧
      ∀ (rest : List E) (orest : List (List Opening)),
        runTyped (m := Id) H F p ⟨s.sponge, xs ++ rest, os ++ orest, s.roots⟩ =
          some (r.1, ⟨r.2.sponge, rest, orest, r.2.roots⟩) := by
  intro p
  induction p with
  | ret a =>
    intro s r h
    obtain rfl : (a, s) = r := Option.some.inj h
    exact ⟨[], [], by simp, by simp, fun _ _ ↦ rfl⟩
  | fail =>
    intro s r h
    simp [runWithHash, pure] at h
  | read k ih =>
    intro s r h
    obtain ⟨x, bytes, -, hg, h⟩ := (runWithHash_read_eq_some_iff H F k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih x _ r h
    refine ⟨x :: xs, os, by simpa using h1, h2, fun rest orest ↦ ?_⟩
    simp only [runTyped, List.cons_append, hg]
    exact hrun rest orest
  | sample k ih =>
    intro s r h
    exact ih _ _ r h
  | grind bits k ih =>
    intro s r h
    obtain ⟨n, bytes, -, hg, hp, h⟩ := (runWithHash_grind_eq_some_iff H F bits k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih _ r h
    refine ⟨n :: xs, os, by simpa using h1, h2, fun rest orest ↦ ?_⟩
    simp only [runTyped, List.cons_append, hg]
    change (if powOk bits (absorbNonce (m := Id) F s.sponge n).1 = true then _ else _) = _
    rw [ite_eq_left hp]
    exact hrun rest orest
  | commit height width row k ih =>
    intro s r h
    obtain ⟨x0, x1, b0, b1, -, -, hg, h⟩ :=
      (runWithHash_commit_eq_some_iff H F height width row k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih _ r h
    refine ⟨x0 :: x1 :: xs, os, by simpa using h1, h2, fun rest orest ↦ ?_⟩
    simp only [runTyped, List.cons_append, hg]
    exact hrun rest orest
  | query i ps k ih =>
    intro s r h
    obtain ⟨root, height, width, row, ops, bytes, hr, hop, h⟩ :=
      (runWithHash_query_eq_some_iff H F i ps k s r).mp h
    obtain ⟨xs, os, h1, h2, hrun⟩ := ih _ _ r h
    refine ⟨xs, ops :: os, h1, by simpa using h2, fun rest orest ↦ ?_⟩
    have hphase : openPhaseWithHash (m := Id) H root height width row ps ops =
        some (ops.map (·.leaf)) := openPhase_of_openWithHash H hop
    exact (runTyped_query_eq_some_iff H F i ps k _ _).mpr
      ⟨root, height, width, row, ops, os ++ orest, _, hr, rfl, hphase, hrun rest orest⟩

/-! ## Programs that read scalars only -/

/-- No `commit` and no `query` on any path (the recursion). -/
def NoCommitA {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, NoCommitA (k x)
  | .sample k => ∀ c, NoCommitA (k c)
  | .grind _ k => NoCommitA k
  | .commit _ _ _ _ => False
  | .query _ _ _ => False

theorem NoCommitA.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hp : NoCommitA p) (hf : ∀ a, NoCommitA (f a)) : NoCommitA (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun c ↦ ih c (hp c)
  | grind b k ih => exact ih hp
  | commit _ _ _ _ _ => exact hp.elim
  | query _ _ _ _ => exact hp.elim

theorem noCommitA_readE : NoCommitA VerifierProgram.readScalar := fun _ ↦ trivial

theorem noCommitA_sampleE : NoCommitA VerifierProgram.sampleChallenge := fun _ ↦ trivial

theorem noCommitA_grind (bits : ℕ) : NoCommitA (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> trivial

theorem noCommitA_readN : ∀ n, NoCommitA (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact NoCommitA.bind noCommitA_readE fun _ ↦ NoCommitA.bind (noCommitA_readN n) fun _ ↦ trivial

theorem noCommitA_require (c : Prop) [Decidable c] : NoCommitA (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split <;> trivial

theorem noCommitA_liftOption {α : Type} (o : Option α) : NoCommitA (Iop.liftOption o) := by
  cases o <;> trivial

/-- Following a program that reads scalars only leads to one. -/
theorem NoCommitA.after {α : Type} : ∀ (h : List Ev) {p q : VerifierProgram α}, NoCommitA p →
    p.after h = some q → NoCommitA q
  | [], p, q, hp, ha => by
    rw [show p.after [] = some p by cases p <;> rfl] at ha
    obtain rfl : p = q := Option.some.inj ha
    exact hp
  | e :: es, p, q, hp, ha => by
    cases p with
    | ret a => cases e <;> cases ha
    | fail => cases e <;> cases ha
    | read k =>
      cases e with
      | read x => exact NoCommitA.after es (hp x) ha
      | _ => cases ha
    | sample k =>
      cases e with
      | sample c => exact NoCommitA.after es (hp c) ha
      | _ => cases ha
    | grind b k =>
      cases e with
      | grind b' =>
        simp only [VerifierProgram.after] at ha
        split at ha
        · exact NoCommitA.after es (p := k) hp ha
        · cases ha
      | _ => cases ha
    | commit _ _ _ _ => exact hp.elim
    | query _ _ _ => exact hp.elim

/-- A program that reads scalars only commits nothing, so its rows fit. -/
theorem NoCommitA.rowsFit {α : Type} {P : VerifierProgram α} (hP : NoCommitA P) : RowsFit P :=
  fun h _ _ _ _ ha ↦ (hP.after h ha).elim

/-- The scalars' bytes, as a proof holds them. -/
def streamBytes (xs : List E) : Bytes := xs.flatMap E.toBytes

@[simp] theorem streamBytes_nil : streamBytes [] = [] := rfl

theorem streamBytes_cons (x : E) (xs : List E) :
    streamBytes (x :: xs) = E.toBytes x ++ streamBytes xs := List.flatMap_cons

theorem streamBytes_append (xs ys : List E) :
    streamBytes (xs ++ ys) = streamBytes xs ++ streamBytes ys := List.flatMap_append

theorem takeScalar_streamBytes_nil : takeScalar (streamBytes []) = none := rfl

theorem takeScalar_streamBytes_cons (x : E) (xs : List E) :
    takeScalar (streamBytes (x :: xs)) = some (x, streamBytes xs) :=
  takeScalar_toBytes_append x _

/-- A scalar's bytes read back, nothing after them. -/
theorem takeScalar_toBytes (x : E) : takeScalar (E.toBytes x) = some (x, []) := by
  have h := takeScalar_toBytes_append x []
  rwa [List.append_nil] at h

theorem streamBytes_isEmpty (xs : List E) : (streamBytes xs).isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have h : (K.toBytes (x.limb 0)).length = 8 := Common.KeccakHash.wordBytes_length _
    cases hb : K.toBytes (x.limb 0) with
    | nil => simp [hb] at h
    | cons b bs => simp [streamBytes, E.toBytes, hb]

/-- A typed run that reads scalars only keeps the openings and the roots. -/
theorem NoCommitA.runTyped_keeps {α : Type} : ∀ (p : VerifierProgram α), NoCommitA p →
    ∀ (st : TypedState) (a : α) (t : TypedState), runTyped (m := Id) H F p st = some (a, t) →
      t.openings = st.openings ∧ t.roots = st.roots := by
  intro p
  induction p with
  | ret b =>
    intro _ st a t h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  | fail => intro _ st a t h; cases h
  | read k ih =>
    intro hp st a t h
    simp only [runTyped] at h
    split at h
    · next x xs _ _ =>
      exact ih x (hp x)
        { st with sponge := Common.Transcript.absorb (m := Id) F st.sponge x dsObserve, stream := xs } a t h
    · cases h
  | sample k ih =>
    intro hp st a t h
    exact ih (squeeze (m := Id) F st.sponge).1 (hp _)
      { st with sponge := (squeeze (m := Id) F st.sponge).2 } a t h
  | grind bits k ih =>
    intro hp st a t h
    simp only [runTyped] at h
    split at h
    · next n xs _ _ =>
      change (if powOk bits (absorbNonce (m := Id) F st.sponge n).1 = true then _ else _) = _ at h
      split at h
      · exact ih hp
          { st with sponge := (absorbNonce (m := Id) F st.sponge n).2, stream := xs } a t h
      · cases h
    · cases h
  | commit _ _ _ _ _ => intro hp; exact hp.elim
  | query _ _ _ _ => intro hp; exact hp.elim

/-- **A run that reads scalars only, on their bytes, is the typed run on them.** -/
theorem NoCommitA.run_streamBytes {α : Type} : ∀ (p : VerifierProgram α), NoCommitA p →
    ∀ (sp : Sponge) (xs : List E) (os : List (List Opening)) (R R4 : List (Digest256 × ℕ × ℕ × ℕ)) (read : Read),
      (runWithHash (m := Id) H F p ⟨sp, streamBytes xs, R4, read⟩).map
          (fun r ↦ (r.1, r.2.sponge, r.2.proof)) =
        (runTyped (m := Id) H F p ⟨sp, xs, os, R⟩).map
          fun r ↦ (r.1, r.2.sponge, streamBytes r.2.stream) := by
  intro p
  induction p with
  | ret a => intro _ sp xs os R R4 read; rfl
  | fail => intro _ sp xs os R R4 read; rfl
  | read k ih =>
    intro hp sp xs os R R4 read
    obtain ⟨S0, P0, g⟩ := sp
    rcases xs with _ | ⟨x, xs⟩ <;> rcases g with _ | c
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_nil]; rfl
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_nil]; rfl
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_cons]
      exact ih x (hp x) _ xs os R R4 _
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_cons]; rfl
  | sample k ih =>
    intro hp sp xs os R R4 read
    exact ih _ (hp _) _ xs os R R4 read
  | grind bits k ih =>
    intro hp sp xs os R R4 read
    obtain ⟨S0, P0, g⟩ := sp
    rcases xs with _ | ⟨n, xs⟩ <;> rcases g with _ | c
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_nil]; rfl
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_nil]; rfl
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_cons]
      change Option.map _
          (if powOk bits (absorbNonce (m := Id) F ⟨S0, P0, none⟩ n).1 = true then _ else _) =
        Option.map _
          (if powOk bits (absorbNonce (m := Id) F ⟨S0, P0, none⟩ n).1 = true then _ else _)
      split
      · exact ih hp _ xs os R R4 _
      · rfl
    · simp only [runWithHash, runTyped, takeScalar_streamBytes_cons]; rfl
  | commit _ _ _ _ _ => intro hp; exact hp.elim
  | query _ _ _ _ => intro hp; exact hp.elim

/-- **A program that reads scalars only accepts their bytes exactly where its typed run accepts
them**, nothing left. -/
theorem NoCommitA.runProof_streamBytes {P : VerifierProgram Bool} (hp : NoCommitA P)
    (seed : KeccakState) (xs : List E) :
    Id.run (runProofWithHash (m := Id) H F P seed (streamBytes xs)) =
      (match runTyped (m := Id) H F P ⟨⟨seed, [], none⟩, xs, [], []⟩ with
        | some (true, s) => s.stream.isEmpty && s.openings.isEmpty
        | _ => false) := by
  have h := hp.run_streamBytes H F P ⟨seed, [], none⟩ xs [] [] [] {}
  have hk := hp.runTyped_keeps H F P ⟨⟨seed, [], none⟩, xs, [], []⟩
  simp only [runProofWithHash, Id.run]
  rcases hb : runWithHash (m := Id) H F P ⟨⟨seed, [], none⟩, streamBytes xs, [], {}⟩ with
      _ | ⟨b, s⟩ <;>
    rcases ht : runTyped (m := Id) H F P ⟨⟨seed, [], none⟩, xs, [], []⟩ with _ | ⟨b', t⟩ <;>
    rw [hb, ht] at h
  · rfl
  · cases h
  · cases h
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, hproof⟩ := h
    have hop := (hk b t ht).1
    cases b
    · rfl
    · show s.proof.isEmpty = (t.stream.isEmpty && t.openings.isEmpty)
      rw [hproof, streamBytes_isEmpty, hop]
      simp

end LeanVM.Guest.Functions

end
