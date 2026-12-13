/-
  Guest.DecodeR.ChildBytes

  A child the deferring verifier's typed run accepts: its scalars and its proof's bytes are few.
-/

module

public import Guest.DecodeR.BytesLength
public import Guest.Child.Reads

/-!
# An accepted child's scalars and bytes

* `runTyped_reads`: a typed run of a program of `n` reads takes at most `n` scalars off its
  stream (`Child.run_reads`, for the typed run).
* **`typed_scalars_le`**: the deferring verifier's typed run takes at most
  `childStreamCap = 8192` scalars.
* **`length_childBytes_le`**: the proof's bytes of an accepted child are at most `16 * 8192` and
  its openings' bytes (`phasesBytes`).
-/

@[expose] public section

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Functions LeanVM.Guest.Child
open Common Common.Parameters
open Common.Transcript Iop

/-- **A typed run of a program of `n` reads takes at most `n` scalars.** -/
theorem runTyped_reads (H : Bytes → Digest256) (F : KeccakState → KeccakState) {α : Type} :
    ∀ {p : VerifierProgram α} {n : ℕ} {Q : α → Prop}, Reads p n Q →
      ∀ {st : TypedState} {a : α} {st' : TypedState},
        runTyped (m := Id) H F p st = some (a, st') →
          st.stream.length ≤ st'.stream.length + n := by
  intro p
  induction p with
  | ret b =>
    intro n Q _ st a st' h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Nat.le_add_right _ _
  | fail => intro n Q _ st a st' h; cases h
  | read k ih =>
    intro n Q hp st a st' h
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · have := ih x (hp.2 x) h
      have hn := hp.1
      simp only [List.length_cons] at this ⊢
      omega
    · cases h
  | sample k ih =>
    intro n Q hp st a st' h
    exact ih (squeeze (m := Id) F st.sponge).1 (hp.2 _)
      (st := { st with sponge := (squeeze (m := Id) F st.sponge).2 }) h
  | grind bits k ih =>
    intro n Q hp st a st' h
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · have := ih hp.2 h
        have hn := hp.1
        simp only [List.length_cons] at this ⊢
        omega
      · cases h
    · cases h
  | commit ht w r k ih =>
    intro n Q hp st a st' h
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    have := ih hp.2 h
    have hn := hp.1
    simp only [List.length_cons] at this ⊢
    omega
  | query i ps k ih =>
    intro n Q hp st a st' h
    obtain ⟨root, height, width, row, phase, restO, rows, -, -, -, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    exact ih rows (hp.2 rows) (st := { st with openings := restO }) hrun

variable {bytecode : List K} {iv publicInput : Digest256} {claim : BytecodeClaim} {xs : List E}
  {os : List (List Opening)} {st' : TypedState}

/-- **The deferring verifier's typed run takes at most `8192` scalars.** -/
theorem typed_scalars_le
    (h : runTyped (m := Id) keccak256 keccakF1600
        (deferringVerifierProgram claim bytecode publicInput)
        ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, xs, os, []⟩ = some (true, st')) :
    xs.length ≤ st'.stream.length + LeanVM.Guest.Coverage.childStreamCap := by
  have hP : Reads (deferringVerifierProgram claim bytecode publicInput) childReads
      fun _ ↦ True := by
    rw [deferredProgram_eq]
    exact Reads.seq (reads_verifyExecution _ (reads_claimedBytecodeValue claim) bytecode _)
      (fun _ _ ↦ trivial) le_rfl
  have h1 : xs.length ≤ st'.stream.length + childReads := runTyped_reads keccak256 keccakF1600 hP h
  have := childReads_le
  omega

/-- **An accepted child's proof is short**: at most `16` bytes each of `8192` scalars, and its
openings' bytes. -/
theorem length_childBytes_le
    (h : runTyped (m := Id) keccak256 keccakF1600
        (deferringVerifierProgram claim bytecode publicInput)
        ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, xs, os, []⟩ = some (true, st')) :
    (decoderBytes bytecode xs os).length ≤
      16 * LeanVM.Guest.Coverage.childStreamCap + phasesBytes os := by
  have h1 := length_decoderBytes_le h
  have h2 := typed_scalars_le h
  omega

end LeanVM.Guest.DecodeR

end
