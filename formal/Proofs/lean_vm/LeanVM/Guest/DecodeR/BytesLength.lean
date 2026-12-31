/-
  LeanVM.Guest.DecodeR.BytesLength

  The length of the bytes a typed run's walk gives.
-/

module

public import LeanVM.Guest.DecodeR.Bytes
import LeanVM.Protocol.OpenLength
import LeanVM.Guest.B1.Common.Phase
public import LeanVM.Protocol.KeccakHash

/-!
# The length of a child's proof

* `phasesBytes`: `8` bytes a leaf's word and `32` a sibling, over the phases' openings.
* **`length_skelBytes_le`**: the walk's bytes, front and back, along a typed run that returns are
  at most `24` a scalar the run read and `phasesBytes` of the phases it opened.
* **`length_decoderBytes_le`**: the same of `decoderBytes`.
-/

@[expose] public section

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Guest.B1

/-- The bytes of a phase's openings, each written whole: `8` a leaf's word, `32` a sibling. -/
def phaseBytes (phase : List Opening) : ℕ :=
  (phase.map fun o ↦ 8 * o.leaf.length + 32 * o.path.length).sum

/-- The bytes of the phases' openings. -/
def phasesBytes (os : List (List Opening)) : ℕ := (os.map phaseBytes).sum

theorem phasesBytes_cons (phase : List Opening) (os : List (List Opening)) :
    phasesBytes (phase :: os) = phaseBytes phase + phasesBytes os := by
  simp [phasesBytes]

theorem length_toBytes (x : E) : x.toBytes.length = 24 := by
  rw [E.toBytes, List.length_append, List.length_append,
    show (K.toBytes (x.limb 0)).length = 8 from wordBytes_length _,
    show (K.toBytes (x.limb 1)).length = 8 from wordBytes_length _,
    show (K.toBytes (x.limb 2)).length = 8 from wordBytes_length _]

/-- A phase of openings of one shape is at least `8 * width + 32 * height` bytes an opening. -/
theorem le_phaseBytes {width height : ℕ} : ∀ {phase : List Opening},
    (∀ o ∈ phase, o.leaf.length = width ∧ o.path.length = height) →
    phase.length * (8 * width + 32 * height) ≤ phaseBytes phase
  | [], _ => by simp
  | o :: phase, h => by
    have ho := h o List.mem_cons_self
    have ih := le_phaseBytes (phase := phase) fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')
    have hl := ho.1
    have hp := ho.2
    unfold phaseBytes at ih ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

section Run

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- **The walk's bytes along a typed run**: `24` a scalar the run read, and at most `phasesBytes`
of the phases it opened. -/
theorem length_skelBytes_le {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState)
    (sk : List Op) (cs : List E) (a : α) (st' : TypedState),
    runTyped (m := Id) H F p st = some (a, st') → Fits cs p (typedHist F p st) sk →
    (skelBytes H sk st.roots st.stream st.openings).1.length +
        (skelBytes H sk st.roots st.stream st.openings).2.length + 24 * st'.stream.length +
        phasesBytes st'.openings ≤ 24 * st.stream.length + phasesBytes st.openings := by
  induction p with
  | ret b0 =>
    intro st sk cs a st' h hf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [typedHist, Fits] at hf
    subst hf
    rw [skelBytes]
    simp
  | fail => intro st sk cs a st' h; cases h
  | read k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · simp only [typedHist, hs] at hf
      rcases sk with _ | ⟨op, sk⟩
      · rw [Fits] at hf; exact hf.elim
      · rw [Fits] at hf
        obtain ⟨hop, p', hp', hf⟩ := hf
        cases op <;> simp only [opFits] at hop
        simp only [VerifierProgram.after, Option.some.injEq] at hp'
        subst hp'
        have ih' : (skelBytes H sk st.roots xs st.openings).1.length +
            (skelBytes H sk st.roots xs st.openings).2.length + 24 * st'.stream.length +
            phasesBytes st'.openings ≤ 24 * xs.length + phasesBytes st.openings :=
          ih x _ sk _ a st' h hf
        rw [skelBytes]
        dsimp only
        rw [List.length_append, length_toBytes, List.length_cons]
        omega
    · cases h
  | sample k ih =>
    intro st sk cs a st' h hf
    simp only [typedHist] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      rw [skelBytes]
      exact ih (squeeze (m := Id) F st.sponge).1
        { st with sponge := (squeeze (m := Id) F st.sponge).2 } sk _ a st' h hf
  | grind bits k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨n, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · simp only [typedHist, hs] at hf
        rcases sk with _ | ⟨op, sk⟩
        · rw [Fits] at hf; exact hf.elim
        · rw [Fits] at hf
          obtain ⟨hop, p', hp', hf⟩ := hf
          cases op <;> simp only [opFits] at hop
          simp only [VerifierProgram.after, ↓reduceIte, Option.some.injEq] at hp'
          subst hp'
          have ih' : (skelBytes H sk st.roots xs st.openings).1.length +
              (skelBytes H sk st.roots xs st.openings).2.length +
              24 * st'.stream.length + phasesBytes st'.openings ≤
              24 * xs.length + phasesBytes st.openings := ih _ sk _ a st' h hf
          rw [skelBytes]
          dsimp only
          rw [List.length_append, length_toBytes, List.length_cons]
          omega
      · cases h
    · cases h
  | commit ht w k ih =>
    intro st sk cs a st' h hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    split_ifs at h
    simp only [typedHist, hs] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      obtain ⟨rfl, rfl⟩ := hop
      simp only [VerifierProgram.after, and_self, ↓reduceIte, Option.some.injEq] at hp'
      subst hp'
      have ih' : (skelBytes H sk (st.roots ++ [(digestFromHalves (x0, x1), ht, w)]) xs
          st.openings).1.length +
          (skelBytes H sk (st.roots ++ [(digestFromHalves (x0, x1), ht, w)]) xs
            st.openings).2.length + 24 * st'.stream.length + phasesBytes st'.openings ≤
          24 * xs.length + phasesBytes st.openings := ih _ sk _ a st' h hf
      rw [skelBytes]
      dsimp only
      rw [List.length_append, digestBytes_length, List.length_cons, List.length_cons]
      omega
  | query i ps k ih =>
    intro st sk cs a st' h hf
    obtain ⟨root, height, width, phase, restO, rows, hroot, hop, hphase, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    obtain ⟨hshape, -, -⟩ := openPhase_some H hphase
    have hrows : rows = phase.map (·.leaf) := by
      unfold openPhaseWithHash at hphase
      split_ifs at hphase
      change (if _ then _ else _) = _ at hphase
      split at hphase
      · exact (Option.some.inj hphase).symm
      · cases hphase
    subst hrows
    simp only [typedHist, hop] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hopf, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hopf
      obtain ⟨rfl, -⟩ := hopf
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      have ih' : (skelBytes H sk st.roots st.stream restO).1.length +
          (skelBytes H sk st.roots st.stream restO).2.length + 24 * st'.stream.length +
          phasesBytes st'.openings ≤ 24 * st.stream.length + phasesBytes restO :=
        ih _ _ sk _ a st' hrun hf
      have h1 := length_prunedOfOpenings_le H root height width phase fun o ho ↦
        (hshape o ho).1.le
      have h2 := le_phaseBytes hshape
      rw [hop, skelBytes, hroot]
      dsimp only
      rw [List.length_append, phasesBytes_cons]
      omega

end Run

/-! ## The deferring verifier -/

/-- **A child's proof is short**: where the deferring verifier's typed run on the scalars and the
openings accepts, the proof's bytes are at most `24` a scalar it read and the openings' bytes. -/
theorem length_decoderBytes_le {bytecode : List K} {iv publicInput : Digest256}
    {claim : BytecodeClaim} {xs : List E} {os : List (List Opening)} {st' : TypedState}
    (h : runTyped (m := Id) keccak256 keccakF1600
        (deferringVerifierProgram claim bytecode publicInput)
        ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, xs, os, []⟩ = some (true, st')) :
    (decoderBytes bytecode xs os).length ≤
      24 * (xs.length - st'.stream.length) + phasesBytes os := by
  have hafter := after_typedHist keccak256 keccakF1600 _ _ _ _ h
  obtain ⟨a, hdec, hfits⟩ := fits_deferringVerifierProgram claim bytecode publicInput hafter
  have htake := typedHist_take_reads keccakF1600 skSizes.length _ _ _ _
    (by simpa [skSizes] using hfits)
  rw [htake] at hdec
  have hsk : decoderSkel bytecode xs = skSizes ++ skBodyFull a.1 a.2 := by
    rw [decoderSkel, hdec]
  unfold decoderBytes
  rw [hsk, List.length_append]
  have := length_skelBytes_le keccak256 keccakF1600 _ _ _ _ _ _ h hfits
  dsimp only at this ⊢
  omega

end LeanVM.Guest.DecodeR

end
