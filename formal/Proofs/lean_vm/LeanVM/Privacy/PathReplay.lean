module

public import LeanVM.Guest.B1.Common.Phase
public import LeanVM.Privacy.Paths

/-!
# Reading a full transcript from checked paths

A successful typed run supplies the scalars consumed at the front and one list
of paths per query phase. `decode` builds an accepting byte stream for the
same program, using only those reads. The initial scalar prefix is explicit so
a separate parser can check the eight size announcements of the fixed guest.
-/

@[expose] public section

namespace LeanVM.Privacy.Paths

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Guest.B1

variable {H : Bytes → Digest256} {F : KeccakState → KeccakState}

/-- Each phase is a checked list returned to its original query order. -/
def Routed (H : Bytes → Digest256) (phase : List Opening) : Prop :=
  ∃ root height width row paths ps, Checked H root height width row paths ∧
    ps.Perm (paths.map Opening.leafIndex) ∧ restore paths ps = phase

/-- The separately checked adjacent pairs suffice for the typed decoder. -/
theorem Routed.agrees {phase : List Opening} (h : Routed H phase) : PhaseAgrees H phase := by
  obtain ⟨_, _, _, _, _, _, hc, hp, rfl⟩ := h
  exact hc.phaseAgrees (hc.restore_perm hp)

private theorem phase_read {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} {rows : List (List K)}
    (h : openPhaseWithHash (m := Id) H root height width row ps phase = some rows)
    (hag : PhaseAgrees H phase) (rest : Bytes) :
    rows = phase.map Opening.leaf ∧
    openWithHash (m := Id) H root height width row ps
      (rest ++ prunedOfOpenings H root height row phase) = some (phase, rest) := by
  obtain ⟨hshape, hpos, hall⟩ := openPhase_some H h
  have hok : ∀ o ∈ phase,
      openOneWithHash (m := Id) H root height (width - row + row) o.leafIndex o = true := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    have hjp : j < ps.length := by rw [← hpos, List.length_map]; exact hj
    have hcheck := openAll_openOne H ps phase _ _ hall j hjp hj
    rwa [show ps[j] = phase[j].leafIndex by simp [← hpos]] at hcheck
  constructor
  · unfold openPhaseWithHash at h
    split_ifs at h
    change (if _ then _ else _) = _ at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · rw [← hpos]
    exact openWithHash_prunedOfOpenings H rest hok
      (fun o ho ↦ leafShaped_iff.mp (hshape o ho).1) hag

/-- The first `n` instructions in the verifier program read ordinary scalars. -/
def StartsWithReads {α : Type} : ℕ → VerifierProgram α → Prop
  | 0, _ => True
  | n + 1, .read k => ∀ x, StartsWithReads n (k x)
  | _ + 1, _ => False

/-- Appending a continuation cannot change an initial run of reads. -/
theorem StartsWithReads.bind {α β : Type} {n : ℕ} {p : VerifierProgram α}
    (h : StartsWithReads n p) (k : α → VerifierProgram β) : StartsWithReads n (p.bind k) := by
  induction n generalizing p with
  | zero => exact True.intro
  | succ n ih =>
    cases p <;> simp only [StartsWithReads] at h
    exact fun x ↦ ih (h x)

/-- A scalar list starts with one read per entry. -/
theorem startsWithReads_readScalars (n : ℕ) :
    StartsWithReads n (VerifierProgram.readScalars n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    exact fun x ↦ ih.bind fun xs ↦ .ret (x :: xs)

/-- From a successful typed run with consistent paths, construct proof bytes
read to exhaustion. A preceding run may already have recorded reads in `rd`.
The first `n` scalar encodings are the initial `n` typed entries in order. -/
theorem decode {α : Type} (p : VerifierProgram α) (s : TypedState) {a : α} {t : TypedState}
    (n : ℕ) (rd : Read) (hstart : StartsWithReads n p)
    (hr : runTyped (m := Id) H F p s = some (a, t))
    (hag : ∀ phase ∈ s.openings, PhaseAgrees H phase) :
    ∃ suffix endState, runWithHash (m := Id) H F p
        ⟨s.sponge, (s.stream.take n).flatMap E.toBytes ++ suffix, s.roots, rd⟩ =
        some (a, endState) ∧ endState.proof = [] := by
  induction p generalizing s n rd with
  | ret b =>
    cases n
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hr)
      exact ⟨[], _, rfl, rfl⟩
    · cases hstart
  | fail => cases hr
  | read k ih =>
    simp only [runTyped] at hr
    rcases hs : s.stream with _ | ⟨x, xs⟩ <;> rcases hg : s.sponge.ground with _ | g <;>
      simp only [hs, hg] at hr
    · cases hr
    · cases hr
    · have hmore : StartsWithReads (n - 1) (k x) := by
        cases n
        · exact True.intro
        · exact hstart x
      let s₁ := { s with sponge := absorb (m := Id) F s.sponge x dsObserve, stream := xs }
      obtain ⟨tail, last, hnext, hempty⟩ :=
        ih x s₁ _ { rd with scalars := rd.scalars ++ [x] } hmore hr hag
      let rest := (xs.take (n - 1)).flatMap E.toBytes ++ tail
      obtain ⟨suffix, hbytes⟩ : ∃ suffix, ((x :: xs).take n).flatMap E.toBytes ++ suffix =
          x.toBytes ++ rest := by
        cases n
        · exact ⟨_, rfl⟩
        · exact ⟨tail, by simp [rest]⟩
      refine ⟨suffix, last, ?_, hempty⟩
      rw [hbytes]
      exact (runWithHash_read_eq_some_iff H F k _ _).mpr
        ⟨x, rest, takeScalar_toBytes_append _ _, hg, hnext⟩
    · cases hr
  | sample k ih =>
    cases n
    · let draw := squeeze (m := Id) F s.sponge
      obtain ⟨tail, last, hnext, hempty⟩ :=
        ih draw.1 { s with sponge := draw.2 } 0 rd True.intro hr hag
      exact ⟨tail, last, hnext, hempty⟩
    · cases hstart
  | grind bits k ih =>
    cases n
    · simp only [runTyped] at hr
      rcases hs : s.stream with _ | ⟨nonce, xs⟩ <;> rcases hg : s.sponge.ground with _ | g <;>
        simp only [hs, hg] at hr
      · cases hr
      · cases hr
      · change (if _ then _ else _) = _ at hr
        split at hr
        · next hpow =>
          let s₁ := { s with
            sponge := (absorbNonce (m := Id) F s.sponge nonce).2, stream := xs }
          obtain ⟨tail, last, hnext, hempty⟩ :=
            ih s₁ 0 { rd with scalars := rd.scalars ++ [nonce] } True.intro hr hag
          exact ⟨nonce.toBytes ++ tail, last,
            (runWithHash_grind_eq_some_iff H F bits k _ _).mpr
              ⟨nonce, tail, takeScalar_toBytes_append _ _, hg, hpow, hnext⟩, hempty⟩
        · cases hr
      · cases hr
    · cases hstart
  | commit height width row k ih =>
    cases n
    · simp only [runTyped] at hr
      rcases hs : s.stream with _ | ⟨x, _ | ⟨y, xs⟩⟩ <;>
        rcases hg : s.sponge.ground with _ | g <;> simp only [hs, hg] at hr
      any_goals cases hr
      split_ifs at hr with hlimbs
      let root := digestFromHalves (x, y)
      let s₁ := { s with
        sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge x dsObserve) y dsObserve
        stream := xs, roots := s.roots ++ [(root, height, width, row)] }
      obtain ⟨tail, last, hnext, hempty⟩ :=
        ih s₁ 0 { rd with scalars := rd.scalars ++ [x, y] } True.intro hr hag
      refine ⟨digestBytes root ++ tail, last,
        (runWithHash_commit_eq_some_iff H F height width row k _ _).mpr
          ⟨root, tail, takeDigest_digestBytes_append _ _, hg, ?_⟩, hempty⟩
      rw [show digestHalves root = (x, y) from
        digestScalars_digestOfScalars (x, y) hlimbs.1 hlimbs.2]
      exact hnext
    · cases hstart
  | query i ps k ih =>
    cases n
    · obtain ⟨root, height, width, row, phase, os, rows, hroot, hos, hopen, hr'⟩ :=
        (runTyped_query_eq_some_iff H F i ps k _ _).mp hr
      rw [hos] at hag
      obtain ⟨tail, last, hnext, hempty⟩ := ih rows { s with openings := os } 0
        { rd with openings := rd.openings ++ [phase] } True.intro hr'
        (fun ph hm ↦ hag ph (List.mem_cons_of_mem _ hm))
      obtain ⟨rfl, hbytes⟩ := phase_read hopen (hag phase List.mem_cons_self) tail
      exact ⟨tail ++ prunedOfOpenings H root height row phase, last,
        (runWithHash_query_eq_some_iff H F i ps k _ _).mpr
          ⟨root, height, width, row, phase, tail, hroot, hbytes, hnext⟩, hempty⟩
    · cases hstart

end LeanVM.Privacy.Paths

end
