/-
  LeanVM.Guest.LeanPcs.Decode

  A leanPCS proof, as bytes, from the scalars and the openings a typed run read.
-/

module

public import LeanVM.Guest.LeanPcs.Typed
public import LeanVM.Protocol.LeanPcs.OpenDecode

/-!
# From a typed run of leanPCS to the proof's bytes

A guest reads an opening proof as scalars and, per opening, one `Opening` per query; the verifier
reads bytes, the absorbed ones from the front and the openings from the back. `typedBytes` writes
the bytes along a typed run, as a front and a back: a read and a nonce are their 24 bytes and a
commitment's root its two scalars' 48, at the front; an opening is the next phase's pruned bytes
(`prunedOfOpenings`), at the back, before those of the openings read earlier.

* `Decoded`: what a front and a back are to a program: on the front, any bytes, then the back, the
  program runs to its value and leaves those bytes; one step at a time (`Decoded.ret`,
  `Decoded.read`, `Decoded.sample`, `Decoded.grind`, `Decoded.commit`, `Decoded.query`).
* **`run_typedBytes`**: where a typed run returns and its phases of openings agree (`PhaseAgrees`),
  the program runs to the same value on `typedBytes`.

`typedBytes` follows the program, so it computes the verifier's challenges. A decoder that must not
run the verifier walks a skeleton of the program instead, as leanVM's `DecodeR.skelBytes` does.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open LeanVM.Guest.B1 (LeafShaped leafShaped_iff)

variable (H : Bytes → Digest320) (F : KeccakState → KeccakState)

/-- **The proof's bytes along a typed run**, from the sponge, the scalars, the phases of openings
and the roots of a typed state: the front, read from its start, and the back, read from its
end. -/
def typedBytes {α : Type} : VerifierProgram α → TypedState → Bytes × Bytes
  | .ret _, _ => ([], [])
  | .fail, _ => ([], [])
  | .read k, s => match s.stream with
    | x :: xs =>
      (x.toBytes ++ (typedBytes (k x)
          { s with sponge := absorb (m := Id) F s.sponge x dsObserve, stream := xs }).1,
        (typedBytes (k x)
          { s with sponge := absorb (m := Id) F s.sponge x dsObserve, stream := xs }).2)
    | [] => ([], [])
  | .sample k, s =>
    typedBytes (k (squeeze (m := Id) F s.sponge).1)
      { s with sponge := (squeeze (m := Id) F s.sponge).2 }
  | .grind _ k, s => match s.stream with
    | n :: xs =>
      (n.toBytes ++ (typedBytes k
          { s with sponge := (absorbNonce (m := Id) F s.sponge n).2, stream := xs }).1,
        (typedBytes k
          { s with sponge := (absorbNonce (m := Id) F s.sponge n).2, stream := xs }).2)
    | [] => ([], [])
  | .commit h w r k, s => match s.stream with
    | x0 :: x1 :: xs =>
      (x0.toBytes ++ (x1.toBytes ++ (typedBytes k { s with
          sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge x0 dsObserve) x1 dsObserve,
          stream := xs, roots := s.roots ++ [(rootOfScalars (x0, x1), h, w, r)] }).1),
        (typedBytes k { s with
          sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge x0 dsObserve) x1 dsObserve,
          stream := xs, roots := s.roots ++ [(rootOfScalars (x0, x1), h, w, r)] }).2)
    | _ => ([], [])
  | .query i _ k, s => match s.roots[i]?, s.openings with
    | some (root, h, _, r), phase :: rest =>
      ((typedBytes (k (phase.map (·.leaf))) { s with openings := rest }).1,
        (typedBytes (k (phase.map (·.leaf))) { s with openings := rest }).2 ++
          prunedOfOpenings H root h r phase)
    | _, _ => ([], [])

/-- An accepted phase returns its leaves. -/
theorem openPhase_rows {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} {rows : List (List K)}
    (h : openPhaseWithHash (m := Id) H root height width row ps phase = some rows) :
    rows = phase.map (·.leaf) := by
  unfold openPhaseWithHash at h
  split_ifs at h
  change (if _ then _ else _) = _ at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- What a front and a back are to a program: on the front, any bytes `mid`, then the back, the
program runs to `a` and leaves `mid`. -/
def Decoded {α : Type} (p : VerifierProgram α) (sp : Sponge)
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) (a : α) (b : Bytes × Bytes) : Prop :=
  ∀ (mid : Bytes) (rd : Read), ∃ s',
    runWithHash (m := Id) H F p ⟨sp, b.1 ++ (mid ++ b.2), roots, rd⟩ = some (a, s') ∧
      s'.proof = mid

section Steps

variable {H F} {α : Type} {sp : Sponge} {roots : List (Digest320 × ℕ × ℕ × ℕ)} {a : α}
  {b : Bytes × Bytes}

theorem Decoded.ret : Decoded H F (.ret a) sp roots a ([], []) := fun mid rd ↦
  ⟨⟨sp, mid, roots, rd⟩, by
    show runWithHash (m := Id) H F (.ret a) ⟨sp, [] ++ (mid ++ []), roots, rd⟩ = _
    rw [List.nil_append, List.append_nil]
    rfl, rfl⟩

theorem Decoded.read {k : E → VerifierProgram α} {x : E} (hg : sp.ground = none)
    (h : Decoded H F (k x) (absorb (m := Id) F sp x dsObserve) roots a b) :
    Decoded H F (.read k) sp roots a (x.toBytes ++ b.1, b.2) := by
  intro mid rd
  obtain ⟨s', hrun, hs'⟩ := h mid { rd with scalars := rd.scalars ++ [x] }
  exact ⟨s', (runWithHash_read_eq_some_iff H F k _ _).mpr ⟨x, b.1 ++ (mid ++ b.2),
    by rw [List.append_assoc]; exact takeScalar_toBytes_append _ _, hg, hrun⟩, hs'⟩

theorem Decoded.sample {k : E → VerifierProgram α}
    (h : Decoded H F (k (squeeze (m := Id) F sp).1) (squeeze (m := Id) F sp).2 roots a b) :
    Decoded H F (.sample k) sp roots a b := by
  intro mid rd
  obtain ⟨s', hrun, hs'⟩ := h mid rd
  exact ⟨s', hrun, hs'⟩

theorem Decoded.grind {bits : ℕ} {k : VerifierProgram α} {n : E} (hg : sp.ground = none)
    (hpow : powOk bits (absorbNonce (m := Id) F sp n).1 = true)
    (h : Decoded H F k (absorbNonce (m := Id) F sp n).2 roots a b) :
    Decoded H F (.grind bits k) sp roots a (n.toBytes ++ b.1, b.2) := by
  intro mid rd
  obtain ⟨s', hrun, hs'⟩ := h mid { rd with scalars := rd.scalars ++ [n] }
  exact ⟨s', (runWithHash_grind_eq_some_iff H F bits k _ _).mpr ⟨n, b.1 ++ (mid ++ b.2),
    by rw [List.append_assoc]; exact takeScalar_toBytes_append _ _, hg, hpow, hrun⟩, hs'⟩

theorem Decoded.commit {height width row : ℕ} {k : VerifierProgram α} {x0 x1 : E}
    (hg : sp.ground = none) (hk : x1.c2 = 0)
    (h : Decoded H F k
      (absorb (m := Id) F (absorb (m := Id) F sp x0 dsObserve) x1 dsObserve)
      (roots ++ [(rootOfScalars (x0, x1), height, width, row)]) a b) :
    Decoded H F (.commit height width row k) sp roots a
      (x0.toBytes ++ (x1.toBytes ++ b.1), b.2) := by
  intro mid rd
  obtain ⟨s', hrun, hs'⟩ := h mid { rd with scalars := rd.scalars ++ [x0, x1] }
  exact ⟨s', (runWithHash_commit_eq_some_iff H F height width row k _ _).mpr
    ⟨rootOfScalars (x0, x1), x0, x1, b.1 ++ (mid ++ b.2),
      by
        show takeRoot ((x0.toBytes ++ (x1.toBytes ++ b.1)) ++ (mid ++ b.2)) = _
        rw [List.append_assoc x0.toBytes, List.append_assoc x1.toBytes]
        exact takeRoot_toBytes_append x0 x1 hk _,
      hg, hrun⟩, hs'⟩

theorem Decoded.query {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram α}
    {root : Digest320} {height width row : ℕ} {phase : List Opening}
    (hroot : roots[i]? = some (root, height, width, row))
    (hphase : openPhaseWithHash (m := Id) H root height width row ps phase =
      some (phase.map (·.leaf)))
    (hag : PhaseAgrees H phase)
    (h : Decoded H F (k (phase.map (·.leaf))) sp roots a b) :
    Decoded H F (.query i ps k) sp roots a
      (b.1, b.2 ++ prunedOfOpenings H root height row phase) := by
  obtain ⟨hshape, hidx, hall⟩ := openPhase_some H hphase
  intro mid rd
  obtain ⟨s', hrun, hs'⟩ := h mid { rd with openings := rd.openings ++ [phase] }
  have hok : ∀ o ∈ phase, openOneWithHash (m := Id) H root height (width - row + row)
      o.leafIndex o = true := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
    have hjp : j < ps.length := by rw [← hidx, List.length_map]; exact hj
    have := openAll_openOne H ps phase _ _ hall j hjp hj
    rwa [show ps[j] = phase[j].leafIndex by simp [← hidx]] at this
  have hopen := openWithHash_prunedOfOpenings H (b.1 ++ (mid ++ b.2)) hok
    (fun o ho ↦ leafShaped_iff.mp (hshape o ho).1) hag
  rw [hidx] at hopen
  exact ⟨s', (runWithHash_query_eq_some_iff H F i ps k _ _).mpr ⟨root, height, width, row,
    phase, b.1 ++ (mid ++ b.2), hroot,
    by simp only [List.append_assoc] at hopen ⊢; exact hopen, hrun⟩, hs'⟩

end Steps

/-- **A typed run's bytes.** Where a typed run returns `a` and its phases of openings agree, the
program runs to `a` around the front and the back `typedBytes` writes. -/
theorem run_typedBytes {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState) (a : α)
    (st' : TypedState), runTyped (m := Id) H F p st = some (a, st') →
    (∀ phase ∈ st.openings, PhaseAgrees H phase) →
    Decoded H F p st.sponge st.roots a (typedBytes H F p st) := by
  induction p with
  | ret b =>
    intro st a st' h _
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact Decoded.ret
  | fail => intro st a st' h; cases h
  | read k ih =>
    intro st a st' h hag
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · simp only [typedBytes, hs]
      exact Decoded.read hg (ih x _ a st' h hag)
    · cases h
  | sample k ih =>
    intro st a st' h hag
    rw [typedBytes]
    exact Decoded.sample (ih _ _ a st' h hag)
  | grind bits k ih =>
    intro st a st' h hag
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨n, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · next hpow =>
        simp only [typedBytes, hs]
        exact Decoded.grind hg hpow (ih _ a st' h hag)
      · cases h
    · cases h
  | commit height width row k ih =>
    intro st a st' h hag
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    split_ifs at h with hk
    simp only [typedBytes, hs]
    exact Decoded.commit hg hk (ih _ a st' h hag)
  | query i ps k ih =>
    intro st a st' h hag
    obtain ⟨root, height, width, row, phase, rest, rows, hroot, hop, hphase, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    obtain rfl := openPhase_rows H hphase
    rw [hop] at hag
    simp only [typedBytes, hroot, hop]
    exact Decoded.query hroot hphase (hag phase List.mem_cons_self)
      (ih _ _ a st' hrun fun ph hph ↦ hag ph (List.mem_cons_of_mem _ hph))

end LeanPcs

end
