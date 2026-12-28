/-
  LeanVM.Guest.DecodeR.Bytes

  A child's proof, as bytes, from the scalars and the openings its typed run read: the walk of the
  verifier's skeleton, and the bytes run it gives.
-/

module

public import LeanVM.Protocol.EndToEnd.Sound.SkelFull
import LeanVM.Guest.B1.Common.Phase
public import LeanVM.Protocol.OpenDecode
import LeanVM.Protocol.WithHashBridge
public import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.OpenPruned
public import LeanVM.Guest.B1.Common.Typed

/-!
# From a typed run to the proof's bytes

The guest reads a child's proof as scalars and, per opening, one `Opening` per query; the verifier
reads bytes, the absorbed ones from the front and the openings from the back. `skelBytes` writes
the bytes along the verifier's skeleton (`Op`), as a front and a back: a read, a nonce and a
commitment's root is its 32 bytes, from the next two scalars, its halves, at the front; an opening is the next phase's
pruned bytes (`prunedOfOpenings`), at the back, before those of the openings read earlier.

* `typedHist`: the history of a typed run; the program returns along it (`after_typedHist`).
* **`run_skelBytes`**: where a typed run returns, its phases of openings agree (`PhaseAgrees`) and
  the program performs the skeleton along its history (`Fits`), the program runs to the same value
  on the walk's front, any bytes, then its back, and leaves those bytes (`Decoded`).
* `decoderBytes`: the walk of the deferring verifier's skeleton, its sizes the scalars' first ones
  (`decoderSkel`), its front then its back; **`verifyDeferred_decoderBytes`**: `verifyDeferred`
  accepts its bytes.
-/

@[expose] public section

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Guest.B1

/-! ## The walk -/

/-- **The proof's bytes along a skeleton**, from the roots read so far, the scalars and the phases
of openings left: the front, read from its start, and the back, read from its end. -/
def skelBytes (H : Bytes → Digest256) :
    List Op → List (Digest256 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes × Bytes
  | [], _, _, _ => ([], [])
  | .read :: sk, roots, x :: xs, os =>
    (x.toBytes ++ (skelBytes H sk roots xs os).1, (skelBytes H sk roots xs os).2)
  | .sample :: sk, roots, xs, os => skelBytes H sk roots xs os
  | .grind _ :: sk, roots, n :: xs, os =>
    (n.toBytes ++ (skelBytes H sk roots xs os).1, (skelBytes H sk roots xs os).2)
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os =>
    (digestBytes (digestFromHalves (x0, x1)) ++
        (skelBytes H sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os).1,
      (skelBytes H sk (roots ++ [(digestFromHalves (x0, x1), h, w, r)]) xs os).2)
  | .query i _ _ :: sk, roots, xs, phase :: os => match roots[i]? with
    | some (root, h, _, r) =>
      ((skelBytes H sk roots xs os).1,
        (skelBytes H sk roots xs os).2 ++ prunedOfOpenings H root h r phase)
    | none => ([], [])
  | _, _, _, _ => ([], [])

/-! ## A typed run's history -/

section Hist

variable (F : KeccakState → KeccakState)

/-- The history of a typed run: its scalars, its challenges, and each opening's leaves. A
commitment's word is not read. -/
def typedHist {α : Type} : VerifierProgram α → TypedState → List Ev
  | .ret _, _ => []
  | .fail, _ => []
  | .read k, s => match s.stream with
    | x :: xs => Ev.read x ::
        typedHist (k x) { s with sponge := absorb (m := Id) F s.sponge x dsObserve, stream := xs }
    | [] => []
  | .sample k, s =>
    Ev.sample (squeeze (m := Id) F s.sponge).1 ::
      typedHist (k (squeeze (m := Id) F s.sponge).1)
        { s with sponge := (squeeze (m := Id) F s.sponge).2 }
  | .grind bits k, s => match s.stream with
    | n :: xs => Ev.grind bits ::
        typedHist k { s with sponge := (absorbNonce (m := Id) F s.sponge n).2, stream := xs }
    | [] => []
  | .commit h w r k, s => match s.stream with
    | x0 :: x1 :: xs => Ev.commit h w (fun _ ↦ []) ::
        typedHist k { s with
          sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge x0 dsObserve) x1 dsObserve,
          stream := xs, roots := s.roots ++ [(digestFromHalves (x0, x1), h, w, r)] }
    | _ => []
  | .query _ _ k, s => match s.openings with
    | phase :: rest => Ev.query (phase.map (·.leaf)) ::
        typedHist (k (phase.map (·.leaf))) { s with openings := rest }
    | [] => []

end Hist

section Run

variable (H : Bytes → Digest256) (F : KeccakState → KeccakState)

/-- An accepted phase returns its leaves. -/
private theorem openPhase_rows {root : Digest256} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} {rows : List (List K)}
    (h : openPhaseWithHash (m := Id) H root height width row ps phase = some rows) :
    rows = phase.map (·.leaf) := by
  unfold openPhaseWithHash at h
  split_ifs at h
  change (if _ then _ else _) = _ at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **The program returns along a typed run's history.** -/
theorem after_typedHist {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState) (a : α)
    (st' : TypedState), runTyped (m := Id) H F p st = some (a, st') →
    p.after (typedHist F p st) = some (.ret a) := by
  induction p with
  | ret b =>
    intro st a st' h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | fail => intro st a st' h; cases h
  | read k ih =>
    intro st a st' h
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · simp only [typedHist, hs, VerifierProgram.after]
      exact ih x _ a st' h
    · cases h
  | sample k ih =>
    intro st a st' h
    simp only [typedHist, VerifierProgram.after]
    exact ih _ _ a st' h
  | grind bits k ih =>
    intro st a st' h
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨n, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · simp only [typedHist, hs, VerifierProgram.after, ↓reduceIte]
        exact ih _ a st' h
      · cases h
    · cases h
  | commit ht w r k ih =>
    intro st a st' h
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    split_ifs at h
    simp only [typedHist, hs, VerifierProgram.after, and_self, ↓reduceIte]
    exact ih _ a st' h
  | query i ps k ih =>
    intro st a st' h
    obtain ⟨root, height, width, row, phase, rest, rows, -, hop, hphase, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    obtain rfl := openPhase_rows H hphase
    simp only [typedHist, hop, VerifierProgram.after]
    exact ih _ _ a st' hrun

/-- What the walk's front and back are to a program: on the front, any bytes `mid`, then the back,
the program runs to `a` and leaves `mid`. -/
def Decoded {α : Type} (p : VerifierProgram α) (sp : Sponge)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) (a : α) (b : Bytes × Bytes) : Prop :=
  ∀ (mid : Bytes) (rd : Read), ∃ s',
    runWithHash (m := Id) H F p ⟨sp, b.1 ++ (mid ++ b.2), roots, rd⟩ = some (a, s') ∧
      s'.proof = mid

/-- **A typed run's bytes.** Where a typed run returns `a`, its phases of openings agree and the
program performs the skeleton `sk` along its history, the walk of `sk` over the run's scalars and
openings gives a front and a back around which the program runs to `a`. -/
theorem run_skelBytes {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState) (sk : List Op)
    (cs : List E) (a : α) (st' : TypedState), runTyped (m := Id) H F p st = some (a, st') →
    (∀ phase ∈ st.openings, PhaseAgrees H phase) →
    Fits cs p (typedHist F p st) sk →
    Decoded H F p st.sponge st.roots a (skelBytes H sk st.roots st.stream st.openings) := by
  induction p with
  | ret b =>
    intro st sk cs a st' h _ hf
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rw [typedHist, Fits] at hf
    subst hf
    rw [skelBytes]
    exact fun mid rd ↦ ⟨_, by simp only [List.nil_append, List.append_nil]; rfl, rfl⟩
  | fail => intro st sk cs a st' h; cases h
  | read k ih =>
    intro st sk cs a st' h hag hf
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
        have ih' : Decoded H F (k x) (absorb (m := Id) F st.sponge x dsObserve) st.roots a
            (skelBytes H sk st.roots xs st.openings) := ih x _ sk _ a st' h hag hf
        rw [skelBytes]
        generalize skelBytes H sk st.roots xs st.openings = b at ih'
        intro mid rd
        obtain ⟨s', hrun, hs'⟩ := ih' mid { rd with scalars := rd.scalars ++ [x] }
        exact ⟨s', (runWithHash_read_eq_some_iff H F k _ _).mpr ⟨x, b.1 ++ (mid ++ b.2),
          by rw [List.append_assoc]; exact takeScalar_toBytes_append _ _, hg, hrun⟩, hs'⟩
    · cases h
  | sample k ih =>
    intro st sk cs a st' h hag hf
    simp only [typedHist] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      have ih' : Decoded H F (k (squeeze (m := Id) F st.sponge).1)
          (squeeze (m := Id) F st.sponge).2 st.roots a
          (skelBytes H sk st.roots st.stream st.openings) := ih _ _ sk _ a st' h hag hf
      rw [skelBytes]
      intro mid rd
      obtain ⟨s', hrun, hs'⟩ := ih' mid rd
      exact ⟨s', hrun, hs'⟩
  | grind bits k ih =>
    intro st sk cs a st' h hag hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨n, xs⟩ <;> rcases hg : st.sponge.ground with _ | g <;>
      simp only [hs, hg] at h
    · cases h
    · cases h
    · change (if _ then _ else _) = _ at h
      split at h
      · next hpow =>
        simp only [typedHist, hs] at hf
        rcases sk with _ | ⟨op, sk⟩
        · rw [Fits] at hf; exact hf.elim
        · rw [Fits] at hf
          obtain ⟨hop, p', hp', hf⟩ := hf
          cases op <;> simp only [opFits] at hop
          simp only [VerifierProgram.after, ↓reduceIte, Option.some.injEq] at hp'
          subst hp'
          have ih' : Decoded H F k (absorbNonce (m := Id) F st.sponge n).2 st.roots a
              (skelBytes H sk st.roots xs st.openings) := ih _ sk _ a st' h hag hf
          rw [skelBytes]
          generalize skelBytes H sk st.roots xs st.openings = b at ih'
          intro mid rd
          obtain ⟨s', hrun, hs'⟩ := ih' mid { rd with scalars := rd.scalars ++ [n] }
          exact ⟨s', (runWithHash_grind_eq_some_iff H F bits k _ _).mpr ⟨n, b.1 ++ (mid ++ b.2),
            by rw [List.append_assoc]; exact takeScalar_toBytes_append _ _, hg, hpow, hrun⟩,
            hs'⟩
      · cases h
    · cases h
  | commit ht w r k ih =>
    intro st sk cs a st' h hag hf
    simp only [runTyped] at h
    rcases hs : st.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : st.sponge.ground with _ | g <;> simp only [hs, hg] at h
    any_goals cases h
    split_ifs at h with hk
    simp only [typedHist, hs] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hop
      obtain ⟨rfl, rfl, rfl⟩ := hop
      simp only [VerifierProgram.after, and_self, ↓reduceIte, Option.some.injEq] at hp'
      subst hp'
      have ih' : Decoded H F k
          (absorb (m := Id) F (absorb (m := Id) F st.sponge x0 dsObserve) x1 dsObserve)
          (st.roots ++ [(digestFromHalves (x0, x1), ht, w, r)]) a
          (skelBytes H sk (st.roots ++ [(digestFromHalves (x0, x1), ht, w, r)]) xs st.openings) :=
        ih _ sk _ a st' h hag hf
      rw [skelBytes]
      generalize skelBytes H sk (st.roots ++ [(digestFromHalves (x0, x1), ht, w, r)]) xs
        st.openings = b at ih' ⊢
      intro mid rd
      obtain ⟨s', hrun, hs'⟩ := ih' mid { rd with scalars := rd.scalars ++ [x0, x1] }
      have hh := digestScalars_digestOfScalars (x0, x1) hk.1 hk.2
      refine ⟨s', (runWithHash_commit_eq_some_iff H F ht w r k _ _).mpr
        ⟨digestFromHalves (x0, x1), b.1 ++ (mid ++ b.2),
          by rw [List.append_assoc]; exact takeDigest_digestBytes_append _ _, hg, ?_⟩, hs'⟩
      rw [hh]
      exact hrun
  | query i ps k ih =>
    intro st sk cs a st' h hag hf
    obtain ⟨root, height, width, row, phase, restO, rows, hroot, hop, hphase, hrun⟩ :=
      (runTyped_query_eq_some_iff H F i ps k st _).mp h
    obtain rfl := openPhase_rows H hphase
    simp only [typedHist, hop] at hf
    rcases sk with _ | ⟨op, sk⟩
    · rw [Fits] at hf; exact hf.elim
    · rw [Fits] at hf
      obtain ⟨hopf, p', hp', hf⟩ := hf
      cases op <;> simp only [opFits] at hopf
      obtain ⟨rfl, -⟩ := hopf
      simp only [VerifierProgram.after, Option.some.injEq] at hp'
      subst hp'
      rw [hop] at hag
      have ih' : Decoded H F (k (phase.map (·.leaf))) st.sponge st.roots a
          (skelBytes H sk st.roots st.stream restO) :=
        ih _ _ sk _ a st' hrun (fun ph hph ↦ hag ph (List.mem_cons_of_mem _ hph)) hf
      obtain ⟨hshape, hidx, hall⟩ := openPhase_some H hphase
      rw [hop, skelBytes, hroot]
      dsimp only
      generalize skelBytes H sk st.roots st.stream restO = b at ih'
      intro mid rd
      obtain ⟨s', hrun', hs'⟩ := ih' mid { rd with openings := rd.openings ++ [phase] }
      have hok : ∀ o ∈ phase, openOneWithHash (m := Id) H root height (width - row + row)
          o.leafIndex o = true := by
        intro o ho
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hjp : j < ps.length := by rw [← hidx, List.length_map]; exact hj
        have := openAll_openOne H ps phase _ _ hall j hjp hj
        rwa [show ps[j] = phase[j].leafIndex by simp [← hidx]] at this
      have hopen := openWithHash_prunedOfOpenings H (b.1 ++ (mid ++ b.2)) hok
        (fun o ho ↦ leafShaped_iff.mp (hshape o ho).1) (hag phase List.mem_cons_self)
      rw [hidx] at hopen
      exact ⟨s', (runWithHash_query_eq_some_iff H F i ps k _ _).mpr ⟨root, height, width, row,
        phase, b.1 ++ (mid ++ b.2), hroot,
        by simp only [List.append_assoc] at hopen ⊢; exact hopen, hrun'⟩, hs'⟩

/-- The first events of a history whose skeleton starts with `n` reads are the first scalars. -/
theorem typedHist_take_reads {α : Type} : ∀ (n : ℕ) (p : VerifierProgram α) (st : TypedState)
    (cs : List E) (sk : List Op),
    Fits cs p (typedHist F p st) (List.replicate n .read ++ sk) →
    (typedHist F p st).take n = (st.stream.take n).map Ev.read
  | 0, _, _, _, _, _ => by simp
  | n + 1, p, st, cs, sk, hf => by
    rw [List.replicate_succ, List.cons_append] at hf
    rcases hh : typedHist F p st with _ | ⟨e, h⟩
    · rw [hh, Fits] at hf
      cases hf
    · rw [hh, Fits] at hf
      obtain ⟨hop, p', hp', hf⟩ := hf
      cases p <;> simp only [opFits] at hop
      rename_i k
      rw [typedHist] at hh
      rcases hs : st.stream with _ | ⟨x, xs⟩
      · rw [hs] at hh
        cases hh
      · rw [hs] at hh
        obtain ⟨rfl, rfl⟩ := List.cons.inj hh
        simp only [VerifierProgram.after, Option.some.injEq] at hp'
        subst hp'
        rw [List.take_succ_cons, List.take_succ_cons, List.map_cons,
          typedHist_take_reads n _ _ _ _ hf]

end Run

/-! ## The deferring verifier -/

/-- The deferring verifier's skeleton, its sizes the ones the first scalars announce; none if they
announce none. -/
def decoderSkel (bytecode : List K) (xs : List E) : List Op :=
  match decSizes bytecode ((xs.take skSizes.length).map Ev.read) with
  | some a => skSizes ++ skBodyFull a.1 a.2
  | none => []

/-- **A child's proof from its scalars and openings**: the walk of the deferring verifier's
skeleton, its front then its back. -/
def decoderBytes (bytecode : List K) (xs : List E) (os : List (List Opening)) : Bytes :=
  (skelBytes keccak256 (decoderSkel bytecode xs) [] xs os).1 ++
    (skelBytes keccak256 (decoderSkel bytecode xs) [] xs os).2

/-- **The decoder's proof is accepted**: where the deferring verifier's typed run on a child's
scalars and openings accepts and the phases of openings agree, `verifyDeferred` accepts
`decoderBytes`. -/
theorem verifyDeferred_decoderBytes {bytecode : List K} {iv publicInput : Digest256}
    {claim : BytecodeClaim} {xs : List E} {os : List (List Opening)} {st' : TypedState}
    (h : runTyped (m := Id) keccak256 keccakF1600
        (deferringVerifierProgram claim bytecode publicInput)
        ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, xs, os, []⟩ = some (true, st'))
    (hag : ∀ phase ∈ os, PhaseAgrees keccak256 phase) :
    verifyDeferred bytecode iv publicInput claim (decoderBytes bytecode xs os) = true := by
  have hafter := after_typedHist keccak256 keccakF1600 _ _ _ _ h
  obtain ⟨a, hdec, hfits⟩ := fits_deferringVerifierProgram claim bytecode publicInput hafter
  have htake := typedHist_take_reads keccakF1600 skSizes.length _ _ _ _
    (by simpa [skSizes] using hfits)
  rw [htake] at hdec
  have hd := run_skelBytes keccak256 keccakF1600 _ _ _ _ _ _ h hag hfits
  have hsk : decoderSkel bytecode xs = skSizes ++ skBodyFull a.1 a.2 := by
    rw [decoderSkel, hdec]
  unfold decoderBytes
  rw [hsk]
  obtain ⟨s', hrun, hs'⟩ := hd [] {}
  rw [List.nil_append] at hrun
  rw [verifyDeferred_eq_withHash]
  show (match runWithHash (m := Id) keccak256 keccakF1600
      (deferringVerifierProgram claim bytecode publicInput)
      ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩,
        (skelBytes keccak256 (skSizes ++ skBodyFull a.1 a.2) [] xs os).1 ++
          (skelBytes keccak256 (skSizes ++ skBodyFull a.1 a.2) [] xs os).2, [], {}⟩ with
    | some (true, s) => s.proof.isEmpty
    | _ => false) = true
  rw [hrun]
  simp [hs']

end LeanVM.Guest.DecodeR

end
