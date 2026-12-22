/-
  LeanVM.Guest.Pcs.SkelBytes

  A leanPCS proof, as bytes, from the scalars and the openings a run read: the walk of the
  opening's skeleton, which computes no challenge and no hash, and the verifier accepts it.
-/

module

public import LeanVM.Guest.Pcs.Verify
public import LeanVM.Guest.Pcs.Skel
public import LeanVM.Protocol.Pcs.OpenDecodeFast

/-!
# A leanPCS proof from what a run read

A guest reads an opening proof as scalars and, per opening, one `Opening` per query. `typedBytes`
(`LeanVM.Guest.Pcs.Decode`) writes the proof's bytes along the verifier's program, so it computes
the challenges. `skelBytes` writes them along the opening's skeleton (`Op`,
`LeanVM.Guest.Pcs.Skel`) instead, as leanVM's `DecodeR.skelBytes` does: a read and a nonce are
their 24 bytes and a commitment's root its two scalars' 48, at the front; an opening is the next
phase's pruned bytes, at the back, before those of the openings read earlier. `skelBytesF` writes a
phase's bytes a level at a time (`prunedOfOpeningsF`), so it computes no hash either.

* `typedHist`: the history of a typed run; the program returns along it (`after_typedHist`), so it
  performs its skeleton along it (`fits_typedHist`).
* **`typedBytes_eq_skelBytes`**: where a typed run returns and the program performs the skeleton
  along its history, the walk of the skeleton writes `typedBytes`.
* `skelBytesF_eq`: the walk a level at a time is the walk.
* `proofOfRead n root xs os`: the proof of an opening of `2^n` words from the commitment's root,
  the scalars and the phases of openings its run read: the walk of `skOpen n`, its front then its
  back.
* **`verifyWith_proofOfRead`**, **`verify_proofOfRead`**: where a typed run of the opening up to
  its terminal passes the terminal's check and its phases of openings agree, the verifier accepts
  `proofOfRead`, over any permutation and for the claim's bytes at version `1`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

/-! ## The walk -/

/-- **The proof's bytes along a skeleton**, from the roots read so far, the scalars and the phases
of openings left: the front, read from its start, and the back, read from its end. -/
def skelBytes (H : Bytes → Digest320) :
    List Op → List (Digest320 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes × Bytes
  | [], _, _, _ => ([], [])
  | .read :: sk, roots, x :: xs, os =>
    (x.toBytes ++ (skelBytes H sk roots xs os).1, (skelBytes H sk roots xs os).2)
  | .sample :: sk, roots, xs, os => skelBytes H sk roots xs os
  | .grind _ :: sk, roots, n :: xs, os =>
    (n.toBytes ++ (skelBytes H sk roots xs os).1, (skelBytes H sk roots xs os).2)
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os =>
    (x0.toBytes ++ (x1.toBytes ++
        (skelBytes H sk (roots ++ [(rootOfScalars (x0, x1), h, w, r)]) xs os).1),
      (skelBytes H sk (roots ++ [(rootOfScalars (x0, x1), h, w, r)]) xs os).2)
  | .query i _ _ :: sk, roots, xs, phase :: os => match roots[i]? with
    | some (root, h, _, r) =>
      ((skelBytes H sk roots xs os).1,
        (skelBytes H sk roots xs os).2 ++ prunedOfOpenings H root h r phase)
    | none => ([], [])
  | _, _, _, _ => ([], [])

/-- **The proof's bytes along a skeleton, a phase's a level at a time** (`skelBytes`): no hash is
computed. -/
def skelBytesF :
    List Op → List (Digest320 × ℕ × ℕ × ℕ) → List E → List (List Opening) → Bytes × Bytes
  | [], _, _, _ => ([], [])
  | .read :: sk, roots, x :: xs, os =>
    (x.toBytes ++ (skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2)
  | .sample :: sk, roots, xs, os => skelBytesF sk roots xs os
  | .grind _ :: sk, roots, n :: xs, os =>
    (n.toBytes ++ (skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2)
  | .commit h w r :: sk, roots, x0 :: x1 :: xs, os =>
    (x0.toBytes ++ (x1.toBytes ++
        (skelBytesF sk (roots ++ [(rootOfScalars (x0, x1), h, w, r)]) xs os).1),
      (skelBytesF sk (roots ++ [(rootOfScalars (x0, x1), h, w, r)]) xs os).2)
  | .query i _ _ :: sk, roots, xs, phase :: os => match roots[i]? with
    | some (_, h, _, r) =>
      ((skelBytesF sk roots xs os).1, (skelBytesF sk roots xs os).2 ++ prunedOfOpeningsF h r phase)
    | none => ([], [])
  | _, _, _, _ => ([], [])

/-- **The walk a level at a time is the walk.** -/
theorem skelBytesF_eq (H : Bytes → Digest320) : ∀ (sk : List Op)
    (roots : List (Digest320 × ℕ × ℕ × ℕ)) (xs : List E) (os : List (List Opening)),
    skelBytesF sk roots xs os = skelBytes H sk roots xs os := by
  intro sk
  induction sk with
  | nil => intro roots xs os; rw [skelBytesF, skelBytes]
  | cons op sk ih =>
    intro roots xs os
    cases op with
    | read =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | sample => rw [skelBytesF, skelBytes, ih]
    | grind bits =>
      rcases xs with _ | ⟨x, xs⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | commit ht w r =>
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelBytesF, skelBytes]
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes, ih]
    | query i depth count =>
      rcases os with _ | ⟨phase, os⟩
      · simp [skelBytesF, skelBytes]
      · rw [skelBytesF, skelBytes]
        rcases roots[i]? with _ | ⟨root, ht, w, r⟩
        · rfl
        · dsimp only
          rw [prunedOfOpeningsF_eq H root, ih]

/-! ## A typed run's history -/

section Run

variable (H : Bytes → Digest320) (F : KeccakState → KeccakState)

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
          stream := xs, roots := s.roots ++ [(rootOfScalars (x0, x1), h, w, r)] }
    | _ => []
  | .query _ _ k, s => match s.openings with
    | phase :: rest => Ev.query (phase.map (·.leaf)) ::
        typedHist (k (phase.map (·.leaf))) { s with openings := rest }
    | [] => []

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

/-- **A typed run that returns performs the program's skeleton along its history.** -/
theorem fits_typedHist {α : Type} {p : VerifierProgram α} {cs : List E} {sk : List Op}
    (hsk : SkelAt cs p sk) {st : TypedState} {a : α} {st' : TypedState}
    (h : runTyped (m := Id) H F p st = some (a, st')) : Fits cs p (typedHist F p st) sk :=
  hsk _ a (after_typedHist H F p st a st' h)

/-- **The walk of the skeleton writes a typed run's bytes.** Where a typed run returns and the
program performs the skeleton `sk` along its history, the walk of `sk` over the run's scalars and
openings is `typedBytes`. -/
theorem typedBytes_eq_skelBytes {α : Type} (p : VerifierProgram α) : ∀ (st : TypedState)
    (sk : List Op) (cs : List E) (a : α) (st' : TypedState),
    runTyped (m := Id) H F p st = some (a, st') → Fits cs p (typedHist F p st) sk →
    typedBytes H F p st = skelBytes H sk st.roots st.stream st.openings := by
  induction p with
  | ret b =>
    intro st sk cs a st' _ hf
    rw [typedHist, Fits] at hf
    subst hf
    rw [typedBytes, skelBytes]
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
        have ih' : typedBytes H F (k x)
            { st with sponge := absorb (m := Id) F st.sponge x dsObserve, stream := xs } =
            skelBytes H sk st.roots xs st.openings := ih x _ sk _ a st' h hf
        simp only [typedBytes, hs, skelBytes, ih']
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
      have ih' : typedBytes H F (k (squeeze (m := Id) F st.sponge).1)
          { st with sponge := (squeeze (m := Id) F st.sponge).2 } =
          skelBytes H sk st.roots st.stream st.openings := ih _ _ sk _ a st' h hf
      rw [typedBytes, skelBytes, ih']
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
          have ih' : typedBytes H F k
              { st with sponge := (absorbNonce (m := Id) F st.sponge n).2, stream := xs } =
              skelBytes H sk st.roots xs st.openings := ih _ sk _ a st' h hf
          simp only [typedBytes, hs, skelBytes, ih']
      · cases h
    · cases h
  | commit ht w r k ih =>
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
      obtain ⟨rfl, rfl, rfl⟩ := hop
      simp only [VerifierProgram.after, and_self, ↓reduceIte, Option.some.injEq] at hp'
      subst hp'
      have ih' : typedBytes H F k { st with
            sponge := absorb (m := Id) F (absorb (m := Id) F st.sponge x0 dsObserve) x1 dsObserve,
            stream := xs, roots := st.roots ++ [(rootOfScalars (x0, x1), ht, w, r)] } =
          skelBytes H sk (st.roots ++ [(rootOfScalars (x0, x1), ht, w, r)]) xs st.openings :=
        ih _ sk _ a st' h hf
      simp only [typedBytes, hs, skelBytes, ih']
  | query i ps k ih =>
    intro st sk cs a st' h hf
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
      have ih' : typedBytes H F (k (phase.map (·.leaf))) { st with openings := restO } =
          skelBytes H sk st.roots st.stream restO := ih _ _ sk _ a st' hrun hf
      simp only [typedBytes, hroot, hop, skelBytes, ih']

end Run

/-! ## The opening -/

/-- **A proof of an opening of `2^n` words from what its run read**: the commitment's root, the
scalars and the phases of openings. The walk of the opening's skeleton, its front then its back,
from the commitment's tree: no challenge and no hash is computed. -/
def proofOfRead (n : ℕ) (root : Digest320) (xs : List E) (os : List (List Opening)) : Bytes :=
  (skelBytesF (skOpen n) [(root, levelDepth n 0, 64, 64)] xs os).1 ++
    (skelBytesF (skOpen n) [(root, levelDepth n 0, 64, 64)] xs os).2

section Verify

variable (F : KeccakState → Id KeccakState)

/-- The roots an opening of `2^n` words starts from at the rate exponent `1`. -/
theorem openRoots_eq (n : ℕ) (commitment : Commitment) :
    openRoots ⟨n, 1⟩ commitment (levelAt n 0) = [(commitment.root, levelDepth n 0, 64, 64)] := by
  rw [openRoots, levelHeight_zero]
  rfl

/-- **A typed run of the opening up to its terminal that passes the terminal's check is a typed run
of the verifier's program**, to the fold challenges. -/
theorem runTyped_openProgram {shape : Shape} {commitment : Commitment} {claim : PcsClaim shape.n}
    {levels : List Level} {st : TypedState} {epsilon : E} {opened : OpenEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (whirOpen levels shape.n claim.value commitment.oodValue) st =
      some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point.toList
      (oodPointWith (M := Id) F shape commitment.root) epsilon)) :
    runTyped (m := Id) (shake256_320With (M := Id) F) F
      (openProgram F shape commitment claim levels) st = some (opened.alphas, st') := by
  rw [openProgram, verifyWhir_split, runTyped_bind, hrun]
  show runTyped (m := Id) (shake256_320With (M := Id) F) F
    ((VerifierProgram.require _).bind fun _ ↦ .ret opened.alphas) st' = _
  rw [runTyped_bind, (runTyped_require F _ _ st' _).mpr ⟨hacc, rfl⟩]
  rfl

/-- **The bytes a typed run of the verifier's program writes are `proofOfRead`**, for `2^n` words
at the rate exponent `1`. -/
theorem openBytes_eq_proofOfRead {n : ℕ} (h16 : 16 ≤ n) {commitment : Commitment}
    {claim : PcsClaim n} {xs : List E} {os : List (List Opening)} {folds : List E}
    {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (openProgram F ⟨n, 1⟩ commitment claim (levelsOf n))
        (openState F ⟨n, 1⟩ commitment claim (levelAt n 0) xs os) = some (folds, st')) :
    openBytes F ⟨n, 1⟩ commitment claim (levelAt n 0)
        ((List.range' 1 (levelCount n - 1)).map (levelAt n)) xs os =
      proofOfRead n commitment.root xs os := by
  have hfit := fits_typedHist (shake256_320With (M := Id) F) F
    (skel_verifyWhir (levelsOf n) n claim.point.toList claim.value
      (oodPointWith (M := Id) F ⟨n, 1⟩ commitment.root) commitment.oodValue []) hrun
  have hb := typedBytes_eq_skelBytes (shake256_320With (M := Id) F) F _ _ _ _ _ _ hrun hfit
  rw [openBytes, ← levelsOf_eq_cons h16, hb, proofOfRead,
    skelBytesF_eq (shake256_320With (M := Id) F)]
  show (skelBytes _ (skOpen n) (openRoots ⟨n, 1⟩ commitment (levelAt n 0)) xs os).1 ++
    (skelBytes _ (skOpen n) (openRoots ⟨n, 1⟩ commitment (levelAt n 0)) xs os).2 = _
  rw [openRoots_eq]

/-- **The verifier accepts the proof written from what a run read.** Where a typed run of the
opening up to its terminal, on scalars `xs` and phases of openings `os`, passes the terminal's
check, and its phases agree, the verifier of `2^n` words at the rate exponent `1` accepts
`proofOfRead` of the commitment's root, `xs` and `os`. -/
theorem verifyWith_proofOfRead {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {commitment : Commitment}
    {claim : PcsClaim n} {xs : List E} {os : List (List Opening)} {epsilon : E}
    {opened : OpenEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (whirOpen (levelsOf n) n claim.value commitment.oodValue)
        (openState F ⟨n, 1⟩ commitment claim (levelAt n 0) xs os) = some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point.toList
      (oodPointWith (M := Id) F ⟨n, 1⟩ commitment.root) epsilon))
    (hag : ∀ phase ∈ os, PhaseAgrees (shake256_320With (M := Id) F) phase) :
    verifyWith (M := Id) F ⟨n, 1⟩ commitment claim (proofOfRead n commitment.root xs os) =
      true := by
  have hl : ladder n 1 =
      some (levelAt n 0 :: (List.range' 1 (levelCount n - 1)).map (levelAt n)) := by
    rw [ladder_eq h16 h32, levelsOf_eq_cons h16]
  have hv := runTyped_openProgram F (shape := ⟨n, 1⟩) hrun hacc
  rw [← openBytes_eq_proofOfRead F h16 hv]
  rw [levelsOf_eq_cons h16] at hrun
  exact verifyWith_of_runTyped F (shape := ⟨n, 1⟩) hl hrun hacc hag

end Verify

/-- **The verifier of version `1` accepts the proof written from what a run read**, on the claim's
bytes: `verifyWith_proofOfRead` over Keccak-f[1600]. -/
theorem verify_proofOfRead {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {commitment : Commitment}
    {claim : PcsClaim n} {xs : List E} {os : List (List Opening)} {epsilon : E}
    {opened : OpenEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) keccakF1600) keccakF1600
        (whirOpen (levelsOf n) n claim.value commitment.oodValue)
        (openState keccakF1600 ⟨n, 1⟩ commitment claim (levelAt n 0) xs os) =
      some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point.toList
      (oodPointWith (M := Id) keccakF1600 ⟨n, 1⟩ commitment.root) epsilon))
    (hag : ∀ phase ∈ os, PhaseAgrees (shake256_320With (M := Id) keccakF1600) phase) :
    verify (claimBytes ⟨n, 1⟩ commitment claim) (proofOfRead n commitment.root xs os) = true :=
  (verifyBytesWith_one_iff keccakF1600 _ _).mpr
    ⟨n, commitment, claim, h16, h32, rfl, verifyWith_proofOfRead keccakF1600 h16 h32 hrun hacc hag⟩

end LeanPcs

end
