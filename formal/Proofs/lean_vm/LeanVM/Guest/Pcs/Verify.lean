/-
  LeanVM.Guest.Pcs.Verify

  leanPCS's verifier of an opening as a typed run of the opening up to its terminal, then the
  terminal's check: both ways.
-/

module

public import LeanVM.Guest.Pcs.Split
public import LeanVM.Guest.Pcs.Bytes
public import LeanVM.Guest.Pcs.Decode
public import LeanVM.Protocol.Pcs.Claim
import LeanVM.Protocol.Compile.Prog

/-!
# The verifier of an opening, typed

`LeanPcs.verifyWith` runs `verifyWhir` on a proof's bytes from the claim's seed. A guest runs the
opening up to its terminal (`whirOpen`) on the scalars and the openings the proof holds, and checks
the terminal apart. Over any permutation `F` in `Id`, with the levels `first :: rest` of the shape:

* `openState`, `openRoots`: the typed state an opening's run starts from, the sponge seeded by the
  claim and the commitment's root as commitment `0`;
* `verifyWith_eq_true_iff`: the verifier accepts exactly when the statement's run of `verifyWhir`
  returns with every byte read;
* **`runTyped_of_verifyWith`**: an accepted proof gives a typed run of `whirOpen` on what the
  verifier read of it (`openRead`), which ends with nothing left and passes the terminal's check;
* **`verifyWith_of_runTyped`**: a typed run of `whirOpen` that passes the terminal's check, its
  phases of openings agreeing, gives a proof the verifier accepts (`openBytes`).

* `verifyBytesWith_one_iff`: the verifier on bytes at the rate exponent `1`, as the verifier of a
  claim on `2^n` words, `16 ≤ n ≤ 32`, whose levels are `LeanVM.Protocol.Pcs.Ladder`'s
  `levelsOf n`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

variable (F : KeccakState → Id KeccakState)

/-! ## The statement's run and the run with SHAKE256-320 -/

/-- The statement's run returns where the run with SHAKE256-320 does. -/
theorem run_eq_some_of_withHash {α : Type} (p : VerifierProgram α) (s : PcsState) {a : α}
    {s' : PcsState}
    (h : runWithHash (m := Id) (shake256_320With (M := Id) F) F p s = some (a, s')) :
    run (M := Id) F p s = some (a, s') := by
  rw [run_eq_withHash, h]

/-- The run with SHAKE256-320 returns where the statement's run does. -/
theorem withHash_of_run_eq_some {α : Type} (p : VerifierProgram α) (s : PcsState) {a : α}
    {t : PcsState} (h : run (M := Id) F p s = some (a, t)) :
    runWithHash (m := Id) (shake256_320With (M := Id) F) F p s = some (a, t) := by
  rw [← run_eq_withHash, h]

/-- **A `require` runs** exactly when its condition holds, and changes nothing. -/
theorem runTyped_require (H : Bytes → Id Digest320) (c : Prop) [Decidable c] (st : TypedState)
    (r : Unit × TypedState) :
    runTyped (m := Id) H F (VerifierProgram.require c) st = some r ↔ c ∧ r = ((), st) := by
  unfold VerifierProgram.require
  split
  · next hc => exact ⟨fun h ↦ ⟨hc, (Option.some.inj h).symm⟩, fun h ↦ by rw [h.2]; rfl⟩
  · next hc => exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h.1 hc⟩

/-! ## The verifier as a run -/

/-- The roots an opening's run starts from: the commitment's, the tree of level `0`. -/
def openRoots (shape : Shape) (commitment : Commitment) (first : Level) :
    List (Digest320 × ℕ × ℕ × ℕ) :=
  [(commitment.root, levelHeight shape.n first.whir, shape.lanes, shape.lanes)]

/-- The program the verifier runs on an opening of the levels `levels`. -/
def openProgram (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (levels : List Level) : VerifierProgram (List E) :=
  verifyWhir levels shape.n claim.point.toList claim.value
    (oodPointWith (M := Id) F shape commitment.root) commitment.oodValue

/-- The verifier in `Id` is whether the opening's fold challenges are returned. -/
theorem verifyWith_id (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    verifyWith (M := Id) F shape commitment claim proof =
      Option.isSome (verifyFoldsWith (M := Id) F shape commitment claim proof) := rfl

/-- **The fold challenges of an opening and what the verifier read of it, as a run**: of the
program from the claim's seed, every byte read. -/
theorem verifyReadWith_eq {shape : Shape} (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    verifyReadWith (M := Id) F shape commitment claim proof =
      match run (M := Id) F (openProgram F shape commitment claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
            openRoots shape commitment first, {}⟩ with
      | some (folds, s) => if s.proof.isEmpty then some (folds, s.read) else none
      | none => none := by
  rw [verifyReadWith, hl]
  rfl

/-- **The fold challenges of an opening, as a run**: of the program from the claim's seed, every
byte read. -/
theorem verifyFoldsWith_eq {shape : Shape} (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    verifyFoldsWith (M := Id) F shape commitment claim proof =
      match run (M := Id) F (openProgram F shape commitment claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
            openRoots shape commitment first, {}⟩ with
      | some (folds, s) => if s.proof.isEmpty then some folds else none
      | none => none := by
  rw [show verifyFoldsWith (M := Id) F shape commitment claim proof =
    (verifyReadWith (M := Id) F shape commitment claim proof).map (·.1) from rfl,
    verifyReadWith_eq F commitment claim proof hl]
  generalize run (M := Id) F (openProgram F shape commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
      openRoots shape commitment first, {}⟩ = o
  rcases o with _ | ⟨folds, s⟩
  · rfl
  · dsimp only
    split <;> rfl

/-- **The verifier accepts exactly when the statement's run of its program returns with every byte
read.** -/
theorem verifyWith_eq_true_iff {shape : Shape} (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) :
    verifyWith (M := Id) F shape commitment claim proof = true ↔
      ∃ folds t, run (M := Id) F (openProgram F shape commitment claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
            openRoots shape commitment first, {}⟩ = some (folds, t) ∧ t.proof = [] := by
  rw [verifyWith_id, verifyFoldsWith_eq F commitment claim proof hl]
  generalize run (M := Id) F (openProgram F shape commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
      openRoots shape commitment first, {}⟩ = o
  rcases o with _ | ⟨folds, t⟩
  · simp
  · constructor
    · intro h
      refine ⟨folds, t, rfl, ?_⟩
      rcases hp : t.proof with _ | ⟨b, bs⟩
      · rfl
      · simp [hp] at h
    · rintro ⟨folds', t', he, hp⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp [hp]

/-! ## The typed opening -/

/-- The typed state an opening's run starts from: the sponge seeded by the claim, the scalars and
the openings of the proof, and the commitment's root. -/
def openState (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) (first : Level)
    (xs : List E) (os : List (List Opening)) : TypedState :=
  ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, xs, os,
    openRoots shape commitment first⟩

/-- What the verifier reads of an opening it runs to the end: the scalars and the openings. -/
def openRead (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) (proof : Proof)
    (first : Level) (rest : List Level) : Option Read :=
  (runWithHash (m := Id) (shake256_320With (M := Id) F) F
    (openProgram F shape commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
      openRoots shape commitment first, {}⟩).map (·.2.read)

/-- **What the statement's verifier returns as read of an accepted opening is what its run
read.** -/
theorem openRead_of_verifyReadWith {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {proof : Proof} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) {folds : List E} {read : Read}
    (h : verifyReadWith (M := Id) F shape commitment claim proof = some (folds, read)) :
    openRead F shape commitment claim proof first rest = some read := by
  rw [verifyReadWith_eq F commitment claim proof hl, run_eq_withHash] at h
  rw [openRead]
  generalize runWithHash (m := Id) (shake256_320With (M := Id) F) F
    (openProgram F shape commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F shape commitment claim, [], none⟩, proof,
      openRoots shape commitment first, {}⟩ = o at h ⊢
  rcases o with _ | ⟨folds', s⟩
  · cases h
  · dsimp only at h
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    · cases h

/-- The bytes of a proof from the scalars and the openings of a typed run of the opening. -/
def openBytes (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) (first : Level)
    (rest : List Level) (xs : List E) (os : List (List Opening)) : Bytes :=
  (typedBytes (shake256_320With (M := Id) F) F
      (openProgram F shape commitment claim (first :: rest))
      (openState F shape commitment claim first xs os)).1 ++
    (typedBytes (shake256_320With (M := Id) F) F
      (openProgram F shape commitment claim (first :: rest))
      (openState F shape commitment claim first xs os)).2

/-- **An accepted opening is a typed run of the opening up to its terminal**, on the scalars and
the openings the verifier read of the proof: it ends with nothing left, and what it returns passes
the terminal's check at the weight of the two batched claims. -/
theorem runTyped_of_verifyWith {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {proof : Proof} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest))
    (h : verifyWith (M := Id) F shape commitment claim proof = true) :
    ∃ (read : Read) (epsilon : E) (opened : OpenEnd) (sponge : Sponge)
      (roots : List (Digest320 × ℕ × ℕ × ℕ)),
      openRead F shape commitment claim proof first rest = some read ∧
      runTyped (m := Id) (shake256_320With (M := Id) F) F
          (whirOpen (first :: rest) shape.n claim.value commitment.oodValue)
          (openState F shape commitment claim first read.scalars read.openings) =
        some ((epsilon, opened), ⟨sponge, [], [], roots⟩) ∧
      opened.Accepts (batchedWeight claim.point.toList
        (oodPointWith (M := Id) F shape commitment.root) epsilon) := by
  obtain ⟨folds, s', hrun, -⟩ := (verifyWith_eq_true_iff F commitment claim proof hl).mp h
  have hs' := withHash_of_run_eq_some F _ _ hrun
  obtain ⟨xs, os, h1, h2, hty⟩ := runTyped_of_run (shake256_320With (M := Id) F) F _ _ _ hs'
  have hxs : s'.read.scalars = xs := by simpa using h1
  have hos : s'.read.openings = os := by simpa using h2
  have hty' := hty [] []
  rw [List.append_nil, List.append_nil, ← hxs, ← hos, openProgram, verifyWhir_split,
    runTyped_bind] at hty'
  obtain ⟨⟨⟨epsilon, opened⟩, st1⟩, hopen, hrest⟩ := Option.bind_eq_some_iff.mp hty'
  rw [runTyped_bind] at hrest
  obtain ⟨⟨u, st2⟩, hreq, hret⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨hacc, he⟩ := (runTyped_require F _ _ _ _).mp hreq
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hret)
  exact ⟨s'.read, epsilon, opened, s'.sponge, s'.roots, by rw [openRead, hs']; rfl, hopen, hacc⟩

/-- **A typed run of the opening up to its terminal that passes the terminal's check is an
accepted opening**, where its phases of openings agree: the verifier accepts the bytes the run's
scalars and openings give. -/
theorem verifyWith_of_runTyped {shape : Shape} {commitment : Commitment}
    {claim : PcsClaim shape.n} {first : Level} {rest : List Level}
    (hl : ladder shape.n shape.logInvRate = some (first :: rest)) {xs : List E}
    {os : List (List Opening)} {epsilon : E} {opened : OpenEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (whirOpen (first :: rest) shape.n claim.value commitment.oodValue)
        (openState F shape commitment claim first xs os) = some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point.toList
      (oodPointWith (M := Id) F shape commitment.root) epsilon))
    (hag : ∀ phase ∈ os, PhaseAgrees (shake256_320With (M := Id) F) phase) :
    verifyWith (M := Id) F shape commitment claim
      (openBytes F shape commitment claim first rest xs os) = true := by
  have hv : runTyped (m := Id) (shake256_320With (M := Id) F) F
      (openProgram F shape commitment claim (first :: rest))
      (openState F shape commitment claim first xs os) = some (opened.alphas, st') := by
    rw [openProgram, verifyWhir_split, runTyped_bind, hrun]
    show runTyped (m := Id) (shake256_320With (M := Id) F) F
      ((VerifierProgram.require _).bind fun _ ↦ .ret opened.alphas) st' = _
    rw [runTyped_bind, (runTyped_require F _ _ st' _).mpr ⟨hacc, rfl⟩]
    rfl
  obtain ⟨s', hs', hp⟩ := run_typedBytes (shake256_320With (M := Id) F) F _ _ _ _ hv hag [] {}
  rw [List.nil_append] at hs'
  exact (verifyWith_eq_true_iff F commitment claim _ hl).mpr
    ⟨opened.alphas, s', run_eq_some_of_withHash F _ _ hs', hp⟩

/-! ## The verifier on bytes at the rate exponent `1` -/

/-- **The verifier on bytes at the rate exponent `1` accepts exactly the bytes of a claim on `2^n`
words, `16 ≤ n ≤ 32`, whose opening it accepts.** -/
theorem verifyBytesWith_one_iff (bytes proof : Bytes) :
    verifyBytesWith (M := Id) F 1 bytes proof = true ↔
      ∃ (n : ℕ) (commitment : Commitment) (claim : PcsClaim n), 16 ≤ n ∧ n ≤ 32 ∧
        claimBytes ⟨n, 1⟩ commitment claim = bytes ∧
        verifyWith (M := Id) F ⟨n, 1⟩ commitment claim proof = true := by
  rw [verifyBytesWith_eq_true_iff]
  constructor
  · rintro ⟨⟨n, r⟩, commitment, claim, hr, hv, hb, hw⟩
    obtain rfl : r = 1 := hr
    exact ⟨n, commitment, claim, hv.1, hv.2.1, hb, hw⟩
  · rintro ⟨n, commitment, claim, h16, h32, hb, hw⟩
    exact ⟨⟨n, 1⟩, commitment, claim, rfl,
      (show minVariables ≤ n ∧ n ≤ maxVariables ∧ 1 ≤ 1 ∧ 1 ≤ 4 from
        ⟨h16, h32, le_rfl, by norm_num⟩), hb, hw⟩

end LeanPcs

end
