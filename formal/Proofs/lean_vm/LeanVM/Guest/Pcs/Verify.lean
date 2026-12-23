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


The verifier on bytes is `LeanVM.Protocol.Pcs.Claim`'s `verifyBytesWith_eq_true_iff`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (WhirEnd)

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
def openRoots (n : ℕ) (commitment : Commitment) (first : Level) :
    List (Digest320 × ℕ × ℕ × ℕ) :=
  [(commitment.root, levelHeight n first.whir, lanes, lanes)]

/-- The program the verifier runs on an opening of the levels `levels`. -/
def openProgram {n : ℕ} (commitment : Commitment) (claim : PcsClaim n)
    (levels : List Level) : VerifierProgram Unit :=
  verifyWhir levels n claim.point.toList claim.value
    (oodPointWith (M := Id) F n commitment.root) commitment.oodValue

/-- The verifier in `Id` is whether what it read of the proof is returned. -/
theorem verifyWith_id {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) :
    verifyWith (M := Id) F commitment claim proof =
      Option.isSome (verifyReadWith (M := Id) F commitment claim proof) := rfl

/-- **What the verifier read of an opening, as a run**: of the program from the claim's seed, every
byte read. -/
theorem verifyReadWith_eq {n : ℕ} (commitment : Commitment) (claim : PcsClaim n)
    (proof : Proof) {first : Level} {rest : List Level} (hl : ladder n = some (first :: rest)) :
    verifyReadWith (M := Id) F commitment claim proof =
      match run (M := Id) F (openProgram F commitment claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F commitment claim, [], none⟩, proof,
            openRoots n commitment first, {}⟩ with
      | some (_, s) => if s.proof.isEmpty then some s.read else none
      | none => none := by
  rw [verifyReadWith, hl]
  rfl

/-- **The verifier accepts exactly when the statement's run of its program returns with every byte
read.** -/
theorem verifyWith_eq_true_iff {n : ℕ} (commitment : Commitment)
    (claim : PcsClaim n) (proof : Proof) {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest)) :
    verifyWith (M := Id) F commitment claim proof = true ↔
      ∃ t, run (M := Id) F (openProgram F commitment claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F commitment claim, [], none⟩, proof,
            openRoots n commitment first, {}⟩ = some ((), t) ∧ t.proof = [] := by
  rw [verifyWith_id, verifyReadWith_eq F commitment claim proof hl]
  generalize run (M := Id) F (openProgram F commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F commitment claim, [], none⟩, proof,
      openRoots n commitment first, {}⟩ = o
  rcases o with _ | ⟨⟨⟩, t⟩
  · simp
  · constructor
    · intro h
      refine ⟨t, rfl, ?_⟩
      rcases hp : t.proof with _ | ⟨b, bs⟩
      · rfl
      · simp [hp] at h
    · rintro ⟨t', he, hp⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp [hp]

/-! ## The typed opening -/

/-- The typed state an opening's run starts from: the sponge seeded by the claim, the scalars and
the openings of the proof, and the commitment's root. -/
def openState {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) (first : Level)
    (xs : List E) (os : List (List Opening)) : TypedState :=
  ⟨⟨claimSeedWith (M := Id) F commitment claim, [], none⟩, xs, os,
    openRoots n commitment first⟩

/-- What the verifier reads of an opening it runs to the end: the scalars and the openings. -/
def openRead {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof)
    (first : Level) (rest : List Level) : Option Read :=
  (runWithHash (m := Id) (shake256_320With (M := Id) F) F
    (openProgram F commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F commitment claim, [], none⟩, proof,
      openRoots n commitment first, {}⟩).map (·.2.read)

/-- **What the statement's verifier returns as read of an accepted opening is what its run
read.** -/
theorem openRead_of_verifyReadWith {n : ℕ} {commitment : Commitment}
    {claim : PcsClaim n} {proof : Proof} {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest)) {read : Read}
    (h : verifyReadWith (M := Id) F commitment claim proof = some read) :
    openRead F commitment claim proof first rest = some read := by
  rw [verifyReadWith_eq F commitment claim proof hl, run_eq_withHash] at h
  rw [openRead]
  generalize runWithHash (m := Id) (shake256_320With (M := Id) F) F
    (openProgram F commitment claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F commitment claim, [], none⟩, proof,
      openRoots n commitment first, {}⟩ = o at h ⊢
  rcases o with _ | ⟨u, s⟩
  · cases h
  · dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      rfl
    · cases h

/-- The bytes of a proof from the scalars and the openings of a typed run of the opening. -/
def openBytes {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) (first : Level)
    (rest : List Level) (xs : List E) (os : List (List Opening)) : Bytes :=
  (typedBytes (shake256_320With (M := Id) F) F
      (openProgram F commitment claim (first :: rest))
      (openState F commitment claim first xs os)).1 ++
    (typedBytes (shake256_320With (M := Id) F) F
      (openProgram F commitment claim (first :: rest))
      (openState F commitment claim first xs os)).2

/-- **An accepted opening is a typed run of the opening up to its terminal**, on the scalars and
the openings the verifier read of the proof: it ends with nothing left, and what it returns passes
the terminal's check at the weight of the two batched claims. -/
theorem runTyped_of_verifyWith {n : ℕ} {commitment : Commitment}
    {claim : PcsClaim n} {proof : Proof} {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest))
    (h : verifyWith (M := Id) F commitment claim proof = true) :
    ∃ (read : Read) (epsilon : E) (opened : WhirEnd) (sponge : Sponge)
      (roots : List (Digest320 × ℕ × ℕ × ℕ)),
      openRead F commitment claim proof first rest = some read ∧
      runTyped (m := Id) (shake256_320With (M := Id) F) F
          (whirOpen (first :: rest) n claim.value commitment.oodValue)
          (openState F commitment claim first read.scalars read.openings) =
        some ((epsilon, opened), ⟨sponge, [], [], roots⟩) ∧
      opened.Accepts (batchedWeight claim.point.toList
        (oodPointWith (M := Id) F n commitment.root) epsilon) := by
  obtain ⟨s', hrun, -⟩ := (verifyWith_eq_true_iff F commitment claim proof hl).mp h
  have hs' := withHash_of_run_eq_some F _ _ hrun
  obtain ⟨xs, os, h1, h2, hty⟩ := runTyped_of_run (shake256_320With (M := Id) F) F _ _ _ hs'
  have hxs : s'.read.scalars = xs := by simpa using h1
  have hos : s'.read.openings = os := by simpa using h2
  have hty' := hty [] []
  rw [List.append_nil, List.append_nil, ← hxs, ← hos, openProgram, verifyWhir_split,
    runTyped_bind] at hty'
  obtain ⟨⟨⟨epsilon, opened⟩, st1⟩, hopen, hreq⟩ := Option.bind_eq_some_iff.mp hty'
  obtain ⟨hacc, he⟩ := (runTyped_require F _ _ _ _).mp hreq
  obtain ⟨-, rfl⟩ := Prod.mk.inj he
  exact ⟨s'.read, epsilon, opened, s'.sponge, s'.roots, by rw [openRead, hs']; rfl, hopen, hacc⟩

/-- **A typed run of the opening up to its terminal that passes the terminal's check is an
accepted opening**, where its phases of openings agree: the verifier accepts the bytes the run's
scalars and openings give. -/
theorem verifyWith_of_runTyped {n : ℕ} {commitment : Commitment}
    {claim : PcsClaim n} {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest)) {xs : List E}
    {os : List (List Opening)} {epsilon : E} {opened : WhirEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (whirOpen (first :: rest) n claim.value commitment.oodValue)
        (openState F commitment claim first xs os) = some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point.toList
      (oodPointWith (M := Id) F n commitment.root) epsilon))
    (hag : ∀ phase ∈ os, PhaseAgrees (shake256_320With (M := Id) F) phase) :
    verifyWith (M := Id) F commitment claim
      (openBytes F commitment claim first rest xs os) = true := by
  have hv : runTyped (m := Id) (shake256_320With (M := Id) F) F
      (openProgram F commitment claim (first :: rest))
      (openState F commitment claim first xs os) = some ((), st') := by
    rw [openProgram, verifyWhir_split, runTyped_bind, hrun]
    exact (runTyped_require F _ _ st' _).mpr ⟨hacc, rfl⟩
  obtain ⟨s', hs', hp⟩ := run_typedBytes (shake256_320With (M := Id) F) F _ _ _ _ hv hag [] {}
  rw [List.nil_append] at hs'
  exact (verifyWith_eq_true_iff F commitment claim _ hl).mpr
    ⟨s', run_eq_some_of_withHash F _ _ hs', hp⟩

end LeanPcs

end
