/-
  LeanVM.Guest.LeanPcs.Verify

  leanPCS's verifier of an opening proof as a typed run of the opening proof up to its terminal,
  then the terminal's check: both ways.
-/

module

public import LeanVM.Guest.LeanPcs.Split
public import LeanVM.Guest.LeanPcs.Bytes
public import LeanVM.Guest.LeanPcs.Decode
public import LeanVM.Protocol.LeanPcs.Claim
import LeanVM.Protocol.Compile.Prog

/-!
# The verifier of an opening proof, typed

`LeanPcs.verifyReadWith` runs `verifyWhir` on a proof's bytes from the claim's seed. A guest runs
the opening proof up to its terminal (`whirOpen`) on the scalars and the openings the proof holds,
and checks the terminal apart. Over any permutation `F` in `Id`, for a claim on `2^n` words with the
levels `first :: rest` of the size:

* `openState`, `openRoots`: the typed state an opening proof's run starts from, the sponge seeded by
  the claim and the commitment's root as commitment `0`;
* `verifyReadWith_isSome_iff`: the verifier accepts exactly when the statement's run of
  `verifyWhir` returns with every byte read;
* **`runTyped_of_verifyReadWith`**: an accepted proof gives a typed run of `whirOpen` on what the
  verifier read of it (`openRead`), which ends with nothing left and passes the terminal's check;
* **`verifyReadWith_of_runTyped`**: a typed run of `whirOpen` that passes the terminal's check, its
  phases of openings agreeing, gives a proof the verifier accepts (`openBytes`).

The verifier on bytes is `LeanVM.Protocol.LeanPcs.Claim`'s `verifyBytesWith_eq_true_iff`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Whir (WhirEnd)

variable (F : KeccakState → Id KeccakState)

/-! ## The statement's run and the run with SHAKE256-320 -/

/-- The statement's run returns where the run with SHAKE256-320 does. -/
theorem run_eq_some_of_withHash {α : Type} (p : VerifierProgram α) (s : LeanPcsState) {a : α}
    {s' : LeanPcsState}
    (h : runWithHash (m := Id) (shake256_320With (M := Id) F) F p s = some (a, s')) :
    run (M := Id) F p s = some (a, s') := by
  rw [run_eq_withHash, h]

/-- The run with SHAKE256-320 returns where the statement's run does. -/
theorem withHash_of_run_eq_some {α : Type} (p : VerifierProgram α) (s : LeanPcsState) {a : α}
    {t : LeanPcsState} (h : run (M := Id) F p s = some (a, t)) :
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

/-- The roots an opening proof's run starts from: the commitment's, the tree of level `0`. -/
def openRoots (n : ℕ) (commitment : Commitment) (first : Level) :
    List (Digest320 × ℕ × ℕ × ℕ) :=
  [(commitment.root, levelHeight n first.whir, lanes, lanes)]

/-- The program the verifier runs on an opening proof of `2^n` words, of the levels `levels`. -/
def openProgram (n : ℕ) (claim : Claim) (levels : List Level) : VerifierProgram Unit :=
  verifyWhir levels n claim.point claim.value
    (oodPointWith (M := Id) F n claim.commitment.root) claim.commitment.ood

/-- **What the verifier read of an opening proof, as a run**: of the program from the claim's seed,
every byte read. -/
theorem verifyReadWith_eq {n : ℕ} (claim : Claim) (hn : claim.point.length = n)
    (proof : Proof) {first : Level} {rest : List Level} (hl : ladder n = some (first :: rest)) :
    verifyReadWith (M := Id) F claim proof =
      match run (M := Id) F (openProgram F n claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F claim, [], none⟩, proof,
            openRoots n claim.commitment first, {}⟩ with
      | some (_, s) => if s.proof.isEmpty then some s.read else none
      | none => none := by
  subst hn
  simp only [verifyReadWith, hl]
  rfl

/-- **The verifier accepts exactly when the statement's run of its program returns with every byte
read.** -/
theorem verifyReadWith_isSome_iff {n : ℕ} (claim : Claim) (hn : claim.point.length = n)
    (proof : Proof) {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest)) :
    (verifyReadWith (M := Id) F claim proof).isSome = true ↔
      ∃ t, run (M := Id) F (openProgram F n claim (first :: rest))
          ⟨⟨claimSeedWith (M := Id) F claim, [], none⟩, proof,
            openRoots n claim.commitment first, {}⟩ = some ((), t) ∧ t.proof = [] := by
  rw [verifyReadWith_eq F claim hn proof hl]
  generalize run (M := Id) F (openProgram F n claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F claim, [], none⟩, proof,
      openRoots n claim.commitment first, {}⟩ = o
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

/-! ## The typed opening proof -/

/-- The typed state an opening proof's run starts from: the sponge seeded by the claim, the scalars
and the openings of the proof, and the commitment's root. -/
def openState (n : ℕ) (claim : Claim) (first : Level)
    (xs : List E) (os : List (List Opening)) : TypedState :=
  ⟨⟨claimSeedWith (M := Id) F claim, [], none⟩, xs, os, openRoots n claim.commitment first⟩

/-- What the verifier reads of an opening proof it runs to the end: the scalars and the openings. -/
def openRead (n : ℕ) (claim : Claim) (proof : Proof)
    (first : Level) (rest : List Level) : Option Read :=
  (runWithHash (m := Id) (shake256_320With (M := Id) F) F
    (openProgram F n claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F claim, [], none⟩, proof,
      openRoots n claim.commitment first, {}⟩).map (·.2.read)

/-- **What the statement's verifier returns as read of an accepted opening proof is what its run
read.** -/
theorem openRead_of_verifyReadWith {n : ℕ} {claim : Claim} (hn : claim.point.length = n)
    {proof : Proof} {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest)) {read : Read}
    (h : verifyReadWith (M := Id) F claim proof = some read) :
    openRead F n claim proof first rest = some read := by
  rw [verifyReadWith_eq F claim hn proof hl, run_eq_withHash] at h
  rw [openRead]
  generalize runWithHash (m := Id) (shake256_320With (M := Id) F) F
    (openProgram F n claim (first :: rest))
    ⟨⟨claimSeedWith (M := Id) F claim, [], none⟩, proof,
      openRoots n claim.commitment first, {}⟩ = o at h ⊢
  rcases o with _ | ⟨u, s⟩
  · cases h
  · dsimp only at h
    split at h
    · obtain rfl := Option.some.inj h
      rfl
    · cases h

/-- The bytes of a proof from the scalars and the openings of a typed run of the opening proof. -/
def openBytes (n : ℕ) (claim : Claim) (first : Level)
    (rest : List Level) (xs : List E) (os : List (List Opening)) : Bytes :=
  (typedBytes (shake256_320With (M := Id) F) F
      (openProgram F n claim (first :: rest))
      (openState F n claim first xs os)).1 ++
    (typedBytes (shake256_320With (M := Id) F) F
      (openProgram F n claim (first :: rest))
      (openState F n claim first xs os)).2

/-- **An accepted opening proof is a typed run of the opening proof up to its terminal**, on the
scalars and the openings the verifier read of the proof: it ends with nothing left, and what it
returns passes the terminal's check at the weight of the two batched claims. -/
theorem runTyped_of_verifyReadWith {n : ℕ} {claim : Claim} (hn : claim.point.length = n)
    {proof : Proof} {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest))
    (h : (verifyReadWith (M := Id) F claim proof).isSome = true) :
    ∃ (read : Read) (epsilon : E) (opened : WhirEnd) (sponge : Sponge)
      (roots : List (Digest320 × ℕ × ℕ × ℕ)),
      openRead F n claim proof first rest = some read ∧
      runTyped (m := Id) (shake256_320With (M := Id) F) F
          (whirOpen (first :: rest) n claim.value claim.commitment.ood)
          (openState F n claim first read.scalars read.openings) =
        some ((epsilon, opened), ⟨sponge, [], [], roots⟩) ∧
      opened.Accepts (batchedWeight claim.point
        (oodPointWith (M := Id) F n claim.commitment.root) epsilon) := by
  obtain ⟨s', hrun, -⟩ := (verifyReadWith_isSome_iff F claim hn proof hl).mp h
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

/-- **A typed run of the opening proof up to its terminal that passes the terminal's check is a
typed run of the verifier's program**. -/
theorem runTyped_openProgram {n : ℕ} {claim : Claim}
    {levels : List Level} {st : TypedState} {epsilon : E} {opened : WhirEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (whirOpen levels n claim.value claim.commitment.ood) st = some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point
      (oodPointWith (M := Id) F n claim.commitment.root) epsilon)) :
    runTyped (m := Id) (shake256_320With (M := Id) F) F
      (openProgram F n claim levels) st = some ((), st') := by
  rw [openProgram, verifyWhir_split, runTyped_bind, hrun]
  exact (runTyped_require F _ _ st' _).mpr ⟨hacc, rfl⟩

/-- **A typed run of the opening proof up to its terminal that passes the terminal's check is an
accepted opening proof**, where its phases of openings agree: the verifier accepts the bytes the
run's scalars and openings give. -/
theorem verifyReadWith_of_runTyped {n : ℕ} {claim : Claim} (hn : claim.point.length = n)
    {first : Level} {rest : List Level}
    (hl : ladder n = some (first :: rest)) {xs : List E}
    {os : List (List Opening)} {epsilon : E} {opened : WhirEnd} {st' : TypedState}
    (hrun : runTyped (m := Id) (shake256_320With (M := Id) F) F
        (whirOpen (first :: rest) n claim.value claim.commitment.ood)
        (openState F n claim first xs os) = some ((epsilon, opened), st'))
    (hacc : opened.Accepts (batchedWeight claim.point
      (oodPointWith (M := Id) F n claim.commitment.root) epsilon))
    (hag : ∀ phase ∈ os, PhaseAgrees (shake256_320With (M := Id) F) phase) :
    (verifyReadWith (M := Id) F claim (openBytes F n claim first rest xs os)).isSome = true := by
  obtain ⟨s', hs', hp⟩ := run_typedBytes (shake256_320With (M := Id) F) F _ _ _ _
    (runTyped_openProgram F hrun hacc) hag [] {}
  rw [List.nil_append] at hs'
  exact (verifyReadWith_isSome_iff F claim hn _ hl).mpr
    ⟨s', run_eq_some_of_withHash F _ _ hs', hp⟩

end LeanPcs

end
