import LeanVM.Prover.Fast.Prover
import LeanVM.Protocol.Compile.Prover
import LeanVM.Protocol.WithHash
import LeanVM.Protocol.Compile.Rom.Sound
import LeanVM.Protocol.Compile.Rom.SoundG
import LeanVM.Protocol.Compile.Rom.RunC
import LeanVM.Protocol.Compile.Cost
import LeanVM.Protocol.Compile.SpecRules.Leaves
import LeanVM.Protocol.Compile.SpecRules.Cert
import LeanVM.Protocol.Field

/-!
# Tests: the compiled verifier

The parts, in order:

* Honest prover tests
* Random-oracle theorem tests
* Specification calculus tests
-/

/-!
## Honest prover tests

A tiny verifier program: read one scalar, commit a two-row matrix of two-word rows, check a
three-bit proof of work, sample a challenge, open the matrix at the position the low bit of the
challenge's first limb names, and accept iff the opened row is the strategy's row at that
position. The honest prover at Keccak-256 and Keccak-f[1600] produces a proof the compiled verifier
accepts (`#guard`, compiled), and the completeness theorem, instantiated with the interactive
completeness and shape proofs of the strategy, says so for every proof the prover can produce.
Then the load-bearing checks: a tampered leaf, a tampered sibling, the other row, a tampered root,
an opening missing or cut short and an extra byte are rejected, and so is the honest proof
of a strategy that loses interactively; a commitment whose proofs carry one word of a leaf takes a
matrix whose leaves start with a zero, and no other; a fuel too small for the proof-of-work search
makes the prover fail, while a zero-bit proof of work passes at the first nonce; the nonce found is
the smallest that passes. A tree's pruned opening at positions with a repeat, paired and read
siblings at one level, is accepted, and rejected with a read sibling or the repeated leaf tampered.
-/

namespace LeanVMTests.Protocol.Compile.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.KeccakHash

/-- The word `n`. -/
def w (n : ℕ) : K := K.ofBits n

/-- The committed matrix: two rows of two words, read modulo two. -/
def word0 : Word := fun p ↦ if p % 2 = 0 then [w 5, w 6] else [w 7, w 8]

/-- The position a challenge names: its first limb as a number. -/
def pos (c : E) : ℕ := (c.limb 0).toBitVec.toNat

/-- The verifier after the proof of work, with `bits` bits of work. -/
def prog (bits : ℕ) : VerifierProgram Bool :=
  .read fun _ ↦ .commit 1 2 2 (.grind bits (.sample fun c ↦
    .query 0 [pos c % 2] fun rows ↦ .ret (decide (rows = [word0 (pos c % 2)]))))

/-- The honest strategy: the scalar `3`, then `word0`. -/
def strat : Strategy where
  msg := fun _ ↦ E.ofLimbs (w 3) 0 0
  word := fun _ ↦ word0

/-- The seed of the sponge. -/
def seed : KeccakState := keccakF1600 (seedInput (keccak256 [0x6c, 0x65, 0x61, 0x6e]) default)

/-! ### Interactive completeness -/

theorem complete (bits : ℕ) (chal : List Ev → E) : runI (prog bits) strat chal = some true := by
  simp [runI, Strategy.runFrom, prog, strat, answer, commits]

theorem shaped (bits : ℕ) (chal : List Ev → E) : shapedI (prog bits) strat chal := by
  have hw : WellShaped 2 word0 := fun p ↦ by
    unfold word0
    split <;> rfl
  simp only [shapedI, Strategy.ShapedFrom, prog, strat, answer]
  refine ⟨rowShaped_self.mpr hw, ?_, trivial⟩
  intro c hc q hq
  simp [commits] at hc
  subst hc
  rw [List.mem_singleton.mp hq]
  exact Nat.mod_lt _ (by norm_num)

/-! ### Each proof of work is followed at once by a challenge -/

section GrindThenSample

variable {α : Type}

theorem gts_ret (a : α) : GrindThenSample (.ret a : VerifierProgram α) := by
  intro l b k hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e es => cases e <;> simp [VerifierProgram.after] at hl

theorem gts_read {f : E → VerifierProgram α} (h : ∀ x, GrindThenSample (f x)) :
    GrindThenSample (.read f) := by
  intro l b k hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e es => cases e <;> simp [VerifierProgram.after] at hl; exact h _ _ _ _ hl

theorem gts_sample {f : E → VerifierProgram α} (h : ∀ c, GrindThenSample (f c)) :
    GrindThenSample (.sample f) := by
  intro l b k hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e es => cases e <;> simp [VerifierProgram.after] at hl; exact h _ _ _ _ hl

theorem gts_query {i : ℕ} {ps : List ℕ} {f : List (List K) → VerifierProgram α}
    (h : ∀ rows, GrindThenSample (f rows)) : GrindThenSample (.query i ps f) := by
  intro l b k hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e es => cases e <;> simp [VerifierProgram.after] at hl; exact h _ _ _ _ hl

theorem gts_commit {hgt w r : ℕ} {p : VerifierProgram α} (h : GrindThenSample p) :
    GrindThenSample (.commit hgt w r p) := by
  intro l b k hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e es =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hl
    split at hl
    · exact h _ _ _ hl
    · cases hl

theorem gts_grind {bits : ℕ} {f : E → VerifierProgram α} (h : ∀ c, GrindThenSample (f c)) :
    GrindThenSample (.grind bits (.sample f)) := by
  intro l b k hl
  cases l with
  | nil =>
    simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.grind.injEq] at hl
    exact ⟨f, hl.2.symm⟩
  | cons e es =>
    cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hl
    split at hl
    · exact gts_sample h _ _ _ hl
    · cases hl

end GrindThenSample

theorem grindThenSample (bits : ℕ) : GrindThenSample (prog bits) :=
  gts_read fun _ ↦ gts_commit (gts_grind fun _ ↦ gts_query fun _ ↦ gts_ret _)

/-! ### The honest proof is accepted -/

/-- The honest proof with a three-bit proof of work and a search of at most 1000 nonces. -/
def proof? : Option Proof := prove keccak256 keccakF1600 (prog 3) strat seed 1000

/-- Accept a possibly missing proof. -/
def accepts (bits : ℕ) : Option Proof → Bool
  | some π => runProofWithHash (m := Id) keccak256 keccakF1600 (prog bits) seed π
  | none => false

#guard proof?.isSome
#guard accepts 3 proof?
/- Two scalars of `24` bytes (the scalar, the nonce), the root's `32` bytes, one row of two words
of `8` bytes and one sibling of `32` bytes. -/
#guard proof?.map (·.length) = some (2 * 24 + 32 + 2 * 8 + 32)

/-- Completeness at Keccak: every proof the prover produces is accepted. -/
theorem proof_accepted {π : Proof} (h : proof? = some π) :
    runProofWithHash (m := Id) keccak256 keccakF1600 (prog 3) seed π = true :=
  runProof_prove keccak256 keccakF1600 (prog 3) strat seed 1000 (grindThenSample 3) (complete 3)
    (shaped 3) h

/-! ### The nonce is the smallest that passes -/

/-- The front of a proof: the scalar, the root and the nonce. -/
def front (π : Proof) : Option (E × Digest256 × E) := do
  let (x, rest) ← takeScalar π
  let (root, rest) ← takeDigest rest
  let (n, _) ← takeScalar rest
  pure (x, root, n)

/-- The sponge at the proof of work: after the scalar and the root's two halves. -/
def grindState (x : E) (root : Digest256) : Sponge :=
  [x, (digestHalves root).1, (digestHalves root).2].foldl
    (fun sp y ↦ absorbI keccakF1600 sp y dsObserve) ⟨seed, [], none⟩

/-- The nonce is the first `m` below the fuel that passes, and every smaller `m` fails. -/
def smallestNonce (π : Proof) : Bool :=
  match front π with
  | some (x, root, n) =>
    let ok := fun m ↦ powOk 3 (powStep keccakF1600 (grindState x root) (nonceOf m)).1
    match (List.range 1000).find? ok with
    | some m => n == nonceOf m && ok m && (List.range m).all (! ok ·)
    | none => false
  | none => false

#guard proof?.map smallestNonce == some true

/-! ### Mutations rejected

The proof's bytes: the scalar at `0`, the root at `24`, the nonce at `56`, then the opening, read
from the back: the sibling at `80` and the opened row at `112`. -/

/-- Change the byte at `i`. -/
def flip (i : ℕ) (π : Proof) : Proof := π.modify i (· + 1)

/- A tampered leaf word. -/
#guard !accepts 3 (proof?.map (flip 112))

/- A tampered sibling. -/
#guard !accepts 3 (proof?.map (flip 80))

/- The other row in place of the opened one, with the opened row's sibling. -/
#guard !accepts 3 (proof?.map fun π ↦ π.take 112 ++
  (if π.drop 112 = (word0 0).flatMap K.toBytes then word0 1 else word0 0).flatMap K.toBytes)

/-- A strategy that commits another matrix: interactively it loses, since the row it opens is not
`word0`'s. -/
def badStrat : Strategy where
  msg := strat.msg
  word := fun _ _ ↦ [w 9, w 9]

/- Its honest proof authenticates, and the verdict rejects. -/
#guard (prove keccak256 keccakF1600 (prog 3) badStrat seed 1000).isSome
#guard !accepts 3 (prove keccak256 keccakF1600 (prog 3) badStrat seed 1000)

/- A tampered root. -/
#guard !accepts 3 (proof?.map (flip 24))

/- An opening missing. -/
#guard !accepts 3 (proof?.map (·.take 80))

/- An opening cut short. -/
#guard !accepts 3 (proof?.map (·.dropLast))

/- An extra byte at the end. -/
#guard !accepts 3 (proof?.map (· ++ [0]))

/-! ### A pruned opening at several positions

A tree of height three opened at `[3, 0, 3, 1, 6]`. Read from the back: the leaves `0`, `1`, `3`, `6` at `144`,
`128`, `112`, `96`; at level `0`, where nodes `0` and `1` pair up, the siblings of `3` and `6` at `64` and `32`; at
level `1`, where nodes `0` and `1` pair up, the sibling of `3` at `0`; nothing at level `2`, where `0` and `1` pair
up. -/

/-- Eight rows of two words. -/
def word8 : Word := fun p ↦ [w p, w (p + 8)]

/-- Their Merkle tree. -/
def tree8 : LeanVM.Prover.Tree := LeanVM.Prover.buildTreeM (m := Id) keccakF1600 3 word8

/-- The positions opened. -/
def ps8 : List ℕ := [3, 0, 3, 1, 6]

/-- `openWith` reads all of `bytes`, each opening the row at its position, its path climbing to the root. -/
def opens8 (bytes : Bytes) : Bool :=
  match Id.run (openWith keccakF1600 tree8.root 3 2 2 ps8 bytes) with
  | some (ops, []) => decide (ops.map (·.leaf) = ps8.map word8) && ops.all fun o ↦ decide
      (Id.run (climb keccakF1600 (Id.run (merkleLeafDigestWith keccakF1600 o.leaf)) o.leafIndex o.path) =
        tree8.root)
  | _ => false

/-- The honest opening. -/
def bytes8 : Bytes := tree8.openingBytes 2 ps8

#guard bytes8.length = 4 * 16 + 3 * 32
#guard opens8 bytes8

/- A tampered sibling read at level `0`. -/
#guard !opens8 (flip 64 bytes8)

/- A tampered leaf of the repeated position `3`. -/
#guard !opens8 (flip 112 bytes8)

/-! ### A commitment whose proofs carry one word of a leaf -/

/-- `prog` with one word of each leaf in the proof, and the row the verifier expects. -/
def progRow (expect : ℕ → List K) : VerifierProgram Bool :=
  .read fun _ ↦ .commit 1 2 1 (.grind 3 (.sample fun c ↦
    .query 0 [pos c % 2] fun rows ↦ .ret (decide (rows = [expect (pos c % 2)]))))

/-- A matrix whose leaves start with a zero. -/
def wordZ : Word := fun p ↦ if p % 2 = 0 then [0, w 6] else [0, w 8]

/-- The proof of a strategy committing `word` against `progRow`, accepted or not. -/
def acceptsRow (word : Word) : Bool :=
  match prove keccak256 keccakF1600 (progRow word) ⟨strat.msg, fun _ ↦ word⟩
    seed 1000 with
  | some π => runProofWithHash (m := Id) keccak256 keccakF1600 (progRow word) seed π
  | none => false

/- The leaves that start with a zero are rebuilt; the others are not. -/
#guard acceptsRow wordZ
#guard !acceptsRow word0

/- One word a row: eight bytes fewer than `prog`'s proof. -/
#guard (prove keccak256 keccakF1600 (progRow wordZ) ⟨strat.msg, fun _ ↦ wordZ⟩
  seed 1000).map (·.length) = some (2 * 24 + 32 + 8 + 32)

/-! ### When the prover fails -/

/- No nonce below the fuel: the three-bit search with no fuel fails. -/
#guard (prove keccak256 keccakF1600 (prog 3) strat seed 0).isNone

/- A zero-bit proof of work passes at the first nonce, `0`. -/
#guard accepts 0 (prove keccak256 keccakF1600 (prog 0) strat seed 1)

/-- The search fails exactly when no nonce below the fuel passes. -/
example (sp : Sponge) : findNonce keccakF1600 3 sp 0 = none :=
  (findNonce_eq_none_iff keccakF1600 3 sp 0).mpr fun _ h ↦ absurd h (by omega)

end LeanVMTests.Protocol.Compile.Prover

/-!
## Random-oracle theorem tests

Statement locks for the random-oracle theorem of the compiled verifier and its parts: the
uniformity of the squeezed challenge, the proof-of-work fraction, the counts of failing answers,
the potential's step inequalities and final inequality, and `romSound` itself.

Then the theorem end to end on a tiny verifier program: read one scalar `x`, sample one
challenge `c`, accept iff `c = x`. Its doom certificate (`toyCert`) is "the history is empty or
is one scalar": a group escapes it only if the challenge hits the scalar, with probability
`1/|E|`. The seeding (a family of one statement, `toySeeds`) hashes fixed bytes, then permutes
the digest into the sponge's first state; the compiled verifier makes three queries on every
proof (`toy_queryBound`): the hash, the seed's permutation and the squeeze, the scalar waiting in
the sponge. Every accepted proof has a doomed boundary prefix (the empty history), so `romSound`
bounds the acceptance probability of every adversary with `Q_A` queries by
`(Q_A + 3) · 2^-192 + (Q_A + 3)(Q_A + 4) / 2^255` (`toy_accept_le`), instantiated also at a concrete
adversary. Negative checks: the trivial doom predicate is not a certificate (the verdict refutes
doom: `Cert.final` is load-bearing); a 70-bit proof of work passes on a zero lane, which is
why the discount is `2^-min(b, 64)` and not `2^-b`; extraction from no answers gives zero
rows.
-/

namespace LeanVMTests.Protocol.Compile.RomSound

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Rom LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ### Statement locks -/

example (f : E → ℝ≥0∞) :
    (∑ u : KeccakState, f (challengeOf u)) / Fintype.card KeccakState = (∑ c : E, f c) / Fintype.card E :=
  sum_challengeOf_div f

example (b : ℕ) :
    (∑ u : KeccakState, ind (powOk b (Keccak.lane u 3) = true)) / Fintype.card KeccakState ≤
      2⁻¹ ^ min b 64 :=
  sum_powOk_div_le b

example : Fintype.card Digest256 = 2 ^ 256 := card_digest 4

example : Fintype.card KeccakState = 2 ^ 1600 := card_kstate

example {X : Type} (σ : Seeds X) (ℓ : Log 4) (x : Bytes) :
    ∑ u, ind (BadH σ.refsOf ℓ x u) ≤ ((4 + σ.offs.length) * (ℓ.length + 1) : ℕ) :=
  sum_badH_le σ.refsOf ℓ x

example (ℓ : Log 4) (s : KeccakState) :
    (∑ u, ind (BadF ℓ s u)) / Fintype.card KeccakState ≤
      ((2 * ℓ.length + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 :=
  sum_badF_div_le HashKit.keccak ℓ s

example {X : Type} {P : VerifierProgram Bool} (D : List Ev → Prop) (σ : Seeds X) (ℓ : Log 4) (x :
    Bytes) :
    (∑ u, pot D σ.gen P (ℓ ++ [.inl (x, u)])) / Fintype.card Digest256 ≤
      pot D σ.gen P ℓ + ((4 + σ.offs.length) * (ℓ.length + 1) : ℕ) / 2 ^ 256 :=
  step_ineqH D ℓ x

example {X : Type} {P : VerifierProgram Bool} (C : Cert P) (σ : Seeds X) {εmax : ℝ≥0∞}
    (hε : ∀ h, 2⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) (ℓ : Log 4) (t : KeccakState)
    (ht : lookF ℓ t = none) :
    (∑ u, pot C.D σ.gen P (ℓ ++ [.inr (t, u)])) / Fintype.card KeccakState ≤
      pot C.D σ.gen P ℓ + (εmax + ((4 + σ.offs.length) * (ℓ.length + 1) : ℕ) / 2 ^ 256) :=
  step_ineqF C hε ℓ t ht

example {X : Type} {P : VerifierProgram Bool} (C : Cert P) (σ : Seeds X) : pot C.D σ.gen P [] = 0 :=
  pot_nil C.D σ.gen P

example {X : Type} {P : VerifierProgram Bool} (C : Cert P) {σ : Seeds X} {ℓ : Log 4}
    (hf : ¬ Fail σ.refsOf ℓ)
    (hfit : RowsFit P)
    (hε1 : ∀ h, grindBits h = 0 → C.ε h < 1) {x : X} {π : Proof} (hroot : RootOk P (σ.root x))
    (hv : verify (lookH ℓ) (lookF ℓ) (σ.seed x) (nodeAt P (σ.root x)) π = some true)
    (hbad : ∃ h₀, h₀ <+: extractedFrom (lookH ℓ) (lookF ℓ) (σ.seed x) (nodeAt P (σ.root x))
      (σ.root x) π ∧ (σ.root x).length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀) :
    1 ≤ pot C.D σ.gen P ℓ :=
  final_ineq C hf hfit hε1 hroot hv id hbad

example {X : Type} (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV) :
    Pr{let z ← romExperiment A (verifierFam σ P)}[z.1.2 = true ∧ Doomed C σ z.1.1 z.2] ≤
      (QA + QV : ℕ) * εmax + ((4 + σ.offs.length) * ((QA + QV) * (QA + QV + 1)) : ℕ) / 2 ^ 257 :=
  romSound P C σ hroot hfit εmax hε A QA hA QV hV

/-- The general form, at a hash kit: statement-given roots, completed leaves, a programmed hash,
any verifier whose acceptance gives an accepting seeded run. -/
example {dw : ℕ} {kit : HashKit dw} {X : Type} (P : VerifierProgram Bool) {G : List Ev → Prop}
    (C : CertG P G) (σ : SeedsGen kit X) [DecidablePred σ.prog] (cmp : Completion)
    (hcmp : cmp.Fits P) (hroot : RootOkGen P σ) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) (O : Bytes → Digest dw)
    (A : OracleComp (HashCalls dw) (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (V : X × Proof → OracleComp (HashCalls dw) Bool) (QV : ℕ)
    (hV : ∀ z, IsTotalQueryBound (V z) QV)
    (hacc : ∀ z ℓ, ¬ Fail σ.toHashRefs ℓ → Rom.ProgLog σ.prog O ℓ →
      simulateQ (lookImpl ℓ) (V z) = some true →
        AcceptsGen cmp σ P (kit.hashAt ℓ) (lookF ℓ) z) :
    Pr{let z ← Rom.logExperimentProg σ.prog O A V}[z.1.2 = true ∧
        (DoomedGen C cmp σ (kit.hashAt z.2) (lookF z.2) z.1.1 ∧
          ¬ G (extractedGen cmp σ P (kit.hashAt z.2) (lookF z.2) z.1.1))] ≤
      (QA + QV : ℕ) * εmax +
        ((4 + σ.extra) * ((QA + QV) * (QA + QV + 1)) : ℕ) / 2 ^ (64 * dw + 1) :=
  romSound_logGen P C σ cmp hcmp hroot hfit εmax hε O A QA hA V QV hV hacc _
    fun _ _ _ _ _ h ↦ h

/-- The general form with the programmed entries counted: a programmed query's share `εmax` of the
bound is not spent. -/
example {dw : ℕ} {kit : HashKit dw} {X : Type} (P : VerifierProgram Bool) {G : List Ev → Prop}
    (C : CertG P G) (σ : SeedsGen kit X) [DecidablePred σ.prog] (cmp : Completion)
    (hcmp : cmp.Fits P) (hroot : RootOkGen P σ) (hfit : RowsFit P) (εmax : ℝ≥0∞) (hlt : εmax < 1)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax) (O : Bytes → Digest dw)
    (A : OracleComp (HashCalls dw) (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (V : X × Proof → OracleComp (HashCalls dw) Bool) (QV : ℕ)
    (hV : ∀ z, IsTotalQueryBound (V z) QV)
    (hacc : ∀ z ℓ, ¬ Fail σ.toHashRefs ℓ → Rom.ProgLog σ.prog O ℓ →
      simulateQ (lookImpl ℓ) (V z) = some true →
        AcceptsGen cmp σ P (kit.hashAt ℓ) (lookF ℓ) z)
    [MeasurableSpace (((X × Proof) × Bool) × Log dw)]
    [DiscreteMeasurableSpace (((X × Proof) × Bool) × Log dw)] :
    ∫⁻ z, (ind (z.1.2 = true ∧ (DoomedGen C cmp σ (kit.hashAt z.2) (lookF z.2) z.1.1 ∧
          ¬ G (extractedGen cmp σ P (kit.hashAt z.2) (lookF z.2) z.1.1))) +
        εmax * progCount σ.prog z.2) ∂𝒟[Rom.logExperimentProg σ.prog O A V] ≤
      (QA + QV : ℕ) * εmax +
        ((4 + σ.extra) * ((QA + QV) * (QA + QV + 1)) : ℕ) / 2 ^ (64 * dw + 1) :=
  romSound_logGen_lintegral P C σ cmp hcmp hroot hfit εmax hlt hε O A QA hA V QV hV hacc _
    fun _ _ _ _ _ h ↦ h

/-- The compiled reading at leanVM's kit with the stock completion is the stock one, what it
recorded forgotten, and a program follows a history as its skeleton. -/
example {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
    (F : KeccakState → m KeccakState) (p : VerifierProgram Bool) (s : VerifierProgramState)
    (h : List Ev) :
    (Option.map fun r ↦ (r.1, r.2.core)) <$> runWithHash H F p s =
      runWithHashC HashKit.keccak Completion.stock H F p s.core h :=
  runWithHashC_stock H F p s h

/-! ### A tiny program and its certificate -/

/-- Read a scalar `x`, sample a challenge `c`, accept iff `c = x`. -/
def toyProg : VerifierProgram Bool := .read fun x ↦ .sample fun c ↦ .ret (decide (c = x))

/-- Doom: the history is empty or is one scalar (the challenge is still to come). -/
def toyD (h : List Ev) : Prop := h = [] ∨ ∃ x, h = [Ev.read x]

theorem toy_after_nil : toyProg.after [] = some toyProg := by simp [VerifierProgram.after]

theorem toy_after_read (x : E) :
    toyProg.after [Ev.read x] = some (.sample fun c ↦ .ret (decide (c = x))) := by
  simp [toyProg, VerifierProgram.after]

theorem toy_after_of_toyD {h : List Ev} {p : VerifierProgram Bool} (hD : toyD h)
    (ha : toyProg.after h = some p) :
    p = toyProg ∨ ∃ x, p = .sample fun c ↦ .ret (decide (c = x)) := by
  rcases hD with rfl | ⟨x, rfl⟩
  · rw [toy_after_nil] at ha
    exact Or.inl (Option.some.inj ha).symm
  · rw [toy_after_read] at ha
    exact Or.inr ⟨x, (Option.some.inj ha).symm⟩

theorem toy_esc (x : E) :
    esc toyD [Ev.read x] (.sample fun c ↦ .ret (decide (c = x))) =
      (Fintype.card E : ℝ≥0∞)⁻¹ := by
  rw [esc_sample]
  have hpt : ∀ c : E, esc toyD ([Ev.read x] ++ [Ev.sample c]) (.ret (decide (c = x))) =
      if c = x then 1 else 0 := by
    intro c
    have hD : ¬ toyD [Ev.read x, Ev.sample c] := by
      rintro (h | ⟨y, h⟩) <;> simp at h
    by_cases hc : c = x
    · subst hc
      simp [esc, hD]
    · simp [hc, esc]
  simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]

/-- The doom certificate of the tiny program: a group escapes only if the challenge hits the
scalar. -/
noncomputable def toyCert : Cert toyProg where
  D := toyD
  ε := fun _ ↦ (Fintype.card E : ℝ≥0∞)⁻¹
  read := by
    intro h k x _ ha hD
    rcases hD with rfl | ⟨y, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
    · rw [toy_after_read] at ha; cases ha
  grind := by
    intro h b k _ ha hD
    rcases toy_after_of_toyD hD ha with h1 | ⟨x, h1⟩ <;> cases h1
  commit := by
    intro h ht w r k word _ ha _ hD
    rcases toy_after_of_toyD hD ha with h1 | ⟨x, h1⟩ <;> cases h1
  group := by
    intro h p _ _ ha hp hD
    rcases hD with rfl | ⟨x, rfl⟩
    · rw [toy_after_nil] at ha
      cases ha
      rcases hp with ⟨k, hk⟩ | ⟨i, ps, k, hk⟩ <;> cases hk
    · rw [toy_after_read] at ha
      cases ha
      exact le_of_eq (toy_esc x)
  final := by
    intro h _ ha hD
    rcases toy_after_of_toyD hD ha with h1 | ⟨x, h1⟩ <;> cases h1

/-- The trivial doom predicate is not a certificate: the accepting verdict refutes doom. -/
theorem not_cert_of_always_doomed : ¬ ∃ C : Cert toyProg, ∀ h, C.D h := by
  rintro ⟨C, hC⟩
  have hr1 : toyProg.Reachable [Ev.read 0] := by
    simpa using VerifierProgram.Reachable.read (P := toyProg) 0 VerifierProgram.Reachable.nil
        toy_after_nil
  have hr2 : toyProg.Reachable [Ev.read 0, Ev.sample 0] := by
    simpa using VerifierProgram.Reachable.sample (P := toyProg) 0 hr1 (toy_after_read 0)
  have ha : toyProg.after [Ev.read 0, Ev.sample 0] = some (.ret true) := by
    simp [toyProg, VerifierProgram.after]
  exact C.final hr2 ha (hC _)

/-! ### The compiled toy verifier -/

/-- The seeding: one hash of fixed bytes, then the permutation of the digest. -/
def toySeed : Seed 4 := ⟨[fun _ ↦ [0x6c, 0x65, 0x61, 0x6e]], fun ds ↦ seedInput (ds.getD 0 default) default⟩

/-- The seedings of one statement, rooted at the empty history. -/
def toySeeds : Seeds Unit where
  seed _ := toySeed
  root _ := []
  offs := []
  refs _ ds hl i hi := by
    left
    have h1 : ds.length = 1 := hl
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [toySeed, laneDigest_seedInput]
    rw [List.getD_eq_getElem _ _ (by omega)]
  cap0 _ ds := capOf_seedInput _ _
  inj _ _ x x' _ _ _ _ _ := rfl

theorem toy_rootOk : RootOk toyProg [] :=
  ⟨VerifierProgram.Reachable.nil, trivial, rfl, rfl, by simp [VerifierProgram.after]⟩

theorem nodeAt_toy : nodeAt toyProg [] = toyProg := rfl

/-- The toy program reads no commitment. -/
theorem toy_rowsFit : RowsFit toyProg := by
  intro h ht w r k ha
  rcases h with _ | ⟨e, _ | ⟨e', _ | ⟨e'', h⟩⟩⟩
  · simp [toyProg, VerifierProgram.after] at ha
  · cases e <;> simp [toyProg, VerifierProgram.after] at ha
  · cases e <;> cases e' <;> simp [toyProg, VerifierProgram.after] at ha
  · cases e <;> cases e' <;> cases e'' <;> simp [toyProg, VerifierProgram.after] at ha

/-- The toy program's cost: a read and a sample, `1 + 4` quarters. -/
theorem toy_cost : toyProg.CostLE 0 5 := ⟨by norm_num, fun _ ↦ ⟨le_rfl, fun _ ↦ trivial⟩⟩

/-- The compiled toy verifier makes at most three queries on every proof. -/
theorem toy_queryBound (z : Unit × Proof) :
    IsTotalQueryBound (verifierFam toySeeds toyProg z) 3 :=
  isTotalQueryBound_verifierComp toy_cost toySeed z.2

theorem toy_eps (h : List Ev) :
    (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * toyCert.ε h ≤ (Fintype.card E : ℝ≥0∞)⁻¹ := by
  show (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (Fintype.card E : ℝ≥0∞)⁻¹ ≤ _
  calc (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (Fintype.card E : ℝ≥0∞)⁻¹
      ≤ 1 * (Fintype.card E : ℝ≥0∞)⁻¹ := by
        gcongr
        exact pow_le_one₀ bot_le (ENNReal.inv_le_one.mpr (by norm_num))
    _ = _ := one_mul _

/-- Every proof of the toy verifier is doomed: the empty history is a doomed boundary. -/
theorem toy_doomed (z : Unit × Proof) (c : KeccakCalls.QueryCache) : Doomed toyCert toySeeds z c :=
  ⟨[], List.nil_prefix, le_rfl, trivial, Or.inl rfl⟩

/-- **The random-oracle theorem on the toy program.** Every adversary with at most `QA` queries
makes the compiled toy verifier accept with probability at most
`(QA + 3) · 2^-192 + (QA + 3)(QA + 4) / 2^255`. -/
theorem toy_accept_le (A : OracleComp KeccakCalls (Unit × Proof)) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← romExperiment A (verifierFam toySeeds toyProg)}[z.1.2 = true] ≤
      (QA + 3 : ℕ) * (2 ^ 192 : ℝ≥0∞)⁻¹ + failBound toySeeds.refsOf (QA + 3) := by
  have h := romSound toyProg toyCert toySeeds (fun _ ↦ toy_rootOk) toy_rowsFit _ toy_eps A QA hA 3
    toy_queryBound
  simp only [toy_doomed, and_true, card_E, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- A concrete adversary: one fixed proof, no queries. -/
def toyAdv : OracleComp KeccakCalls (Unit × Proof) := pure ((), [0])

/-- The theorem at the concrete adversary. -/
example : Pr{let z ← romExperiment toyAdv (verifierFam toySeeds toyProg)}[z.1.2 = true] ≤
    (0 + 3 : ℕ) * (2 ^ 192 : ℝ≥0∞)⁻¹ + failBound toySeeds.refsOf (0 + 3) :=
  toy_accept_le _ 0 trivial

/-! ### Negative checks -/

/-- A 70-bit proof of work passes on a zero lane: the predicate tests one 64-bit lane, so for
`b > 64` its success fraction is `2^-64`, and the discount is `2^-min(b, 64)`. -/
example : powOk 70 0 = true := by decide

/-- Extraction from no answers gives the zero row of the width. -/
example (r : Digest256) (ht w p : ℕ) : extract (lookH []) r ht w p = List.replicate w 0 := by
  have : ¬ ∃ o : Merkle.Opening 4,
      Merkle.openOne (m := Option) (lookH []) r ht w p o = some true := by
    rintro ⟨o, ho⟩
    obtain ⟨-, -, ld, hld, -⟩ := (openOne_eq_some_true_iff _ _ _ _ _ _).mp ho
    simp at hld
  simp [extract, pickLeaf, this]

end LeanVMTests.Protocol.Compile.RomSound

/-!
## Specification calculus tests

A small verifier program: read a scalar `x`, sample `c`, check a three-bit proof of work, sample
`d`, and accept iff `c = x` or `d = x`. Its specification is assembled from the leaves and
`Spec.bind` alone: doom is "`c ≠ x`", then "`c ≠ x ∧ d ≠ x`"; the first group escapes with
probability `|E|⁻¹`, the second too, discounted by the proof of work. The doom certificate it
gives has every discounted escape bound at most `|E|⁻¹ = 2^-192`, and its doom holds at the
start and after the prover's scalar.

Then the load-bearing checks:

* the follower's allowance is charged where a sub-program returns in doom (`retDoom`): a proof of
  work followed by a lead of `1` admits no specification with `εmax = 0`;
* the counterexample to the earlier rule, which charged the follower's lead on every return
  within a group: `p` reads a scalar and returns a challenge `x` (`Post`: `x ≠ 0`), `f x` accepts
  iff `x = 0` (`Q`: never), with the follower's lead `1`. The earlier `bind` rule had no
  composite with `εmax = |E|⁻¹`; `Spec.bind` gives one.
-/

namespace LeanVMTests.Protocol.Compile.Spec

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram

noncomputable section

/-- The escape bound of one challenge. -/
def ε0 : ENNReal := (Fintype.card E : ENNReal)⁻¹

theorem ε0_eq : ε0 = (2 ^ 192 : ENNReal)⁻¹ := by
  unfold ε0; rw [card_E]; norm_num

/-- At most one challenge is bad. -/
theorem le_ε0 {s : Finset E} (hs : ∀ a ∈ s, ∀ b ∈ s, a = b) :
    (Fintype.card E : ENNReal)⁻¹ * (s.card : ENNReal) ≤ ε0 := by
  calc (Fintype.card E : ENNReal)⁻¹ * (s.card : ENNReal)
      ≤ (Fintype.card E : ENNReal)⁻¹ * 1 := by
        gcongr; exact_mod_cast Finset.card_le_one.2 hs
    _ = ε0 := mul_one _

/-! ### Statement locks -/

example {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {Q : β → List Ev → Prop} {εmax Lp Lf T : ENNReal}
    (S : Spec p Pre Post εmax Lp Lf) (F : ∀ a, Spec (f a) (Post a) Q εmax Lf T) :
    Spec (p.bind f) Pre Q εmax Lp T :=
  S.bind F

example {Pre : List Ev → Prop} {Post : Unit → List Ev → Prop} {εmax T : ENNReal} (b : ℕ)
    (h : ∀ h₀, Pre h₀ → Post () (h₀ ++ Spec.grindEvs b)) (hT : (2 : ENNReal)⁻¹ ^ b * T ≤ εmax) :
    Spec (grindProofOfWork b) Pre Post εmax (if b = 0 then T else 0) T :=
  Spec.grindP b h hT

open Classical in
example {Pre : List Ev → Prop} {Post : E → List Ev → Prop} {εmax T : ENNReal} (e : ENNReal)
    (h : ∀ h₀, Pre h₀ → (Fintype.card E : ENNReal)⁻¹ *
      ((Finset.univ.filter fun c ↦ ¬ Post c (h₀ ++ [Ev.sample c])).card : ENNReal) ≤ e) :
    Spec sampleChallenge Pre Post εmax (e + T) T :=
  Spec.sampleE e h

example {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
    {εmax T e : ENNReal} (hnm : ∀ {h₀ l q}, p.Reach h₀ l → p.after l = some q → ¬ q.IsMove)
    (he : e < 1) (h : ∀ h₀, Pre h₀ → escRet Post h₀ [] p ≤ e) :
    Spec p Pre Post εmax (e + T) T :=
  Spec.ofNoMove hnm he h

example {P : VerifierProgram Bool} {εmax L : ENNReal}
    (S : Spec P (fun _ ↦ False) (fun b _ ↦ b = false) εmax L 0)
    (hstart : S.D [] [] → S.V [] [] ≤ εmax) (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ grindBits h * S.toCert.ε h ≤ εmax ∧ S.toCert.D = S.D [] :=
  ⟨S.toCert_bound hstart h, S.toCert_D⟩

/-! ### A program and its certificate -/

open Classical in
/-- After `d`: accept iff `c = x ∨ d = x`. -/
def tailP (x c d : E) : VerifierProgram Bool := do
  VerifierProgram.require (c = x ∨ d = x)
  return true

/-- The second group: sample `d`. -/
def secondP (x c : E) : VerifierProgram Bool := do
  let d ← sampleChallenge
  tailP x c d

/-- The proof of work, then the second group. -/
def afterP (x c : E) : VerifierProgram Bool := do
  grindProofOfWork 3
  secondP x c

/-- The first group: sample `c`. -/
def firstP (x : E) : VerifierProgram Bool := do
  let c ← sampleChallenge
  afterP x c

/-- Read `x`, sample `c`, a three-bit proof of work, sample `d`; accept iff `c = x ∨ d = x`. -/
def prog : VerifierProgram Bool := do
  let x ← readScalar
  firstP x

/-- The verdict: rejection. -/
abbrev Rej (b : Bool) (_ : List Ev) : Prop := b = false

/-- After `d`: the program rejects. -/
def tail (x c d : E) : Spec (tailP x c d) (fun _ ↦ c ≠ x ∧ d ≠ x) Rej ε0 0 0 :=
  (Spec.require (Post := fun _ _ ↦ False) fun _ ⟨h1, h2⟩ h ↦ h.elim (fun e ↦ h1 e)
      (fun e ↦ h2 e)).bind'
    fun _ ↦ (Spec.ret true).mono (fun _ h ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- The second group: `d` misses `x`. -/
def second (x c : E) : Spec (secondP x c) (fun _ ↦ c ≠ x) Rej ε0 ε0 0 :=
  ((Spec.sampleE (Post := fun d _ ↦ c ≠ x ∧ d ≠ x) (T := 0) ε0 fun _ hc ↦ le_ε0 fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at ha hb
      rw [ha hc, hb hc]).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind'
    (tail x c)

/-- The proof of work and the second group. -/
def afterC (x c : E) : Spec (afterP x c) (fun _ ↦ c ≠ x) Rej ε0 0 0 :=
  (Spec.grindP (Post := fun _ _ ↦ c ≠ x) 3 (fun _ h ↦ h)
      (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num)))).bind'
    fun _ ↦ second x c

/-- The first group: `c` misses `x`. -/
def first (x : E) : Spec (firstP x) (fun _ ↦ True) Rej ε0 ε0 0 :=
  ((Spec.sampleE (Post := fun c _ ↦ c ≠ x) (T := 0) ε0 fun _ _ ↦ le_ε0 fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha hb
      rw [ha, hb]).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind'
    (afterC x)

/-- The specification of the program from the empty history. -/
def spec : Spec prog (fun h ↦ h = []) Rej ε0 0 0 :=
  (Spec.readE (Post := fun _ _ ↦ True) (fun _ _ _ ↦ trivial) le_rfl).bind' first

/-- The doom certificate of the program. -/
def cert : Cert prog := spec.toCertOfLead

/-- Every escape bound of the certificate, discounted by the proof of work before its group, is
at most `2^-192`. -/
theorem cert_bound (h : List Ev) :
    (2 : ENNReal)⁻¹ ^ grindBits h * cert.ε h ≤ (2 ^ 192 : ENNReal)⁻¹ :=
  (spec.toCertOfLead_bound zero_le h).trans_eq ε0_eq

/-- The certificate's doom holds at the start. -/
theorem cert_D_nil : cert.D [] := by
  rw [cert, Spec.toCertOfLead_D]
  exact spec.start_D [] rfl

/-- The certificate's doom holds after the prover's scalar. -/
theorem cert_D_read (x : E) : cert.D [Ev.read x] :=
  cert.read (h := []) x .nil (by simp [prog, readScalar, after]; rfl) cert_D_nil

/-! ### The follower's allowance is charged at returns in doom -/

/-- A proof of work followed by a lead of `1` has no specification with `εmax = 0`. -/
theorem no_grind_spec :
    Spec (.grind 0 (.ret ()) : VerifierProgram Unit) (fun _ ↦ True) (fun _ _ ↦ True) 0 0 1 →
      False := by
  intro S
  have ha0 : (VerifierProgram.grind 0 (.ret ()) : VerifierProgram Unit).after [] =
      some (.grind 0 (.ret ())) := rfl
  have hr : (VerifierProgram.grind 0 (.ret ()) : VerifierProgram Unit).Reach [] ([] ++ [Ev.grind 0]) :=
    .grind .nil ha0
  have ha1 : (VerifierProgram.grind 0 (.ret ()) : VerifierProgram Unit).after ([] ++ [Ev.grind 0]) =
      some (.ret ()) := by simp [after]
  have hD := S.grind .nil ha0 (S.start_D [] trivial)
  have hV := S.retDoom hr ha1 hD
  have hb := S.bound hr (by simp) (by simp [EndsMove]) hD
  simp only [List.nil_append, grindBits, List.getLast?_singleton, pow_zero, one_mul,
    nonpos_iff_eq_zero] at hb
  simp [hb] at hV

/-! ### The counterexample to the earlier `bind` rule -/

/-- Read a scalar, return a challenge. -/
def p : VerifierProgram E := do let _ ← readScalar; sampleChallenge

open Classical in
/-- Accept iff the challenge is `0`. -/
def f (x : E) : VerifierProgram Unit := if x = 0 then .ret () else .fail

/-- The specification of `p`: the challenge misses `0`, with the follower's lead `0`; the
challenge's escape is charged at the boundary after the read. -/
def specP : Spec p (fun _ ↦ True) (fun x _ ↦ x ≠ 0) ε0 0 0 :=
  (Spec.readE (Post := fun _ _ ↦ True) (fun _ _ _ ↦ trivial) le_rfl).bind' fun _ ↦
    (Spec.sampleE (Post := fun x _ ↦ x ≠ 0) (T := 0) ε0 fun _ _ ↦ le_ε0 fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha hb
      rw [ha, hb]).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

/-- The specification of `f x` from `x ≠ 0`, with lead `0` and the follower's lead `1`. -/
def specF (x : E) : Spec (f x) (fun _ ↦ x ≠ 0) (fun _ _ ↦ False) ε0 0 1 :=
  Spec.ite (fun h ↦ Spec.dead.mono (fun _ hx ↦ hx h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
    fun _ ↦ Spec.fail

/-- The composite: `εmax = |E|⁻¹` with the follower's lead `1`. -/
def specPF : Spec (p.bind f) (fun _ ↦ True) (fun _ _ ↦ False) ε0 0 1 :=
  specP.bind specF

end

end LeanVMTests.Protocol.Compile.Spec
