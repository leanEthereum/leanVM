/-
  Zkvm.Verifier.Deferred

  The deferring verifier, its claims true, is the deployed verifier: a proof the deferring
  verifier accepts under the deployed IV, with true claims on the fixed polynomials, the deployed
  verifier accepts.
-/

module

public import Zkvm.Facts.Verifier
public import Zkvm.Verifier.ClaimHolds
public import Zkvm.Verifier.Claims
public import Iop.RoundByRound.Returns
import Iop.RoundByRound.Prog
import Zkvm.FiatShamir.WithHash
import Zkvm.FiatShamir.WithHashBridge
public import CompPoly.Univariate.Basic
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.QueryTracking.WriterCost
import Snark.Piop.Field
public import Pcs.Statement.Scheme

/-!
# The deferring verifier, its claims true

The deferring verifier (`verifyDeferred`) differs from the deployed one (`verify`) in two
places: its IV is given rather than hashed from the bytecode, and it takes the fixed polynomials'
values from claims (`claimedBytecodeValue c`) instead of computing them (`computedBytecodeValue`).
Under the deployed IV the seeds agree, and where the claims are true (`BytecodeClaim.Holds`) each
claimed value is either refused (the verifier asks at another point) or the computed one. So the
deferring program refines the deployed one (`VerifierProgram.Le`: it does what the deployed one
does, or fails), and an accepted run of it is an accepted run of the deployed verifier
(`verify_of_verifyDeferred`).

The refinement is proved through the verifier's text: `verifyExecution` reads the fixed
polynomials only through `ev` (`verifyBusBalance`), and every other
program it runs is the same on both sides.
-/

namespace LeanVM.Protocol.Compile

open Common Common.Transcript

open LeanVM.Parameters LeanVM.Semantics Common.KeccakHash Iop Snark Common Common.Parameters

@[expose] public section

section

open Iop.VerifierProgram

variable {α β : Type}

/-- **`p` refines `q`**: `p` makes the same moves as `q` and returns what `q` returns, or fails
earlier. -/
inductive _root_.Iop.VerifierProgram.Le : VerifierProgram α → VerifierProgram α → Prop where
  /-- Failing refines anything. -/
  | fail (q : VerifierProgram α) : Iop.VerifierProgram.Le fail q
  /-- A return refines itself. -/
  | ret (a : α) : Iop.VerifierProgram.Le (ret a) (ret a)
  /-- Reading a scalar. -/
  | read {k k' : E → VerifierProgram α} : (∀ x, Iop.VerifierProgram.Le (k x) (k' x)) → Iop.VerifierProgram.Le (VerifierProgram.read k) (VerifierProgram.read k')
  /-- Sampling a challenge. -/
  | sample {k k' : E → VerifierProgram α} : (∀ x, Iop.VerifierProgram.Le (k x) (k' x)) → Iop.VerifierProgram.Le (sample k) (sample k')
  /-- A proof of work. -/
  | grind (bits : ℕ) {k k' : VerifierProgram α} : Iop.VerifierProgram.Le k k' → Iop.VerifierProgram.Le (grind bits k) (grind bits k')
  /-- A commitment. -/
  | commit (height width : ℕ) {k k' : VerifierProgram α} : Iop.VerifierProgram.Le k k' → Iop.VerifierProgram.Le (commit height width k) (commit height width k')
  /-- An opening. -/
  | query (i : ℕ) (positions : List ℕ) {k k' : List (List K) → VerifierProgram α} :
      (∀ rows, Iop.VerifierProgram.Le (k rows) (k' rows)) → Iop.VerifierProgram.Le (VerifierProgram.query i positions k) (VerifierProgram.query i positions k')

theorem _root_.Iop.VerifierProgram.Le.refl : ∀ p : VerifierProgram α, Le p p
  | .ret a => .ret a
  | .fail => .fail _
  | .read k => .read fun x ↦ Iop.VerifierProgram.Le.refl (k x)
  | .sample k => .sample fun x ↦ Iop.VerifierProgram.Le.refl (k x)
  | .grind b k => .grind b (Iop.VerifierProgram.Le.refl k)
  | .commit h w k => .commit h w (Iop.VerifierProgram.Le.refl k)
  | .query i ps k => .query i ps fun r ↦ Iop.VerifierProgram.Le.refl (k r)

/-- Sequencing refines, the continuation at every value the first program may return. -/
theorem _root_.Iop.VerifierProgram.Le.bind_of {p p' : VerifierProgram α} {f g : α → VerifierProgram β} (hp : Le p p')
    (hf : ∀ a, Returns p a → Le (f a) (g a)) : Le (p >>= f) (p' >>= g) := by
  induction hp with
  | fail q => exact .fail _
  | ret a => exact hf a (.ret a)
  | read _ ih => exact .read fun x ↦ ih x fun a h ↦ hf a (.read x h)
  | sample _ ih => exact .sample fun x ↦ ih x fun a h ↦ hf a (.sample x h)
  | grind b _ ih => exact .grind b (ih fun a h ↦ hf a (.grind b h))
  | commit h w _ ih => exact .commit h w (ih fun a h' ↦ hf a (.commit h w h'))
  | query i ps _ ih => exact .query i ps fun r ↦ ih r fun a h ↦ hf a (.query i ps r h)

theorem _root_.Iop.VerifierProgram.Le.bind {p p' : VerifierProgram α} {f g : α → VerifierProgram β} (hp : Le p p') (hf : ∀ a,
    Le (f a) (g a)) :
    Le (p >>= f) (p' >>= g) :=
  hp.bind_of fun a _ ↦ hf a

end

section Run

variable (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)

/-- A refining program's successful run is the refined program's. -/
theorem run_of_le {α : Type} {p q : VerifierProgram α} (hpq : VerifierProgram.Le p q) :
    ∀ {s : VerifierProgramState} {r : α × VerifierProgramState}, runWithHash H F p s = some r → runWithHash H F q s = some r := by
  induction hpq with
  | fail q => intro s r h; simp [runWithHash] at h
  | ret a => intro s r h; exact h
  | read _ ih =>
    intro s r h
    simp only [runWithHash] at h ⊢
    rcases hs : s.stream with _ | ⟨x, xs⟩ <;> rcases hg : s.sponge.ground with _ | g <;>
      simp only [hs, hg] at h ⊢
    · simp [pure] at h
    · simp [pure] at h
    · exact ih x h
    · simp [pure] at h
  | sample _ ih => intro s r h; simp only [runWithHash] at h ⊢; exact ih _ h
  | grind bits _ ih =>
    intro s r h
    simp only [runWithHash] at h ⊢
    rcases hs : s.stream with _ | ⟨n, xs⟩ <;> rcases hg : s.sponge.ground with _ | g <;>
      simp only [hs, hg] at h ⊢
    · simp [pure] at h
    · simp [pure] at h
    · revert h
      generalize absorbNonce F s.sponge n = pr
      obtain ⟨pow, sp⟩ := pr
      intro h
      change (if _ then _ else _) = _ at h
      change (if _ then _ else _) = _
      split at h
      · next hpow => simp only [hpow, ↓reduceIte]; exact ih h
      · simp [pure] at h
    · simp [pure] at h
  | commit height width _ ih =>
    intro s r h
    simp only [runWithHash] at h ⊢
    rcases hs : s.stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩ <;>
      rcases hg : s.sponge.ground with _ | g <;> simp only [hs, hg] at h ⊢
    all_goals first | exact ih h | simp [pure] at h
  | query i ps _ ih =>
    intro s r h
    obtain ⟨root, height, width, phase, rest, rows, hr, ho, hp, h⟩ :=
      (runWithHash_query_eq_some_iff H F i ps _ s r).mp h
    exact (runWithHash_query_eq_some_iff H F i ps _ s r).mpr
      ⟨root, height, width, phase, rest, rows, hr, ho, hp, ih rows h⟩

/-- A refining program's accepted proof is the refined program's. -/
theorem runProof_of_le {P Q : VerifierProgram Bool} (hPQ : VerifierProgram.Le P Q) {seed :
    KeccakState} {π : Proof}
    (h : runProofWithHash H F P seed π = true) : runProofWithHash H F Q seed π = true := by
  unfold runProofWithHash at h ⊢
  revert h
  match hr : runWithHash H F P ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩ with
  | some (true, s) => rw [run_of_le H F hPQ hr]; exact id
  | some (false, _) => intro h; simp at h
  | none => intro h; simp at h

end Run

end
end LeanVM.Protocol.Compile

namespace LeanVM.Protocol.Verifier

open Common

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop Common.KeccakHash Common
  Common.Parameters

@[expose] public section

/-- **`ev` refines `ev'` on the bytecode `bytecode`**: at every point and value, `ev`'s check
passes only where `ev'`'s does. -/
def Evaluations.Le (bytecode : List K) (ev ev' : List K → List E → E → VerifierProgram Unit) :
    Prop :=
  ∀ point value, VerifierProgram.Le (ev bytecode point value) (ev' bytecode point value)

/-- True claims refine the computed values. -/
theorem claimed_le_computed {bytecode : List K} {c : BytecodeClaim} (hc : c.Holds bytecode) :
    Evaluations.Le bytecode (claimedBytecodeValue c) computedBytecodeValue := by
  intro point value
  simp only [claimedBytecodeValue, computedBytecodeValue, VerifierProgram.require]
  split
  · next h =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [show multilinearEval (bytecode.map ofK) c.bytecodePoint = c.bytecodeValue from hc,
      ↓reduceIte]
    exact .ret _
  · exact .fail _

/-- The layout `readAnnouncedSizes` returns carries the bytecode it read. -/
theorem readSizes_bytecode {bytecode : List K} {x : Layout × ℕ}
    (h : VerifierProgram.Returns (readAnnouncedSizes bytecode) x) : x.1.bytecode = bytecode := by
  rw [readAnnouncedSizes_eq] at h
  obtain ⟨_, -, h⟩ := VerifierProgram.returns_bind h
  unfold Iop.liftOption at h
  split at h
  · cases h
  · next o ho =>
    rw [VerifierProgram.returns_ret h]
    have hb := (sizesOf_spec ho).layout
    unfold buildLayout minLogMem maxLogMem at hb
    split at hb
    · simp at hb
    · split at hb
      · simp only [Option.some.injEq] at hb; rw [← hb]
      · simp at hb

theorem verifyBusBalance_le {ev ev' : List K → List E → E → VerifierProgram Unit}
    {layout : Layout} (hev : Evaluations.Le layout.bytecode ev ev') :
    VerifierProgram.Le (verifyBusBalance ev layout) (verifyBusBalance ev' layout) := by
  unfold verifyBusBalance
  refine .bind (.refl _) fun _ ↦ .bind (.refl _) fun _ ↦ .bind (.refl _) fun _ ↦
    .bind (.refl _) fun _ ↦ .bind (.refl _) fun x ↦ ?_
  obtain ⟨_, _, _⟩ := x
  refine .bind (.refl _) fun _ ↦ .bind (.refl _) fun _ ↦ .bind (.refl _) fun _ ↦
    .bind (.refl _) fun _ ↦ .bind (.refl _) fun y ↦ ?_
  obtain ⟨_, _, _⟩ := y
  exact .bind (hev _ _) fun _ ↦ .refl _

/-- **The verifier's run refines with its evaluations.** -/
theorem verifyExecution_le {ev ev' : List K → List E → E → VerifierProgram Unit} {bytecode : List K}
    (hev : Evaluations.Le bytecode ev ev') (publicInput : Digest256) :
    VerifierProgram.Le (verifyExecutionClaims ev bytecode publicInput) (verifyExecutionClaims ev' bytecode publicInput) := by
  unfold verifyExecutionClaims
  refine (VerifierProgram.Le.refl _).bind_of fun x hx ↦ ?_
  obtain ⟨layout, r⟩ := x
  have hb : layout.bytecode = bytecode := readSizes_bytecode hx
  exact .bind (.refl _) fun _ ↦ .bind (.refl _) fun _ ↦
    .bind (verifyBusBalance_le (hb ▸ hev)) fun _ ↦ .refl _

/-- **The deferring verifier, its claims true, is the deployed verifier**: a proof the deferring
verifier accepts under the deployed IV, with a true claim of the bytecode,
the deployed verifier accepts. -/
theorem verify_of_verifyDeferred {bytecode : List K} {publicInput : Digest256} {c : BytecodeClaim}
    {π : Proof} (hc : c.Holds bytecode)
    (h : verifyDeferred bytecode (fiatShamirIv bytecode) publicInput c π = true) :
    verify bytecode publicInput π = true := by
  have hle : VerifierProgram.Le (deferringVerifierProgram c bytecode publicInput) (leanVmVerifierProgram bytecode publicInput) := by
    rw [deferredProgram_eq, leanVmProgram_eq]
    exact .bind (verifyExecution_le (claimed_le_computed hc) publicInput) fun _ ↦ .refl _
  rw [verifyDeferred_eq_withHash] at h
  exact runProof_of_le keccak256 keccakF1600 hle h

end
end LeanVM.Protocol.Verifier
