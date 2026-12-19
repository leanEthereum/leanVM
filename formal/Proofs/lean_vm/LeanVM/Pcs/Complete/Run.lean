module

public import LeanVM.Pcs.Natural
public import LeanVM.Pcs.OpenPruned

/-!
# The prover's run, cut at its hashes

The honest opening hashes (the trees of the levels, the claim's digest, the out-of-domain point)
and runs the duplex (the challenges, the grinds) over one permutation. The transfer to the
random-oracle model wants the two apart, so the run is taken twice:

* `runFromLog`, `proveLog`: the prover's run and the opening, which also return what they
  hashed (`Hints`): the out-of-domain point, the claim's digest and the roots of the trees built.
  Their first component is the statement's `Prover.runFrom` and `Prover.prove` (`fst_runFromLog`,
  `fst_proveLog`).
* `grindRun`: the prover's run with the roots given. It calls the permutation for the duplex and
  the grinds alone, builds no tree, and says whether every proof-of-work search found a nonce.

In `Id`, `grindRun` on the roots of `runFromLog` says whether `runFromLog` made a proof
(`grindRun_runFromLog`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceBelow grindTries)

/-- **What the honest opening hashes**: the out-of-domain point, the digest of the claim's bytes
and the roots of the trees it builds, in order. -/
structure Hints where
  ood : List E
  digest : Digest320
  roots : List Digest320

section Defs

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- `Prover.runFrom` with the roots of the trees it builds, in order, those built before a
failed grind included. -/
def runFromLog (fuel : Nat) {A B : Type} :
    VerifierProgram A → Option (Script B) → Sponge → List (Prover.Tree × Nat) →
      M (Option Bytes × List Digest320)
  | .ret _, _, _, _ => pure (some [], [])
  | .fail, _, _, _ => pure (some [], [])
  | .read k, S, sp, cs => do
    let sp' ← absorb π sp (Script.msgOf S) dsObserve
    let rest ← runFromLog fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.1.map ((Script.msgOf S).toBytes ++ ·), rest.2)
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze π sp
    runFromLog fuel (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceBelow π bits sp fuel with
    | none => pure (none, [])
    | some n => do
      let (_, sponge) ← absorbNonce π sp n
      let rest ← runFromLog fuel k (Script.afterGrind S) sponge cs
      pure (rest.1.map (n.toBytes ++ ·), rest.2)
  | .commit ht _ row k, S, sp, cs => do
    let tree ← Prover.buildTreeM π ht (Script.wordOf S)
    let (low, high) := rootScalars tree.root
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    let rest ← runFromLog fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.1.map (low.toBytes ++ high.toBytes ++ ·), tree.root :: rest.2)
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some [], [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFromLog fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (rest.1.map (· ++ tree.openingBytes row ps), rest.2)

/-- The sponge's seed from the digest of the claim's bytes (`claimSeedWith`). -/
def seedOf (digest : Digest320) : M KeccakState :=
  π (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- `Prover.prove` with what it hashes. -/
def proveLog {shape : Shape} (committed : Prover.Committed shape) (point : Vector E shape.n)
    (fuel : Nat) : M (Option Proof × Hints) :=
  match ladder shape.n shape.logInvRate with
  | none => pure (none, ⟨[], default, []⟩)
  | some levels => do
    let claim := committed.claimAt point
    let oodPoint ← oodPointWith π shape committed.commitment.root
    let digest ← shake256_320With π (claimBytes shape committed.commitment claim)
    let seed ← seedOf π digest
    let verifier :=
      verifyWhir levels shape.n point.toList claim.value oodPoint committed.commitment.oodValue
    let prover := Prover.proveWhir levels shape.n committed.words.toArray point.toList oodPoint
    let r ← runFromLog π fuel verifier (some prover) ⟨seed, [], none⟩
      [(committed.tree, shape.lanes)]
    pure (r.1, ⟨oodPoint, digest, r.2⟩)

/-- **The prover's run with the roots given**: the moves of `Prover.runFrom`, a commitment
taking the next root of `roots`, no tree built. Whether every proof-of-work search found a nonce
below `fuel`. -/
def grindRun (fuel : Nat) {A B : Type} :
    VerifierProgram A → Option (Script B) → Sponge → List (Nat × Word) → List Digest320 → M Bool
  | .ret _, _, _, _, _ => pure true
  | .fail, _, _, _, _ => pure true
  | .read k, S, sp, cs, roots => do
    let sp' ← absorb π sp (Script.msgOf S) dsObserve
    grindRun fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs roots
  | .sample k, S, sp, cs, roots => do
    let (challenge, sponge) ← squeeze π sp
    grindRun fuel (k challenge) (Script.afterSample challenge S) sponge cs roots
  | .grind bits k, S, sp, cs, roots => do
    match ← findNonceBelow π bits sp fuel with
    | none => pure false
    | some n => do
      let (_, sponge) ← absorbNonce π sp n
      grindRun fuel k (Script.afterGrind S) sponge cs roots
  | .commit ht _ _ k, S, sp, cs, roots => do
    let (low, high) := rootScalars (roots.headD default)
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    grindRun fuel k (Script.afterCommit S) sp1 (cs ++ [(ht, Script.wordOf S)]) roots.tail
  | .query i ps k, S, sp, cs, roots => match cs[i]? with
    | none => pure true
    | some (height, word) =>
      let rows := ps.map fun x ↦ word (x % 2 ^ height)
      grindRun fuel (k rows) (Script.afterQuery rows S) sp cs roots

end Defs

/-! ## The first component is the statement's run -/

section Fst

variable {M : Type → Type} [Monad M] [LawfulMonad M] (π : KeccakState → M KeccakState)

/-- **`runFromLog` returns the proof of `Prover.runFrom`.** -/
theorem fst_runFromLog {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Prover.Tree × Nat)),
      Prod.fst <$> runFromLog π grindTries P S sp cs = Prover.runFrom π P S sp cs := by
  induction P with
  | ret a => intro S sp cs; simp [runFromLog, Prover.runFrom]
  | fail => intro S sp cs; simp [runFromLog, Prover.runFrom]
  | read k ih =>
    intro S sp cs
    simp only [runFromLog, Prover.runFrom, ← ih, map_bind, map_pure, bind_map_left]
  | sample k ih =>
    intro S sp cs
    simp only [runFromLog, Prover.runFrom, ← ih, map_bind]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromLog, Prover.runFrom, map_bind]
    refine bind_congr fun r ↦ ?_
    cases r with
    | none => simp
    | some n => simp only [← ih, map_bind, map_pure, bind_map_left]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFromLog, Prover.runFrom, ← ih, map_bind, map_pure, bind_map_left]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromLog, Prover.runFrom]
    rcases cs[i]? with _ | ⟨tree, row⟩
    · simp
    · simp only [← ih, map_bind, map_pure, bind_map_left]

/-- **`proveLog` returns the proof of `Prover.prove`.** -/
theorem fst_proveLog {shape : Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) :
    Prod.fst <$> proveLog π committed point grindTries = Prover.prove π committed point := by
  unfold proveLog Prover.prove
  cases ladder shape.n shape.logInvRate with
  | none => simp
  | some levels =>
    simp only [claimSeedWith, seedOf, ← fst_runFromLog, map_bind, bind_assoc, bind_pure_comp,
      Functor.map_map]

end Fst

/-! ## Through a monad morphism -/

section Natural

open LeanPcs.Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (π : KeccakState → m KeccakState)

include hpure hbind

/-- A monad morphism commutes with `runFromLog`. -/
theorem runFromLog_natural (fuel : Nat) {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Prover.Tree × Nat)),
      φ (runFromLog π fuel P S sp cs) = runFromLog (fun x ↦ φ (π x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [runFromLog, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFromLog, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromLog, hbind, findNonceBelow_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFromLog, hbind, buildTreeM_natural φ hpure hbind]
    refine bind_congr fun tree ↦ ?_
    simp only [hpure, absorb_natural φ hpure hbind, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromLog]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

/-- A monad morphism commutes with `proveLog`. -/
theorem proveLog_natural {shape : Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    φ (proveLog π committed point fuel) = proveLog (fun x ↦ φ (π x)) committed point fuel := by
  unfold proveLog
  split
  · exact hpure _
  · simp only [hbind, hpure, seedOf, oodPointWith_natural φ hpure hbind,
      shake256_320With_natural φ hpure hbind, runFromLog_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
/-- A monad morphism commutes with `grindRun`. -/
theorem grindRun_natural (fuel : Nat) {A B : Type} (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Nat × Word)) (roots : List Digest320),
      φ (grindRun π fuel P S sp cs roots) = grindRun (fun x ↦ φ (π x)) fuel P S sp cs roots := by
  induction P with
  | ret a => intro S sp cs roots; exact hpure _
  | fail => intro S sp cs roots; exact hpure _
  | read k ih =>
    intro S sp cs roots
    simp only [grindRun, hbind, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs roots
    simp only [grindRun, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs roots
    simp only [grindRun, hbind, findNonceBelow_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs roots
    simp only [grindRun, hbind, absorb_natural φ hpure hbind, ih]
  | query i ps k ih =>
    intro S sp cs roots
    simp only [grindRun]
    split
    · exact hpure _
    · exact ih _ _ _ _ _

end Natural

/-! ## In `Id`: the roots given are the roots built -/

/-- **`grindRun` on the roots of `runFromLog` says whether `runFromLog` made a proof**, for every
permutation in `Id`. -/
theorem grindRun_runFromLog (π : KeccakState → Id KeccakState) (fuel : Nat) {A B : Type}
    (P : VerifierProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Prover.Tree × Nat)),
      grindRun (M := Id) π fuel P S sp (cs.map fun c ↦ (c.1.height, c.1.word))
          (runFromLog (M := Id) π fuel P S sp cs).2 =
        (runFromLog (M := Id) π fuel P S sp cs).1.isSome := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih =>
    intro S sp cs
    exact (ih _ _ _ cs).trans (Option.isSome_map ..).symm
  | sample k ih =>
    intro S sp cs
    exact ih _ _ _ cs
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromLog, grindRun]
    cases (findNonceBelow (m := Id) π bits sp fuel : Option E) with
    | none => rfl
    | some n => exact (ih _ _ cs).trans (Option.isSome_map ..).symm
  | commit ht w row k ih =>
    intro S sp cs
    let tree : Prover.Tree := Prover.buildTreeM (M := Id) π ht (Script.wordOf S)
    have h := ih (Script.afterCommit S)
      (absorb (m := Id) π (absorb (m := Id) π sp (rootScalars tree.root).1 dsObserve)
        (rootScalars tree.root).2 dsObserve) (cs ++ [(tree, row)])
    have hh : tree.height = ht := buildTreeM_height π ht _
    have hw : tree.word = Script.wordOf S := buildTreeM_word π ht _
    rw [List.map_append, List.map_cons, List.map_nil] at h
    dsimp only at h
    rw [hh, hw] at h
    exact h.trans (Option.isSome_map ..).symm
  | query i ps k ih =>
    intro S sp cs
    simp only [runFromLog, grindRun, List.getElem?_map]
    cases cs[i]? with
    | none => rfl
    | some c => exact (ih _ _ _ cs).trans (Option.isSome_map ..).symm

end LeanPcs.Complete

end
