module

public import LeanVM.Pcs.Weights.State
public import LeanVM.Pcs.Zk.WithHash
public import LeanVM.Protocol.Compile.Rom.RunC

/-!
# The ghost program of leanPCS's verifier

leanPCS's verifier is a `PcsProgram`: the stock language with a completion on each opening
(`Spec/Schemes/LeanPcsVerifier.lean`). The round-by-round analysis and the random-oracle engine
are stated on the stock language (`VerifierProgram`, `CertG`). This file gives the verifier as a
stock program, the ghost, and the compiled reading it is run with.

* `entryI`, `switchTail`, `baseTail`, `whirLevelsI`, `verifyWhirI`: the steps of `verifyWhir` in
  the stock language, each written as the chain of its moves, on the states of
  `LeanVM.Pcs.Weights.State` (`inputState`, `roundsState`, `switchState`). Two things differ. The commitment of the last level is
  declared with leaves of `3 · 2^ℓ + 3` words, the lanes then the three words of the mask lane
  `P_g(x)`, of which the proof carries the first `3 · 2^ℓ`. The base case opens whole leaves with a
  stock `query` and then requires each to be the completion of its lanes (`maskCheck`), where the
  verifier completes the lanes before it hashes them.
* `pcsProgramOn shape levels`, `pcsProgramI shape`: the ghost of an opening. It starts with the
  statement: the commitment of level `0`, then the point, the two out-of-domain points of the
  commitment, the value and the two values of the commitment, as scalars (`rootHistory`). The
  verifier's run starts after them.
* `pcsCmp`: the completion of leanPCS, a `Completion` of the engine
  (`LeanVM.Protocol.Compile.Rom`), read off the verifier's own program (`completionAt`).
* `pcsRunWithHash_eq_runWithHashC`: the verifier's run is the ghost's, in the engine's reading
  `runWithHashC`.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option warningAsError false -- TODO(WP-S): remove with the last `sorry`

@[expose] public section

/-! ## The steps in the stock language -/

/-- **Steps 1 to 3** up to the fold challenges: the mask sum `μ̃`, the batching challenge `ε`, and
the `ℓ` sumcheck rounds on `μ̃ + ε μ`, `μ = claimOf ε`. It returns `ε`, the fold challenges and the
claim the rounds leave. The state after them is `roundsState`. -/
def entryI (folds : Nat) (claimOf : E → E) : VerifierProgram (E × List E × E) :=
  VerifierProgram.readScalar >>= fun maskSum ↦ VerifierProgram.sampleChallenge >>= fun epsilon ↦
    sumcheck (maskSum + epsilon * claimOf epsilon) 3 (List.replicate folds none) >>= fun r ↦
      VerifierProgram.ret (epsilon, r)

/-- The verifier's batch of the opened leaves of a code switch, each folded at `α` with
`eqs = eqKernel α`. -/
def batchedI (index : Nat) (eqs queryWeights : List E) (leaves : List (List K)) : E :=
  sumE (List.zipWith (fun leaf queryWeight ↦
    queryWeight * dot eqs (if index = 0 then leaf.map ofK else extRow leaf)) leaves queryWeights)

/-- **Step 4** after the rounds `alphas`, in the state `s`: the next commitment, declared with
leaves of `width` words of which the proof carries the `3 · 2^ℓ` words of the lanes, the
out-of-domain point and the pad weights, the out-of-domain value, the grind, the queries, `λ` and
the openings. It continues with the next state (`switchState`) and the pad weights. -/
def switchTail {A : Type} (index : Nat) (level next : Level) (width : Nat) (s : WhirState)
    (alphas : List E) (k : WhirState → List E → VerifierProgram A) : VerifierProgram A :=
  VerifierProgram.readCommitment next.logDomain width (3 * 2 ^ next.fold) >>= fun _ ↦
  (VerifierProgram.sampleChallenges level.logLaneLen >>= fun oodPoint ↦
    VerifierProgram.sampleChallenges level.padLen >>= fun betas ↦
      VerifierProgram.ret (oodPoint, betas)) >>= fun ob ↦
  VerifierProgram.readScalar >>= fun oodValue ↦
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
  sampleQueries level.logDomain level.queries >>= fun queries ↦
  VerifierProgram.sampleChallenge >>= fun lam ↦
  VerifierProgram.queryOpenings index queries >>= fun leaves ↦
  k (switchState level s ob.1 ob.2 lam queries (s.claim + lam * oodValue + lam * lam *
    batchedI index (eqKernel alphas) (powers lam queries.length) leaves)) ob.2

/-- **The completed leaf** of the base case: the lanes `row` of leaf `x`, then the three words of
`P_g(x) = P_answer(x) + γ* P_F(x)`. -/
def completeLeaf (level : Level) (eqs : List E) (gammaStar : E) (answer : List E) (x : Nat)
    (row : List K) : List K :=
  let gAtLeaf := novelEval (toCoefficientOrder level answer) (subspaceAtLeaf level x) +
    gammaStar * dot eqs (extRow row)
  row ++ [gAtLeaf.c0, gAtLeaf.c1, gAtLeaf.c2]

/-- **The check that replaces the completion**: each opened leaf is the completion of its first
`3 · 2^ℓ` words. -/
def maskCheck (level : Level) (eqs : List E) (gammaStar : E) (answer : List E)
    (queries : List Nat) (leaves : List (List K)) : Prop :=
  ∀ p ∈ List.zip queries leaves,
    p.2 = completeLeaf level eqs gammaStar answer p.1 (p.2.take (3 * 2 ^ level.fold))

instance (level : Level) (eqs : List E) (gammaStar : E) (answer : List E) (queries : List Nat)
    (leaves : List (List K)) : Decidable (maskCheck level eqs gammaStar answer queries leaves) :=
  inferInstanceAs (Decidable (∀ p ∈ List.zip queries leaves, _))

/-- **Step 5** after the rounds `alphas`, in the state `s`: `μ*`, `γ*`, the disclosed lane, the
grind, the queries, the sumcheck on the main cells and its terminal check, then the openings. The
opening reads whole leaves, and `maskCheck` holds each to the completion the verifier computes. -/
def baseTail (index : Nat) (level : Level) (s : WhirState) (alphas : List E) :
    VerifierProgram Unit :=
  VerifierProgram.readScalar >>= fun muStar ↦
  VerifierProgram.sampleChallenge >>= fun gammaStar ↦
  VerifierProgram.readScalars level.laneLen >>= fun answer ↦
  VerifierProgram.grindProofOfWork Whir.queryGrindingBits >>= fun _ ↦
  sampleQueries level.logDomain level.queries >>= fun queries ↦
  sumcheck (muStar + gammaStar * s.claim + dot s.auxWeight (answer.drop (2 ^ level.mainVars))) 3
    (List.replicate level.mainVars none) >>= fun r ↦
  VerifierProgram.require (s.glued.foldl (fun weight glued ↦
      weight + glued.scalar * glued.weightAt ((s.alphas ++ r.1).drop glued.foldStart)) 0 *
    multilinearEval (answer.take (2 ^ level.mainVars)) r.1 = r.2) >>= fun _ ↦
  VerifierProgram.queryOpenings index queries >>= fun leaves ↦
  VerifierProgram.require (maskCheck level (eqKernel alphas) gammaStar answer queries leaves)

/-- The width of the leaves of the commitment of `next`, `rest` being `next` and the levels after
it: three words a lane, and the three words of the mask lane at the last level. -/
def leafWidth (next : Level) (rest : List Level) : Nat :=
  3 * 2 ^ next.fold + if rest.length = 1 then 3 else 0

/-- **`whirLevels` in the stock language**: the rounds of level `index` (`entryI`), then the code
switch and the next level, or the base case at the last level. -/
def whirLevelsI : (index : Nat) → List Level → (E → WhirState) → VerifierProgram (List (List E))
  | _, [], _ => VerifierProgram.fail
  | index, [level], stateOf =>
    entryI level.fold (fun epsilon ↦ (stateOf epsilon).claim) >>= fun x ↦
      baseTail index level (roundsState level (stateOf x.1) x.1 x.2.1 x.2.2) x.2.1 >>= fun _ ↦
        VerifierProgram.ret []
  | index, level :: next :: rest, stateOf =>
    entryI level.fold (fun epsilon ↦ (stateOf epsilon).claim) >>= fun x ↦
      switchTail index level next (leafWidth next (next :: rest))
        (roundsState level (stateOf x.1) x.1 x.2.1 x.2.2) x.2.1 fun s betas ↦
          whirLevelsI (index + 1) (next :: rest) (fun _ ↦ s) >>= fun rest ↦
            VerifierProgram.ret (betas :: rest)

/-- `verifyWhir` in the stock language. -/
def verifyWhirI (levels : List Level) (claims : List (List E × E)) :
    VerifierProgram (List (List E)) :=
  whirLevelsI 0 levels (inputState claims)

/-! ## The ghost of an opening -/

/-- **The statement's part of the ghost program**: the commitment of level `0`, then the point,
the two out-of-domain points of the commitment, the value and the first value of the commitment,
as scalars. -/
def rootReads (shape : Shape) (levels : List Level) :
    VerifierProgram (List E × List E × List E × E × E) := do
  VerifierProgram.readCommitment ((levels.head?.map (·.logDomain)).getD 0) shape.lanes shape.lanes
  let point ← VerifierProgram.readScalars shape.n
  let ood₁ ← VerifierProgram.readScalars shape.n
  let ood₂ ← VerifierProgram.readScalars shape.n
  let value ← VerifierProgram.readScalar
  let value₁ ← VerifierProgram.readScalar
  return (point, ood₁, ood₂, value, value₁)

/-- **The ghost program of an opening** on `levels`: the statement (`rootReads`, then the second
value of the commitment), then `verifyWhirI` on the three claims. It accepts where the verifier's
run does. -/
def pcsProgramOn (shape : Shape) (levels : List Level) : VerifierProgram Bool :=
  (rootReads shape levels).bind fun r ↦ VerifierProgram.readScalar.bind fun value₂ ↦
    (verifyWhirI levels [(r.1, r.2.2.2.1), (r.2.1, r.2.2.2.2), (r.2.2.1, value₂)]).bind fun _ ↦
      VerifierProgram.ret true

/-- **The ghost program of an opening at a shape**, on the levels of the shape. -/
def pcsProgramI (shape : Shape) : VerifierProgram Bool :=
  match ladder shape.n shape.logInvRate with
  | some levels => pcsProgramOn shape levels
  | none => VerifierProgram.fail

/-- **The root history of a statement**: the events of the ghost program before the verifier's
run. `W₀` is the word under the root of level `0`. -/
def rootHistory (shape : Shape) (first : Level) (W₀ : Word) (point ood₁ ood₂ : List E)
    (value value₁ value₂ : E) : List Ev :=
  Ev.commit first.logDomain shape.lanes W₀ ::
    (point ++ ood₁ ++ ood₂ ++ [value, value₁, value₂]).map Ev.read

/-- The number of events of a root history. -/
def rootLen (n : Nat) : Nat := 3 * n + 4

/-- **The three claims a root history holds**, as `inputClaims` orders them. -/
def rootClaims (n : Nat) (h : List Ev) : List (List E × E) :=
  let scalars := ((h.drop 1).take (3 * n + 3)).filterMap fun e ↦
    match e with
    | Ev.read x => some x
    | _ => none
  [(scalars.take n, scalars.getD (3 * n) 0), ((scalars.drop n).take n, scalars.getD (3 * n + 1) 0),
    ((scalars.drop (2 * n)).take n, scalars.getD (3 * n + 2) 0)]

/-! ## The compiled reading with completed leaves -/

/-- **The completion a `PcsProgram` applies after a history**, on the leaf the stock reading
rebuilds. `rows` holds the number of words the proof carries of a leaf of each commitment so far.
At an opening of commitment `i` the leaf's last `rows[i]` words are completed, and nothing is
done elsewhere. The words of the history's commitments are not read. -/
def PcsProgram.completionAt {A : Type} :
    PcsProgram A → List Nat → List Ev → Nat → List K → List K
  | .query i _ complete _, rows, [] =>
    fun x leaf ↦ complete x (leaf.drop (leaf.length - rows.getD i 0))
  | .read k, rows, Ev.read x :: es => (k x).completionAt rows es
  | .sample k, rows, Ev.sample c :: es => (k c).completionAt rows es
  | .grind _ k, rows, Ev.grind _ :: es => k.completionAt rows es
  | .commit _ _ row k, rows, Ev.commit _ _ _ :: es => k.completionAt (rows ++ [row]) es
  | .query _ _ _ k, rows, Ev.query leaves :: es => (k leaves).completionAt rows es
  | _, _, _ => fun _ leaf ↦ leaf

/-- **The completion of leanPCS** after the history `h` of the ghost program: that of `verifyWhir`
on the claims of the root history. -/
def pcsCmp (shape : Shape) (levels : List Level) (h : List Ev) : Nat → List K → List K :=
  (verifyWhir levels (rootClaims shape.n h)).completionAt [shape.lanes] (h.drop (rootLen shape.n))

section Run

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest256) (F : KeccakState → M KeccakState)

/-- What a run leaves, apart from the declared widths of the leaves: the sponge, the bytes not
read, and what was read. -/
def observed (s : VerifierProgramState) : Sponge × Bytes × Read := (s.sponge, s.proof, s.read)

/-- **The verifier's run is the ghost's**, in the engine's reading. From the state the verifier
starts in, with the root of level `0` as commitment `0`, `pcsRunWithHash` on `verifyWhir` and the
engine's `runWithHashC` with leanPCS's completion on the ghost's node after the statement, from
the statement's root history, reject together and leave the same sponge, bytes and readings. Only
the declared width of the last level's leaves differs. The ghost returns `true` where it
returns. -/
theorem pcsRunWithHash_eq_runWithHashC [LawfulMonad M] (shape : Shape) (levels : List Level)
    (first : Level) (hfirst : levels.head? = some first) (hlen : 2 ≤ levels.length) (W₀ : Word)
    (root : Digest256) (point ood₁ ood₂ : List E) (value value₁ value₂ : E)
    (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) (sponge : Sponge) (proof : Bytes) (read : Read) :
    (Option.map fun r ↦ observed r.2) <$>
        pcsRunWithHash H F (verifyWhir levels [(point, value), (ood₁, value₁), (ood₂, value₂)])
          ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩ =
      (Option.map fun r ↦ observed r.2) <$>
        Rom.runWithHashC (pcsCmp shape levels) H F
          ((verifyWhirI levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind fun _ ↦
            VerifierProgram.ret true)
          ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩
          (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) := by
  sorry -- TODO(WP-S): see the report; follows `PcsProgram.completionAt` along the two programs

end Run

end
end LeanPcs
