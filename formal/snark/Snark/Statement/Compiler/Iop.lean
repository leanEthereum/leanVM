/-
  Snark.Statement.Compiler.Iop

  The polynomial IOP compiler over any polynomial commitment scheme: a polynomial IOP on one
  committed stack, as a scalar-only reduction to stack claims, compiled with the scheme's
  commitment, the root's out-of-domain sample and the scheme's opening; the compiled IOP's
  knowledge soundness and completeness from the scheme's contracts (`PolyCommitment.lean`).
-/

module

public import Snark.Statement.Compiler.PolyCommitment

/-!
# Compiling a polynomial IOP with a polynomial commitment scheme

**The polynomial IOP.** The oracle is one stack `q : Column μ`, the values of a multilinear on the
cube. A query is a weight `w`, answered by `Σ_x w(x)·q(x)`; a `StackClaim` `(w, t)` is a query with
its claimed answer `t`. A polynomial IOP is given as a **reduction** (`Reduction`): a public-coin
verifier program that exchanges scalars, challenges and proofs of work only (`ScalarOnly`, a
predicate on the program's nodes: no commitment and no opening) and returns the claims its run
reduces to; the ideal verifier accepts a run returning `cs` when every claim of `cs` holds of `q`.

* **Knowledge soundness** (`Reduction.Sound J μ Valid ε L τ`), round by round, relative to a
  relation `Valid` on stacks: for every set `S` of at most one stack, none valid, and every lead
  `T ≤ τ` of the program run after it, a specification (`Spec`,
  `Common.Statement.Verifier.RoundByRound`) of the reduction from any history after a commitment,
  every group of challenges within `ε` after its grind, lead `L`, follower's lead `T`, ending in
  doom only with fewer than `J` claims, with multiaffine weights, some of them false of every stack
  of `S` (`Refutes`). The bound `τ` is the follower's: the compiled verifier runs the opening right
  after the reduction, whose batching may draw its first challenge in the reduction's last group,
  so the reduction's certificate carries the opening's lead (`PolyCommitment.lead`) under its last
  grind.
* **Completeness** (`Reduction.Complete J μ q S`): the honest script `S` makes the reduction
  return, after any history and for every choice of the challenges, fewer than `J` claims with
  multilinear weights, all holding of `q`.

**The compiled IOP** (`compile C P μ R`, for a scheme `C` and a reduction `P`): the scheme's
commitment (`C.commit μ R`), the root's out-of-domain sample (`oodSample C.oodGrind μ`: a grind,
a point `z ∈ E^μ`, the prover's value `y`, the claim `oodClaim z y` of weight `eq(z, ·)`), the
reduction, then the scheme's opening (`C.opening μ R`) of the reduction's claims with the OOD
claim last (`openingClaims`). Its honest prover (`compiledProver`) commits the stack's word,
answers the OOD point with the stack's extension (`stackAt`), runs the reduction's script beside
the verifier (`Script.alongside`) and opens the claims (`C.honestOpening`).

**Knowledge soundness of the compiled IOP** (`CompiledKnowledgeSound`): for every sound scheme
`C` (`PolyCommitment.Sound`), at admissible sizes, a reduction sound for `Valid` at
`(C.maxClaims, ε, L, C.lead μ R C.maxClaims)` with `L ≤ ε` and `C.err ≤ ε` gives a certificate of
the compiled verifier from the root (`RootedKnowledgeSound`) every group of which is within `ε`
after its grind: the root's commitment creates the doom, and a run accepting in doom is one on
which the composed extractor (`compiledExtractor`, the scheme's extractor on the claims and the
split of the run where the opening starts) returns a valid candidate of the root's word
(`ExtractsValid`). The errors are not added: every group is charged once, `ε` bounding each of
* the OOD point's, `C(L, 2)·μ/|E|` discounted by its grind, within `C.err` by the scheme's OOD
  row;
* the reduction's groups, the first charged its lead `L` at the OOD answer's boundary, the last
  with the opening's lead;
* the opening's own groups, within `C.err` by the scheme's contract.
The proof follows the list decoding: the root binds the prover to at most `C.listMax μ R`
candidates, the OOD sample separates them except within its group's error (distinct stacks have
distinct multilinear extensions), and then at most one candidate answers the OOD claim; the
reduction, run on the invalid one left, refutes it, and every other candidate is refuted by the
OOD claim, which is the opening's pooled relation (`PolyCommitment.Pooled`).

**Completeness of the compiled IOP** (`CompiledComplete`): for every complete scheme
(`PolyCommitment.Complete`), the compiled honest prover makes the compiled verifier accept for
every choice of the challenges, wherever the reduction's script is complete on the stack.

**Scope.** One committed stack and deferred queries: the reduction commits nothing, its queries
are its returned claims, and every claim is opened at the end. A polynomial IOP with several
adaptively committed oracles is not covered: the scheme's contract is for one root, the run's
first commitment (`OnlyRoot`), and each later oracle would need its own binding argument; several
polynomials committed at once are packed into one stack.
-/

@[expose] public section

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The stack's multilinear extension at `z`: `Σ_x eq(z, x)·q(x)` over the cube. -/
def stackAt {μ : ℕ} (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-- The claim of the root's OOD sample: weight `eq(z, ·)`, value `y`. -/
def oodClaim (z : List E) (y : E) : StackClaim := (fun x ↦ eqEval z x, y)

end LeanVM.Protocol.EndToEnd.Front

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (firstWordC stackAt oodClaim)
open LeanVM.Prover (Script)

/-! ## The polynomial IOP -/

/-- **A scalar-only program**: every node is a return, a rejection, a prover's scalar, a challenge
or a proof of work; it commits nothing and opens nothing. -/
inductive ScalarOnly {α : Type} : VerifierProgram α → Prop where
  | ret (a : α) : ScalarOnly (.ret a)
  | fail : ScalarOnly .fail
  | read {k : E → VerifierProgram α} : (∀ x, ScalarOnly (k x)) → ScalarOnly (.read k)
  | sample {k : E → VerifierProgram α} : (∀ c, ScalarOnly (k c)) → ScalarOnly (.sample k)
  | grind (bits : ℕ) {k : VerifierProgram α} : ScalarOnly k → ScalarOnly (.grind bits k)

/-- **A polynomial IOP on one committed stack, as a reduction**: a scalar-only public-coin verifier
program returning the stack claims its run reduces to. -/
structure Reduction where
  /-- The verifier's program, returning the claims. -/
  prog : VerifierProgram (List StackClaim)
  /-- It reaches the stack only through the claims it returns. -/
  scalarOnly : ScalarOnly prog

/-- **Every stack of `S` violates one of the claims `cs`.** -/
def Refutes (μ : ℕ) (S : Set (Column μ)) (cs : List StackClaim) : Prop :=
  ∀ q ∈ S, ∃ c ∈ cs, ¬ StackClaim.Holds μ c q

/-- **The reduction is knowledge sound, round by round**, for the relation `Valid` on stacks of `μ`
variables: for every finite set `S` of at most one stack, none valid, and every lead `T ≤ τ` of
what follows, from any history after a commitment, every group of challenges escapes doom within
`ε` after its grind, with lead `L`, and where the reduction returns in doom its claims are fewer
than `J`, with multiaffine weights, some of them false of every stack of `S`. -/
def Reduction.Sound (P : Reduction) (J μ : ℕ) (Valid : Column μ → Prop) (ε L τ : ENNReal) :
    Prop :=
  ∀ S : Set (Column μ), S.Finite → S.ncard ≤ 1 → (∀ q ∈ S, ¬ Valid q) → ∀ T ≤ τ,
    Nonempty (Spec P.prog (fun h ↦ commits h ≠ [])
      (fun cs _ ↦ cs.length < J ∧ (∀ c ∈ cs, IsMultiaffine μ c.1) ∧ Refutes μ S cs) ε L T)

/-- **The reduction is complete** on the stack `q` with the honest script `S`: after any history
and whatever the challenges, the run returns fewer than `J` claims, with multilinear weights, all
holding of `q`. -/
def Reduction.Complete (P : Reduction) (J μ : ℕ) (q : Column μ) (S : Script Unit) : Prop :=
  ∀ (chal : List Ev → E) (h : List Ev), ∃ cs, P.prog.interact chal S h = some cs ∧
    cs.length < J ∧ ∀ c ∈ cs, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q

/-! ## The compiled IOP -/

/-- **The root's out-of-domain sample**: a proof of work of `bits` bits, the point `z ∈ E^μ`, the
prover's value `y`; the claim `oodClaim z y`. -/
def oodSample (bits μ : ℕ) : VerifierProgram StackClaim := do
  VerifierProgram.grindProofOfWork bits
  let z ← VerifierProgram.sampleChallenges μ
  let y ← VerifierProgram.readScalar
  return oodClaim z y

/-- **The compiled verifier up to the opening**: the root, its OOD sample, the reduction; the
claims to open, the reduction's with the OOD claim last. -/
def openingClaims (C : PolyCommitment) (P : Reduction) (μ R : ℕ) :
    VerifierProgram (List StackClaim) := do
  C.commit μ R
  let ood ← oodSample C.oodGrind μ
  let cs ← P.prog
  return cs ++ [ood]

/-- **The compiled verifier**: `openingClaims`, then the scheme's opening of the claims. -/
def compile (C : PolyCommitment) (P : Reduction) (μ R : ℕ) : VerifierProgram Unit := do
  let claims ← openingClaims C P μ R
  C.opening μ R claims

/-- The honest answer to the OOD sample: the grind, the point `z`, the stack's extension at `z`;
the OOD claim. -/
def honestOod (bits μ : ℕ) (q : Column μ) : Script StackClaim := do
  Script.grindBits bits
  let z ← Script.sampleN μ
  Script.sendE (stackAt q z)
  return oodClaim z (stackAt q z)

/-- **The compiled honest prover** on the stack `q` with the reduction's script `S`: the stack's
word, the OOD answer, `S` beside the reduction (returning the reduction's claims), then the honest
opening of the claims with the OOD claim last. -/
def compiledProver (C : PolyCommitment) (P : Reduction) (μ R : ℕ) (q : Column μ) (S : Script Unit) :
    Script Unit := do
  C.honestCommit μ R q
  let ood ← honestOod C.oodGrind μ q
  let cs ← Script.alongside P.prog S
  C.honestOpening μ R q (cs ++ [ood])

open Classical in
/-- **The composed extractor**: on a history `h` that splits as `h₀ ++ l` where `openingClaims`
returned `claims` after `h₀` (the split is unique where it exists), the scheme's extractor on the
claims, `h₀` and the opening's transcript `l`. -/
noncomputable def compiledExtractor (C : PolyCommitment) (P : Reduction) (μ R : ℕ)
    (h : List Ev) : Option (Column μ) :=
  if hs : ∃ s : List StackClaim × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (openingClaims C P μ R).after s.2.1 = some (.ret s.1) then
    C.ext μ R hs.choose.1 hs.choose.2.1 hs.choose.2.2
  else none

/-- **The run gives a valid stack**: the composed extractor returns a candidate of the root's
word that satisfies `Valid`. -/
def ExtractsValid (C : PolyCommitment) (P : Reduction) (μ R : ℕ) (Valid : Column μ → Prop)
    (h : List Ev) : Prop :=
  ∃ W, firstWordC (commits h) = some W ∧ ∃ q, compiledExtractor C P μ R h = some q ∧
    q ∈ C.cands μ R W ∧ Valid q

/-- **Round-by-round knowledge soundness from the root**: a specification of `p` from no doom,
lead and follower's lead `0`, every group of challenges within `ε` after its grind, whose doom does
not hold at the empty history and holds right after a well-shaped root (`C.commit μ R`), and
which, wherever `p` returns in doom, gives that the history is a whole run of `p` to that value
and `Good` of it. -/
def RootedKnowledgeSound {α : Type} (C : PolyCommitment) (p : VerifierProgram α) (μ R : ℕ)
    (Good : List Ev → Prop) (ε : ENNReal) : Prop :=
  ∃ S : Spec p (fun _ ↦ False) (fun a h ↦ p.after h = some (.ret a) ∧ Good h) ε 0 0,
    ¬ S.D [] [] ∧ ∀ e, (C.commit μ R).after [e] = some (.ret ()) →
      (∀ ht w W, e = Ev.commit ht w W → WellShaped w W) → S.D [] [e]

/-- **The compiled IOP is knowledge sound**, round by round, for every sound polynomial
commitment scheme: at admissible sizes, a reduction sound for `Valid` with error `ε`, lead `L ≤ ε`
and follower's budget the opening's lead for `C.maxClaims` claims, with `C.err ≤ ε`, compiles to a
verifier knowledge sound from the root with error `ε`, the composed extractor returning a valid
candidate. -/
def CompiledKnowledgeSound : Prop :=
  ∀ (C : PolyCommitment), C.Sound → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (P : Reduction) (Valid : Column μ → Prop) (ε L : ENNReal),
      P.Sound C.maxClaims μ Valid ε L (C.lead μ R C.maxClaims) → L ≤ ε → C.err ≤ ε →
      RootedKnowledgeSound C (compile C P μ R) μ R (ExtractsValid C P μ R Valid) ε

/-- **The compiled IOP is complete**, for every complete polynomial commitment scheme: at
admissible sizes, for a reduction complete on the stack `q` with the script `S`, the compiled
honest prover makes the compiled verifier accept in the interactive run from the empty history,
whatever the challenges. -/
def CompiledComplete : Prop :=
  ∀ (C : PolyCommitment), C.Complete → ∀ {μ R : ℕ}, C.Admissible μ R →
    ∀ (P : Reduction) (q : Column μ) (S : Script Unit), P.Complete C.maxClaims μ q S →
    ∀ chal : List Ev → E, (compile C P μ R).interact chal (compiledProver C P μ R q S) [] = some ()

end LeanVM.Protocol.Compiler

end
