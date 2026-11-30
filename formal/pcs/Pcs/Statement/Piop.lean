/-
  Pcs.Statement.Piop

  The polynomial IOP compiler over the stacked commitment scheme: a polynomial IOP on one
  committed stack, as a scalar-only reduction to stack claims, compiled with the stack's root, its
  out-of-domain sample and the stacked opening; the compiled IOP's knowledge soundness and
  completeness from the scheme's contracts (`Scheme.lean`).
-/

module

public import Pcs.Statement.Scheme

/-!
# Compiling a polynomial IOP with the stacked commitment scheme

**The polynomial IOP.** The oracle is one stack `q : Column μ`, the values of a multilinear on the
cube. A query is a weight `w`, answered by `Σ_x w(x)·q(x)`; a `StackClaim` `(w, t)` is a query with
its claimed answer `t`. A polynomial IOP is given as a **reduction** (`Reduction`): a public-coin
verifier program that exchanges scalars, challenges and proofs of work only (`ScalarOnly`, a
predicate on the program's nodes: no commitment and no opening) and returns the claims its run
reduces to; the ideal verifier accepts a run returning `cs` when every claim of `cs` holds of `q`.

* **Knowledge soundness** (`Reduction.Sound μ Valid ε L τ`), round by round, relative to a
  relation `Valid` on stacks: for every set `S` of at most one stack, none valid, and every lead
  `T ≤ τ` of the program run after it, a specification (`Spec`, `RoundByRound.lean`) of the
  reduction from any history after a commitment, every group of challenges within `ε` after its
  grind, lead `L`, follower's lead `T`, ending in doom only with fewer than `maxStackedClaims`
  claims, with multiaffine weights, some of them false of every stack of `S` (`Refutes`). The
  bound `τ` is the follower's: the compiled verifier draws the opening's batching challenge `λ`
  right after the reduction, in the reduction's last group of challenges, so the reduction's
  certificate carries `λ`'s lead `(J − 1)·L/|E|` (`eBatchOf`) under its last grind.
* **Completeness** (`Reduction.Complete μ q S`): the honest script `S` makes the reduction return,
  after any history and for every choice of the challenges, fewer than `maxStackedClaims` claims
  with multilinear weights, all holding of `q`.

**The compiled IOP** (`compile μ R P`): the stack's root (`commitStack μ R`), its out-of-domain
sample (`readOod μ`, the OOD claim `oodClaim z y`), the reduction, then the stacked opening
(`verifyStackedOpening μ R`) of the reduction's claims with the OOD claim last
(`openingClaims`). Its honest prover (`compiledProver`) commits the stack's word, answers the OOD
point with the stack's extension (`stackAt`), runs the reduction's script beside the verifier
(`Script.alongside`) and opens the claims (`openingByWeights`).

**Knowledge soundness of the compiled IOP** (`CompiledKnowledgeSound`): for any threshold, list
bound and extractor for which the opening is sound (`StackedOpeningSoundWith thr listMax ext`), at
admissible sizes, a reduction sound for `Valid` at `(ε, L, eBatchOf maxStackedClaims (listMax μ R))`
with `L ≤ ε` and `εmsg ≤ ε` gives a certificate of the compiled verifier from the root
(`RootedKnowledgeSound`) every group of which is within `ε` after its grind: the root's
commitment creates the doom, and a run accepting in doom is one on which the composed extractor
(`compiledExtractor`, the opening's extractor `ext` on the claims and the split of the run where
the opening starts) returns a valid candidate of the root's word (`ExtractsValid`). The errors are
not added: every group is charged once, `ε` bounding each of
* the OOD point's, `C(L, 2)·μ/|E|` discounted by its grind, within `εmsg` by the scheme's OOD row
  (`ood_row`);
* the reduction's groups, the first charged its lead `L` at the OOD answer's boundary, the last
  with the opening's `λ`;
* the opening's own groups, within `εmsg` by the scheme's contract.
The proof follows the list decoding: the root binds the prover to at most `listMax μ R`
candidates, the OOD sample separates them except within its group's error, and then at most one
candidate answers the OOD claim; the reduction, run on the invalid one left, refutes it, and every
other candidate is refuted by the OOD claim, which is the opening's pooled relation (`Pooled`).

**Completeness of the compiled IOP** (`CompiledComplete`): from the scheme's completeness
(`StackedOpeningComplete`, the opening after any history whose only commitment is the honest
root), the compiled honest prover makes the compiled verifier accept for every choice of the
challenges, wherever the reduction's script is complete on the stack.

**Scope.** One committed stack and deferred queries: the reduction commits nothing, its queries
are its returned claims, and every claim is opened at the end. A polynomial IOP with several
adaptively committed oracles is not covered: the scheme's contract is for one root
(`ShapeOK₀`), and each later oracle would need its own binding argument; several polynomials
committed at once are packed into one stack.
-/

@[expose] public section

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The stack's multilinear extension at `z`: `Σ_x eq(z, x)·q(x)` over the cube. -/
def stackAt {μ : ℕ} (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-- The claim of the commitment's OOD sample: weight `eq(z, ·)`, value `y` (`readOod`). -/
def oodClaim (z : List E) (y : E) : StackClaim := (fun x ↦ eqEval z x, y)

end LeanVM.Protocol.EndToEnd.Front

namespace LeanVM.Protocol.Pcs.Piop

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front (firstWordC stackAt oodClaim)
open LeanVM.Protocol.EndToEnd.Sound (eBatchOf)
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)
open LeanVM.Prover (Script stackWordFast openingByWeights)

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
than `maxStackedClaims`, with multiaffine weights, some of them false of every stack of `S`. -/
def Reduction.Sound (P : Reduction) (μ : ℕ) (Valid : Column μ → Prop) (ε L τ : ENNReal) : Prop :=
  ∀ S : Set (Column μ), S.Finite → S.ncard ≤ 1 → (∀ q ∈ S, ¬ Valid q) → ∀ T ≤ τ,
    Nonempty (Spec P.prog (fun h ↦ commits h ≠ [])
      (fun cs _ ↦ cs.length < maxStackedClaims ∧ (∀ c ∈ cs, IsMultiaffine μ c.1) ∧
        Refutes μ S cs) ε L T)

/-- **The reduction is complete** on the stack `q` with the honest script `S`: after any history
and whatever the challenges, the run returns fewer than `maxStackedClaims` claims, with
multilinear weights, all holding of `q`. -/
def Reduction.Complete (P : Reduction) (μ : ℕ) (q : Column μ) (S : Script Unit) : Prop :=
  ∀ (chal : List Ev → E) (h : List Ev), ∃ cs, P.prog.interact chal S h = some cs ∧
    cs.length < maxStackedClaims ∧ ∀ c ∈ cs, IsMultilinearFn μ c.1 ∧ StackClaim.Holds μ c q

/-! ## The compiled IOP -/

/-- **The compiled verifier up to the opening**: the stack's root, its OOD sample, the reduction;
the claims to open, the reduction's with the OOD claim last. -/
def openingClaims (μ R : ℕ) (P : Reduction) : VerifierProgram (List StackClaim) := do
  commitStack μ R
  let ood ← readOod μ
  let cs ← P.prog
  return cs ++ [ood]

/-- **The compiled verifier**: `openingClaims`, then the stacked opening of the claims. -/
def compile (μ R : ℕ) (P : Reduction) : VerifierProgram Unit := do
  let claims ← openingClaims μ R P
  verifyStackedOpening μ R claims

/-- The honest answer to the OOD sample: the grind, the point `z`, the stack's extension at `z`;
the OOD claim. -/
def honestOod (μ : ℕ) (q : Column μ) : Script StackClaim := do
  Script.grindBits Whir.oodGrindingBits
  let z ← Script.sampleN μ
  Script.sendE (stackAt q z)
  return oodClaim z (stackAt q z)

/-- **The compiled honest prover** on the stack `q` with the reduction's script `S`: the stack's
word, the OOD answer, `S` beside the reduction (returning the reduction's claims), then the honest
opening of the claims with the OOD claim last. -/
def compiledProver (μ R : ℕ) (P : Reduction) (q : Column μ) (S : Script Unit) : Script Unit := do
  Script.commitS (stackWordFast μ R q.values.toArray)
  let ood ← honestOod μ q
  let cs ← Script.alongside P.prog S
  openingByWeights μ R q.values.toArray (cs ++ [ood])

open Classical in
/-- **The composed extractor**: on a history `h` that splits as `h₀ ++ l` where `openingClaims`
returned `claims` after `h₀` (the split is unique where it exists), the opening's extractor `ext`
on the claims, `h₀` and the opening's transcript `l`. -/
noncomputable def compiledExtractor (ext : OpeningExtractor) (μ R : ℕ) (P : Reduction)
    (h : List Ev) : Option (Column μ) :=
  if hs : ∃ s : List StackClaim × List Ev × List Ev,
      h = s.2.1 ++ s.2.2 ∧ (openingClaims μ R P).after s.2.1 = some (.ret s.1) then
    ext μ R hs.choose.1 hs.choose.2.1 hs.choose.2.2
  else none

/-- **The run gives a valid stack**: the composed extractor returns a candidate of the root's
word at the threshold `thr μ R` that satisfies `Valid`. -/
def ExtractsValid (ext : OpeningExtractor) (thr : ℕ → ℕ → ℕ) (μ R : ℕ) (P : Reduction)
    (Valid : Column μ → Prop) (h : List Ev) : Prop :=
  ∃ W, firstWordC (commits h) = some W ∧ ∃ q, compiledExtractor ext μ R P h = some q ∧
    q ∈ Candidates μ R (thr μ R) W ∧ Valid q

/-- **Round-by-round knowledge soundness from the root**: a specification of `p` from no doom,
lead and follower's lead `0`, every group of challenges within `ε` after its grind, whose doom does
not hold at the empty history and holds right after a well-shaped stack root (`commitStack μ R`),
and which, wherever `p` returns in doom, gives that the history is a whole run of `p` to that
value and `Good` of it. -/
def RootedKnowledgeSound {α : Type} (p : VerifierProgram α) (μ R : ℕ) (Good : List Ev → Prop)
    (ε : ENNReal) : Prop :=
  ∃ S : Spec p (fun _ ↦ False) (fun a h ↦ p.after h = some (.ret a) ∧ Good h) ε 0 0,
    ¬ S.D [] [] ∧ ∀ e, (commitStack μ R).after [e] = some (.ret ()) →
      (∀ ht w W, e = Ev.commit ht w W → WellShaped w W) → S.D [] [e]

/-- **The compiled IOP is knowledge sound**, round by round, for every threshold, list bound and
extractor for which the stacked opening is sound: at admissible sizes, a reduction sound for
`Valid` with error `ε`, lead `L ≤ ε` and follower's budget the opening's batching lead
`eBatchOf maxStackedClaims (listMax μ R)`, with `εmsg ≤ ε`, compiles to a verifier knowledge sound
from the root with error `ε`, the composed extractor returning a valid candidate. -/
def CompiledKnowledgeSound : Prop :=
  ∀ {thr listMax : ℕ → ℕ → ℕ} {ext : OpeningExtractor}, StackedOpeningSoundWith thr listMax ext →
    ∀ {μ R : ℕ}, Whir.Admissible μ R → ∀ (P : Reduction) (Valid : Column μ → Prop)
      (ε L : ENNReal), P.Sound μ Valid ε L (eBatchOf maxStackedClaims (listMax μ R)) → L ≤ ε →
      εmsg ≤ ε → RootedKnowledgeSound (compile μ R P) μ R (ExtractsValid ext thr μ R P Valid) ε

/-- **The compiled IOP is complete**, given the stacked opening's completeness: at admissible
sizes, for a reduction complete on the stack `q` with the script `S`, the compiled honest prover
makes the compiled verifier accept in the interactive run from the empty history, whatever the
challenges. -/
def CompiledComplete : Prop :=
  StackedOpeningComplete → ∀ {μ R : ℕ}, Whir.Admissible μ R → ∀ (P : Reduction) (q : Column μ)
    (S : Script Unit), P.Complete μ q S → ∀ chal : List Ev → E,
    (compile μ R P).interact chal (compiledProver μ R P q S) [] = some ()

end LeanVM.Protocol.Pcs.Piop

end
