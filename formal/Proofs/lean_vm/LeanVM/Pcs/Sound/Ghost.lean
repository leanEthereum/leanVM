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
  `LeanVM.Pcs.Weights.State` (`inputState`, `roundsState`, `switchState`). Two things differ. The
  commitment of the last level is declared with leaves of `3 · 2^ℓ + 3` words, the lanes then the
  three words of the mask lane `P_g(x)`, of which the proof carries the first `3 · 2^ℓ`. The base
  case opens whole leaves with a stock `query` and then requires each to be the completion of its
  lanes (`maskCheck`), where the verifier completes the lanes before it hashes them.
* `pcsProgramOn shape levels`, `pcsProgramI shape`: the ghost of an opening. It starts with the
  statement: the commitment of level `0`, then the point, the two out-of-domain points of the
  commitment, the value and the two values of the commitment, as scalars (`rootHistory`). The
  verifier's run starts after them.
* `pcsCmp`: the completion of leanPCS, a `Completion` of the engine
  (`LeanVM.Protocol.Compile.Rom`), read off the verifier's own program (`completionAt`).
* `Ghost R rows P Q`: the stock program `Q` makes the moves of the `PcsProgram` `P`, with wider
  leaves declared and a check where `P` completes. `Plain` programs, which read no commitment and
  open none, are their own ghosts (`Ghost.lift_bind`), and `verifyWhirI` is a ghost of `verifyWhir`
  (`ghost_verifyWhir`).
* `pcsRunWithHash_ghost`: a program runs as a ghost of it, in the engine's reading `runWithHashC`
  with the program's completion.
* `pcsRunWithHash_eq_runWithHashC`: the verifier's run is the ghost's.
* `xrunC_of_pcsRunWithHash`, `xrunC_of_pcsRunWithHash_valid`: where the verifier's run returns, on
  answers in `Option`, the ghost's run with its extracted history (`xrunC`) returns `true`.
  `pcsCmp_skel`: the completion does not read the committed words.
-/

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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

/-! ## A program and its ghost -/

/-- **A stock program of scalars, challenges and proofs of work alone**: it reads no commitment
and opens none. -/
def Plain {C : Type} : VerifierProgram C → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, Plain (k x)
  | .sample k => ∀ x, Plain (k x)
  | .grind _ k => Plain k
  | .commit _ _ _ _ => False
  | .query _ _ _ => False

/-- A plain program, then plain continuations. -/
theorem Plain.bind {C D : Type} {f : C → VerifierProgram D} :
    ∀ {X : VerifierProgram C}, Plain X → (∀ c, Plain (f c)) → Plain (X >>= f)
  | .ret c, _, hf => hf c
  | .fail, _, _ => trivial
  | .read k, h, hf => fun x ↦ Plain.bind (X := k x) (h x) hf
  | .sample k, h, hf => fun x ↦ Plain.bind (X := k x) (h x) hf
  | .grind _ k, h, hf => Plain.bind (X := k) h hf
  | .commit _ _ _ _, h, _ => h.elim
  | .query _ _ _, h, _ => h.elim

/-- A read is plain. -/
theorem plain_readScalar : Plain VerifierProgram.readScalar := fun _ ↦ trivial

/-- A sample is plain. -/
theorem plain_sampleChallenge : Plain VerifierProgram.sampleChallenge := fun _ ↦ trivial

/-- `n` reads are plain. -/
theorem plain_readScalars : ∀ n, Plain (VerifierProgram.readScalars n)
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.readScalars]
    exact Plain.bind plain_readScalar fun _ ↦ Plain.bind (plain_readScalars n) fun _ ↦ trivial

/-- `n` samples are plain. -/
theorem plain_sampleChallenges : ∀ n, Plain (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n + 1 => by
    rw [VerifierProgram.sampleChallenges]
    exact Plain.bind plain_sampleChallenge fun _ ↦
      Plain.bind (plain_sampleChallenges n) fun _ ↦ trivial

/-- A proof of work is plain. -/
theorem plain_grindProofOfWork (bits : Nat) : Plain (VerifierProgram.grindProofOfWork bits) := by
  unfold VerifierProgram.grindProofOfWork
  split <;> trivial

/-- A check is plain. -/
theorem plain_require (p : Prop) [Decidable p] : Plain (VerifierProgram.require p) := by
  unfold VerifierProgram.require
  split <;> trivial

/-- The polynomial of a sumcheck round is plain. -/
theorem plain_sumcheckRoundPoly (count : Nat) (claim : E) :
    ∀ equality, Plain (sumcheckRoundPoly count claim equality)
  | none => Plain.bind plain_readScalar fun _ ↦ Plain.bind (plain_readScalars _) fun _ ↦ trivial
  | some _ => Plain.bind (plain_readScalars _) fun _ ↦ trivial

/-- A sumcheck is plain. -/
theorem plain_sumcheck (count : Nat) : ∀ (equalities : List (Option E)) (claim : E),
    Plain (sumcheck claim count equalities)
  | [], _ => trivial
  | equality :: equalities, claim => by
    rw [sumcheck]
    exact Plain.bind (plain_sumcheckRoundPoly count claim equality) fun _ ↦
      Plain.bind plain_sampleChallenge fun _ ↦
        Plain.bind (plain_sumcheck count equalities _) fun ⟨_, _⟩ ↦ trivial

/-- The loop of `sampleQueries` is plain. -/
theorem plain_sampleQueriesAux (depth : Nat) : ∀ fuel remaining,
    Plain (sampleQueriesAux depth fuel remaining)
  | 0, _ => trivial
  | fuel + 1, remaining => by
    rw [sampleQueriesAux]
    split
    · trivial
    · exact Plain.bind plain_sampleChallenge fun _ ↦
        Plain.bind (plain_sampleQueriesAux depth fuel _) fun _ ↦ trivial

/-- The query positions are plain. -/
theorem plain_sampleQueries (depth count : Nat) : Plain (sampleQueries depth count) :=
  plain_sampleQueriesAux depth count count

/-- **A program of leanPCS and a ghost of it**, after commitments whose leaves hold `rows` words of
the proof. The ghost makes the moves of the program. Where the program declares a commitment with
leaves as wide as its rows, the ghost may declare wider leaves. Where the program opens leaves and
completes them, the ghost opens whole leaves, and it continues as the program does on leaves that
are completions of rows of the commitment's width. Their values are related by `R` at the rows of
the commitments read. -/
inductive Ghost {A B : Type} (R : List Nat → A → B → Prop) :
    List Nat → PcsProgram A → VerifierProgram B → Prop
  | ret {rows : List Nat} {a : A} {b : B} (h : R rows a b) : Ghost R rows (.ret a) (.ret b)
  | fail {rows : List Nat} : Ghost R rows .fail .fail
  | read {rows : List Nat} {k : E → PcsProgram A} {k' : E → VerifierProgram B}
      (h : ∀ x, Ghost R rows (k x) (k' x)) : Ghost R rows (.read k) (.read k')
  | sample {rows : List Nat} {k : E → PcsProgram A} {k' : E → VerifierProgram B}
      (h : ∀ x, Ghost R rows (k x) (k' x)) : Ghost R rows (.sample k) (.sample k')
  | grind {rows : List Nat} {bits : Nat} {k : PcsProgram A} {k' : VerifierProgram B}
      (h : Ghost R rows k k') : Ghost R rows (.grind bits k) (.grind bits k')
  | commit {rows : List Nat} {height width row : Nat} {k : PcsProgram A} {k' : VerifierProgram B}
      (h : Ghost R (rows ++ [row]) k k') :
      Ghost R rows (.commit height row row k) (.commit height width row k')
  | query {rows : List Nat} {i : Nat} {ps : List Nat} {complete : Nat → List K → List K}
      {k : List (List K) → PcsProgram A} {k' : List (List K) → VerifierProgram B}
      (h : ∀ leaves : List (List K), (∀ p ∈ ps.zip leaves, ∃ words : List K,
        words.length = rows.getD i 0 ∧ p.2 = complete p.1 words) →
          Ghost R rows (k leaves) (k' leaves)) :
      Ghost R rows (.query i ps complete k) (.query i ps k')

namespace Ghost

variable {A A' B B' C : Type} {R : List Nat → A → B → Prop}

/-- **A program and its ghost, then continuations** that are a program and its ghost on related
values. -/
theorem bind {R' : List Nat → A' → B' → Prop} {kp : A → PcsProgram A'}
    {kq : B → VerifierProgram B'} {rows : List Nat} {P : PcsProgram A} {Q : VerifierProgram B}
    (hG : Ghost R rows P Q) (hk : ∀ rows' a b, R rows' a b → Ghost R' rows' (kp a) (kq b)) :
    Ghost R' rows (P >>= kp) (Q >>= kq) := by
  induction hG with
  | ret h => exact hk _ _ _ h
  | fail => exact Ghost.fail
  | read _ ih => exact Ghost.read fun x ↦ ih x
  | sample _ ih => exact Ghost.sample fun x ↦ ih x
  | grind _ ih => exact Ghost.grind ih
  | commit _ ih => exact Ghost.commit ih
  | query _ ih => exact Ghost.query fun leaves hl ↦ ih leaves hl

/-- **A ghost, then a continuation of the ghost alone** that returns a related value. -/
theorem bind_right {R' : List Nat → A → B' → Prop} {kq : B → VerifierProgram B'}
    {rows : List Nat} {P : PcsProgram A} {Q : VerifierProgram B} (hG : Ghost R rows P Q)
    (hk : ∀ rows' a b, R rows' a b → Ghost R' rows' (.ret a) (kq b)) :
    Ghost R' rows P (Q >>= kq) := by
  induction hG with
  | ret h => exact hk _ _ _ h
  | fail => exact Ghost.fail
  | read _ ih => exact Ghost.read fun x ↦ ih x
  | sample _ ih => exact Ghost.sample fun x ↦ ih x
  | grind _ ih => exact Ghost.grind ih
  | commit _ ih => exact Ghost.commit ih
  | query _ ih => exact Ghost.query fun leaves hl ↦ ih leaves hl

/-- **A plain stock program is its own ghost**: lifted, then a program, it has for ghost itself,
then the ghost of the program. -/
theorem lift_bind {rows : List Nat} {kp : C → PcsProgram A} {kq : C → VerifierProgram B} :
    ∀ {X : VerifierProgram C}, Plain X → (∀ c, Ghost R rows (kp c) (kq c)) →
      Ghost R rows (PcsProgram.lift X >>= kp) (X >>= kq)
  | .ret c, _, hk => hk c
  | .fail, _, _ => Ghost.fail
  | .read k, h, hk => Ghost.read fun x ↦ lift_bind (X := k x) (h x) hk
  | .sample k, h, hk => Ghost.sample fun x ↦ lift_bind (X := k x) (h x) hk
  | .grind _ k, h, hk => Ghost.grind (lift_bind (X := k) h hk)
  | .commit _ _ _ _, h, _ => h.elim
  | .query _ _ _, h, _ => h.elim

/-- A commitment of leaves as wide as their rows, then a program, has for ghost the commitment
at any width, then the ghost of the program. -/
theorem readCommitment_bind {rows : List Nat} {height width row : Nat}
    {kp : Unit → PcsProgram A} {kq : Unit → VerifierProgram B}
    (h : Ghost R (rows ++ [row]) (kp ()) (kq ())) :
    Ghost R rows (PcsProgram.lift (VerifierProgram.readCommitment height row row) >>= kp)
      (VerifierProgram.readCommitment height width row >>= kq) :=
  Ghost.commit h

end Ghost

/-! ## The verifier's program and its ghost -/

/-- The rounds of a level and `entryI`. -/
theorem ghost_sumcheckRounds (level : Level) (stateOf : E → WhirState) (rows : List Nat) :
    Ghost (fun rows' (a : List E × WhirState) (x : E × List E × E) ↦ rows' = rows ∧
        a = (eqKernel x.2.1, roundsState level (stateOf x.1) x.1 x.2.1 x.2.2))
      rows (sumcheckRounds level stateOf)
      (entryI level.fold fun epsilon ↦ (stateOf epsilon).claim) :=
  Ghost.lift_bind plain_readScalar fun _ ↦ Ghost.lift_bind plain_sampleChallenge fun _ ↦
    Ghost.lift_bind (plain_sumcheck _ _ _) fun ⟨_, _⟩ ↦ Ghost.ret ⟨rfl, rfl⟩

/-- `switchTail` is its moves, then its continuation. -/
theorem switchTail_eq_bind {A : Type} (index : Nat) (level next : Level) (width : Nat)
    (s : WhirState) (alphas : List E) (k : WhirState → List E → VerifierProgram A) :
    switchTail index level next width s alphas k =
      switchTail index level next width s alphas (fun s' betas ↦ VerifierProgram.ret (s', betas))
        >>= fun r ↦ k r.1 r.2 := by
  simp only [switchTail, VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- The code switch and `switchTail`, whatever width the ghost declares: both leave the same state
and pad weights, the next commitment's rows of `3 · 2^ℓ` words. -/
theorem ghost_codeSwitch (index : Nat) (level next : Level) (width : Nat) (s : WhirState)
    (alphas : List E) (rows : List Nat) :
    Ghost (fun rows' (a b : WhirState × List E) ↦ rows' = rows ++ [3 * 2 ^ next.fold] ∧ a = b)
      rows (codeSwitch index level next (eqKernel alphas) s)
      (switchTail index level next width s alphas fun s' betas ↦
        VerifierProgram.ret (s', betas)) := by
  unfold codeSwitch switchTail
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  refine Ghost.readCommitment_bind ?_
  refine Ghost.lift_bind (plain_sampleChallenges _) fun oodPoint ↦ ?_
  refine Ghost.lift_bind (plain_sampleChallenges _) fun betas ↦ ?_
  refine Ghost.lift_bind plain_readScalar fun oodValue ↦ ?_
  refine Ghost.lift_bind (plain_grindProofOfWork _) fun _ ↦ ?_
  refine Ghost.lift_bind (plain_sampleQueries _ _) fun queries ↦ ?_
  refine Ghost.lift_bind plain_sampleChallenge fun lam ↦ ?_
  exact Ghost.query fun leaves _ ↦ Ghost.ret ⟨rfl, rfl⟩

/-- The base case and `baseTail`, at a commitment whose rows hold `3 · 2^ℓ` words: the check of
`baseTail` passes on the leaves the base case completes. -/
theorem ghost_baseCase (index : Nat) (level : Level) (s : WhirState) (alphas : List E)
    (rows : List Nat) (hrow : rows.getD index 0 = 3 * 2 ^ level.fold) :
    Ghost (fun _ _ _ ↦ True) rows (baseCase index level (eqKernel alphas) s)
      (baseTail index level s alphas) := by
  unfold baseCase baseTail
  refine Ghost.lift_bind plain_readScalar fun muStar ↦ ?_
  refine Ghost.lift_bind plain_sampleChallenge fun gammaStar ↦ ?_
  refine Ghost.lift_bind (plain_readScalars _) fun answer ↦ ?_
  refine Ghost.lift_bind (plain_grindProofOfWork _) fun _ ↦ ?_
  refine Ghost.lift_bind (plain_sampleQueries _ _) fun queries ↦ ?_
  refine Ghost.lift_bind (plain_sumcheck _ _ _) fun ⟨tail, claim⟩ ↦ ?_
  refine Ghost.lift_bind (plain_require _) fun _ ↦ ?_
  refine Ghost.query fun leaves hl ↦ ?_
  have hc : maskCheck level (eqKernel alphas) gammaStar answer queries leaves := by
    intro p hp
    obtain ⟨words, hlen, hp2⟩ := hl p hp
    have htake : p.2.take (3 * 2 ^ level.fold) = words := by
      rw [hp2]
      exact List.take_left' (hlen.trans hrow)
    rw [htake]
    exact hp2
  show Ghost _ _ (PcsProgram.ret _) (VerifierProgram.require
    (maskCheck level (eqKernel alphas) gammaStar answer queries leaves))
  simp only [VerifierProgram.require, hc, ↓reduceIte]
  exact Ghost.ret trivial

/-- **`whirLevels` and `whirLevelsI`**, after `index + 1` commitments, the last of rows of
`3 · 2^ℓ` words if its level is the last. -/
theorem ghost_whirLevels : ∀ (levels : List Level) (index : Nat) (stateOf : E → WhirState)
    (rows : List Nat), rows.length = index + 1 →
    (∀ level, levels = [level] → rows.getD index 0 = 3 * 2 ^ level.fold) →
    Ghost (fun _ a b ↦ a = b) rows (whirLevels index levels stateOf)
      (whirLevelsI index levels stateOf)
  | [], _, _, _, _, _ => Ghost.fail
  | [level], index, stateOf, rows, _, hbase => by
    refine Ghost.bind (ghost_sumcheckRounds level stateOf rows) ?_
    rintro rows' ⟨eqs, s⟩ x ⟨rfl, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact Ghost.bind (ghost_baseCase index level _ x.2.1 _ (hbase level rfl))
      fun _ _ _ _ ↦ Ghost.ret rfl
  | level :: next :: rest, index, stateOf, rows, hlen, _ => by
    refine Ghost.bind (ghost_sumcheckRounds level stateOf rows) ?_
    rintro rows' ⟨eqs, s⟩ x ⟨rfl, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [switchTail_eq_bind]
    refine Ghost.bind (ghost_codeSwitch index level next _ _ x.2.1 _) ?_
    rintro rows'' ⟨s', betas⟩ _ ⟨rfl, rfl⟩
    refine Ghost.bind (ghost_whirLevels (next :: rest) (index + 1) (fun _ ↦ s') _
      (by rw [List.length_append, hlen]; rfl) fun l hl ↦ ?_) ?_
    · obtain ⟨rfl, -⟩ := List.cons.inj hl
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    · rintro _ _ _ rfl
      exact Ghost.ret rfl

/-- **`verifyWhir` and its ghost `verifyWhirI`**, on two levels at least, whatever the rows of the
commitment of level `0`. -/
theorem ghost_verifyWhir (levels : List Level) (claims : List (List E × E)) (row₀ : Nat)
    (hlen : 2 ≤ levels.length) :
    Ghost (fun _ a b ↦ a = b) [row₀] (verifyWhir levels claims) (verifyWhirI levels claims) :=
  ghost_whirLevels levels 0 (inputState claims) [row₀] rfl fun level h ↦ by
    subst h
    exact absurd hlen (Nat.not_succ_le_self 1)

/-! ## The run of a program and of its ghost -/

section Run

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest256) (F : KeccakState → M KeccakState)

/-- The leaves an opening reads depend on the completion at the zeros then a row only. -/
private theorem readLeavesC_congr {width width' row : Nat} {c c' : Nat → List K → List K}
    (h : ∀ q (words : List K), words.length = row →
      c q (List.replicate (width - row) 0 ++ words) =
        c' q (List.replicate (width' - row) 0 ++ words)) :
    ∀ (qs : List Nat) (acc : List (Nat × List K)) (bytes : Bytes),
      readLeavesC width row c qs acc bytes = readLeavesC width' row c' qs acc bytes
  | [], _, _ => rfl
  | q :: qs, acc, bytes => by
    simp only [readLeavesC, List.foldlM_cons]
    rcases hw : takeRowBack row bytes with _ | ⟨words, rest⟩
    · rfl
    · simp only [Option.map_some, bind, Option.bind_some]
      rw [h q words (takeRowBack_eq_some hw).1]
      exact readLeavesC_congr h qs _ _

/-- An opening depends on the completion at the zeros then a row only. -/
private theorem openWithHashC_congr (root : Digest256) (height : Nat) {width width' row : Nat}
    {c c' : Nat → List K → List K}
    (h : ∀ q (words : List K), words.length = row →
      c q (List.replicate (width - row) 0 ++ words) =
        c' q (List.replicate (width' - row) 0 ++ words))
    (ps : List Nat) (bytes : Bytes) :
    openWithHashC H root height width row c ps bytes =
      openWithHashC H root height width' row c' ps bytes := by
  rw [openWithHashC_eq, openWithHashC_eq, readLeavesC_congr h]

/-- A pair of a list zipped with its image is a point and its image. -/
private theorem mem_zip_map {α β : Type} (g : α → β) : ∀ (l : List α) (p : α × β),
    p ∈ l.zip (l.map g) → p.1 ∈ l ∧ p.2 = g p.1
  | [], p, h => by simp at h
  | a :: l, p, h => by
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (mem_zip_map g l p h).1, (mem_zip_map g l p h).2⟩

/-- **What follows an opening sees completed rows only**: two continuations that agree on a
rejection, and on openings whose leaves are each the completion of the zeros then a row at its
position, agree after the opening. -/
private theorem openWithHashC_bind_congr [LawfulMonad M] {β : Type} (root : Digest256)
    (height width row : Nat) (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes)
    (g g' : Option (List Opening × Bytes) → M β) (hnone : g none = g' none)
    (hsome : ∀ ops rest, (∀ p ∈ ps.zip (ops.map (·.leaf)), ∃ words : List K, words.length = row ∧
      p.2 = complete p.1 (List.replicate (width - row) 0 ++ words)) →
        g (some (ops, rest)) = g' (some (ops, rest))) :
    openWithHashC H root height width row complete ps bytes >>= g =
      openWithHashC H root height width row complete ps bytes >>= g' := by
  rw [openWithHashC_eq]
  rcases hl : readLeavesC width row complete (distinctPositions ps) [] bytes with _ | ⟨leaves, b0⟩
  · simp only [pure_bind, hnone]
  · obtain ⟨new, hnew, hpos, hshape, -⟩ := readLeavesC_eq_some _ hl
    rw [List.nil_append] at hnew
    subst hnew
    simp only [bind_assoc]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨levels, top, rest⟩
    · simp only [pure_bind, hnone]
    · dsimp only
      split
      · rw [pure_bind, pure_bind]
        refine hsome _ _ fun p hp ↦ ?_
        rw [List.map_map] at hp
        obtain ⟨hq, hp2⟩ := mem_zip_map _ ps p hp
        rw [hp2]
        obtain ⟨e, he, heq⟩ := List.mem_map.mp (hpos ▸ mem_distinctPositions.mpr hq)
        rcases hf : leaves.find? (·.1 = p.1) with _ | e'
        · exact absurd heq (by simpa using List.find?_eq_none.mp hf e he)
        · obtain ⟨words, hlen, hw⟩ := hshape e' (List.mem_of_find?_eq_some hf)
          have he' : e'.1 = p.1 := by simpa using List.find?_some hf
          exact ⟨words, hlen, by simp only [Function.comp, hf, Option.map_some, Option.getD_some,
            hw, he']⟩
      · simp only [pure_bind, hnone]

/-- **The state of a program of leanPCS beside the state `s` of its ghost**: each commitment
declared with leaves as wide as its rows. -/
def rowState (s : VerifierProgramState) : VerifierProgramState :=
  { s with roots := s.roots.map fun r ↦ (r.1, r.2.1, r.2.2.2, r.2.2.2) }

/-- What a run leaves, apart from the declared widths of the leaves: the sponge, the bytes not
read, and what was read. -/
def observed (s : VerifierProgramState) : Sponge × Bytes × Read := (s.sponge, s.proof, s.read)

omit [Monad M] in
/-- A leaf of zeros then a row of `row` words, its last `row` words kept, is the row. -/
private theorem drop_zeros {width row : Nat} {words : List K} (hw : words.length = row) :
    (List.replicate (width - row) (0 : K) ++ words).drop
      ((List.replicate (width - row) (0 : K) ++ words).length - row) = words := by
  rw [List.length_append, List.length_replicate, hw, Nat.add_sub_cancel,
    List.drop_left' List.length_replicate]

/-- **A program of leanPCS runs as a ghost of it**, in the engine's reading with completed leaves.
From a state `s` of the ghost whose commitments have the rows `rows`, and a history after which
the completion is that of the program (`PcsProgram.completionAt`), the ghost's `runWithHashC` and
the program's `pcsRunWithHash` from `rowState s` reject together, return related values, and
leave the same sponge, bytes and readings. -/
theorem pcsRunWithHash_ghost [LawfulMonad M] {A B : Type} {f : A → B} {rows : List Nat}
    {P : PcsProgram A} {Q : VerifierProgram B} (hG : Ghost (fun _ a b ↦ b = f a) rows P Q)
    (cmp : Rom.Completion) :
    ∀ (s : VerifierProgramState) (h : List Ev), rows = s.roots.map (·.2.2.2) →
      (∀ es, cmp (h ++ es) = P.completionAt rows es) →
      (Option.map fun r ↦ (f r.1, observed r.2)) <$> pcsRunWithHash H F P (rowState s) =
        (Option.map fun r ↦ (r.1, observed r.2)) <$> Rom.runWithHashC cmp H F Q s h := by
  induction hG with
  | ret hR =>
    intro s h _ _
    subst hR
    simp only [pcsRunWithHash, Rom.runWithHashC, map_pure, Option.map_some]
    rfl
  | fail =>
    intro s h _ _
    simp only [pcsRunWithHash, Rom.runWithHashC, map_pure, Option.map_none]
  | read _ ih =>
    intro s h hrows hcmp
    simp only [pcsRunWithHash, Rom.runWithHashC, rowState]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩
    · simp only [map_pure, Option.map_none]
    rcases s.sponge.ground with _ | g
    · simp only [map_bind]
      refine bind_congr fun sponge ↦ ?_
      exact ih x ⟨sponge, rest, s.roots, _⟩ (h ++ [Ev.read x]) hrows fun es ↦ by
        rw [List.append_assoc, hcmp]; rfl
    · simp only [map_pure, Option.map_none]
  | sample _ ih =>
    intro s h hrows hcmp
    simp only [pcsRunWithHash, Rom.runWithHashC, rowState, map_bind]
    refine bind_congr fun r ↦ ?_
    exact ih r.1 ⟨r.2, s.proof, s.roots, s.read⟩ (h ++ [Ev.sample r.1]) hrows fun es ↦ by
      rw [List.append_assoc, hcmp]; rfl
  | @grind rows bits k k' _ ih =>
    intro s h hrows hcmp
    simp only [pcsRunWithHash, Rom.runWithHashC, rowState]
    rcases takeScalar s.proof with _ | ⟨n, rest⟩
    · simp only [map_pure, Option.map_none]
    rcases s.sponge.ground with _ | g
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih ⟨r.2, rest, s.roots, _⟩ (h ++ [Ev.grind bits]) hrows fun es ↦ by
          rw [List.append_assoc, hcmp]; rfl
      · simp only [map_pure, Option.map_none]
    · simp only [map_pure, Option.map_none]
  | @commit rows height width row k k' _ ih =>
    intro s h hrows hcmp
    simp only [pcsRunWithHash, Rom.runWithHashC, rowState]
    rcases takeDigest s.proof with _ | ⟨root, rest⟩
    · simp only [map_pure, Option.map_none]
    rcases s.sponge.ground with _ | g
    · simp only [map_bind]
      refine bind_congr fun sp0 ↦ bind_congr fun sp1 ↦ ?_
      have key := ih ⟨sp1, rest, s.roots ++ [(root, height, width, row)],
          ⟨s.read.scalars ++ [(digestHalves root).1, (digestHalves root).2], s.read.openings⟩⟩
        (h ++ [Ev.commit height width fun _ ↦ []]) (by rw [List.map_append, ← hrows]; rfl)
        fun es ↦ by rw [List.append_assoc, hcmp]; rfl
      simpa only [rowState, List.map_append, List.map_cons, List.map_nil] using key
    · simp only [map_pure, Option.map_none]
  | @query rows i ps complete k k' _ ih =>
    intro s h hrows hcmp
    simp only [pcsRunWithHash, Rom.runWithHashC, rowState, List.getElem?_map]
    rcases hr : s.roots[i]? with _ | ⟨root, height, width, row⟩
    · simp only [Option.map_none, map_pure]
    · have hrow : rows.getD i 0 = row := by
        rw [hrows, List.getD_eq_getElem?_getD, List.getElem?_map, hr]
        rfl
      have hc : cmp h = fun x leaf ↦ complete x (leaf.drop (leaf.length - row)) := by
        have := hcmp []
        rw [List.append_nil] at this
        rw [this, ← hrow]
        rfl
      simp only [Option.map_some, map_bind]
      rw [hc, show pcsOpenWithHash H root height row row complete ps s.proof =
        openWithHashC H root height width row
          (fun x leaf ↦ complete x (leaf.drop (leaf.length - row))) ps s.proof from
        openWithHashC_congr H root height (fun q words hw ↦ by
          rw [Nat.sub_self, List.replicate_zero, List.nil_append, drop_zeros hw]) ps s.proof]
      refine openWithHashC_bind_congr H root height width row _ ps s.proof _ _
        (by simp only [map_pure, Option.map_none]) fun ops rest hops ↦ ?_
      exact ih (ops.map (·.leaf)) (fun p hp ↦ by
          obtain ⟨words, hw, hp2⟩ := hops p hp
          exact ⟨words, hw.trans hrow.symm, by rw [hp2, drop_zeros hw]⟩)
        ⟨s.sponge, rest, s.roots, _⟩ (h ++ [Ev.query (ops.map (·.leaf))]) hrows
        fun es ↦ by rw [List.append_assoc, hcmp]; rfl

omit [Monad M] in
/-- **The claims of a root history**, whatever events follow it, are the statement's. -/
theorem rootClaims_rootHistory_append (shape : Shape) (first : Level) (W₀ : Word)
    (point ood₁ ood₂ : List E) (value value₁ value₂ : E) (hpoint : point.length = shape.n)
    (hood₁ : ood₁.length = shape.n) (hood₂ : ood₂.length = shape.n) (es : List Ev) :
    rootClaims shape.n (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ ++ es) =
      [(point, value), (ood₁, value₁), (ood₂, value₂)] := by
  rw [rootClaims]
  generalize hsc : List.filterMap _ (List.take (3 * shape.n + 3) (List.drop 1
    (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ ++ es))) = scalars
  have hscalars : scalars = point ++ ood₁ ++ ood₂ ++ [value, value₁, value₂] := by
    rw [← hsc, rootHistory, List.cons_append, List.drop_succ_cons, List.drop_zero,
      List.take_left' (by
        simp only [List.length_map, List.length_append, List.length_cons, List.length_nil, hpoint,
          hood₁, hood₂]
        omega), List.filterMap_map]
    exact List.filterMap_some
  subst hscalars
  have h1 : (point ++ ood₁ ++ ood₂ ++ [value, value₁, value₂]).take shape.n = point := by
    rw [List.append_assoc, List.append_assoc, List.take_left' hpoint]
  have h2 : ((point ++ ood₁ ++ ood₂ ++ [value, value₁, value₂]).drop shape.n).take shape.n =
      ood₁ := by
    rw [List.append_assoc, List.append_assoc, List.drop_left' hpoint, List.take_left' hood₁]
  have h3 : ((point ++ ood₁ ++ ood₂ ++ [value, value₁, value₂]).drop (2 * shape.n)).take
      shape.n = ood₂ := by
    rw [List.append_assoc (point ++ ood₁), List.drop_left' (by
      rw [List.length_append, hpoint, hood₁]; omega), List.take_left' hood₂]
  have h4 : ∀ j < 3, (point ++ ood₁ ++ ood₂ ++ [value, value₁, value₂]).getD (3 * shape.n + j)
      0 = [value, value₁, value₂].getD j 0 := fun j _ ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by
      simp only [List.length_append, hpoint, hood₁, hood₂]; omega)]
    simp only [List.length_append, hpoint, hood₁, hood₂]
    rw [show 3 * shape.n + j - (shape.n + shape.n + shape.n) = j by omega,
      List.getD_eq_getElem?_getD]
  rw [h1, h2, h3, show (_ ++ [value, value₁, value₂]).getD (3 * shape.n) 0 = value from
    h4 0 (by decide), h4 1 (by decide), h4 2 (by decide)]
  rfl

omit [Monad M] in
/-- **leanPCS's completion after a root history and the events `es`** is that of `verifyWhir` on
the statement's claims after `es`. -/
theorem pcsCmp_rootHistory_append (shape : Shape) (levels : List Level) (first : Level)
    (W₀ : Word) (point ood₁ ood₂ : List E) (value value₁ value₂ : E)
    (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) (es : List Ev) :
    pcsCmp shape levels (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂ ++ es) =
      (verifyWhir levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).completionAt
        [shape.lanes] es := by
  have hlen : (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂).length =
      rootLen shape.n := by
    simp only [rootHistory, rootLen, List.length_cons, List.length_map, List.length_append,
      List.length_nil, hpoint, hood₁, hood₂]
    omega
  rw [pcsCmp, List.drop_left' hlen, rootClaims_rootHistory_append shape first W₀ point ood₁ ood₂
    value value₁ value₂ hpoint hood₁ hood₂]

/-- **The verifier's run is the ghost's**, in the engine's reading. From the state the verifier
starts in, with the root of level `0` as commitment `0`, `pcsRunWithHash` on `verifyWhir` and the
engine's `runWithHashC` with leanPCS's completion on the ghost's node after the statement, from
the statement's root history of any word `W₀`, reject together and leave the same sponge, bytes
and readings, on two levels at least. Only the declared width of the last level's leaves differs.
The ghost returns `true` where it returns. -/
theorem pcsRunWithHash_eq_runWithHashC [LawfulMonad M] (shape : Shape) (levels : List Level)
    (first : Level) (hlen : 2 ≤ levels.length) (W₀ : Word)
    (root : Digest256) (point ood₁ ood₂ : List E) (value value₁ value₂ : E)
    (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) (sponge : Sponge) (proof : Bytes) (read : Read) :
    (Option.map fun r ↦ (true, observed r.2)) <$>
        pcsRunWithHash H F (verifyWhir levels [(point, value), (ood₁, value₁), (ood₂, value₂)])
          ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩ =
      (Option.map fun r ↦ (r.1, observed r.2)) <$>
        Rom.runWithHashC (pcsCmp shape levels) H F
          ((verifyWhirI levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind fun _ ↦
            VerifierProgram.ret true)
          ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩
          (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) :=
  pcsRunWithHash_ghost H F (f := fun _ ↦ true)
    ((ghost_verifyWhir levels _ shape.lanes hlen).bind_right fun _ _ _ _ ↦ Ghost.ret rfl)
    (pcsCmp shape levels)
    ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩ _ rfl
    (pcsCmp_rootHistory_append shape levels first W₀ point ood₁ ood₂ value value₁ value₂ hpoint
      hood₁ hood₂)

end Run

/-! ## The extracted history of an accepting run -/

/-- The completion of a `PcsProgram` reads the skeleton of the history only. -/
theorem PcsProgram.completionAt_skel {A : Type} : ∀ (es : List Ev) (P : PcsProgram A)
    (rows : List Nat), P.completionAt rows (Rom.skel es) = P.completionAt rows es
  | [], _, _ => rfl
  | e :: es, P, rows => by
    cases P <;> cases e <;>
      simp only [Rom.skel, List.map_cons, Rom.skelEv, PcsProgram.completionAt] <;>
      exact PcsProgram.completionAt_skel es _ _

/-- **leanPCS's completion reads the skeleton of the history only**: the scalars of the root
history, and the kinds of the events after it. -/
theorem pcsCmp_skel (shape : Shape) (levels : List Level) (h : List Ev) :
    pcsCmp shape levels (Rom.skel h) = pcsCmp shape levels h := by
  have key : ∀ (g : Ev → Option E) (a : Nat), (∀ e, g (Rom.skelEv e) = g e) →
      List.filterMap g (List.take a (List.drop 1 (Rom.skel h))) =
        List.filterMap g (List.take a (List.drop 1 h)) := fun g a hg ↦ by
    rw [Rom.skel, ← List.map_drop, ← List.map_take, List.filterMap_map]
    exact congrArg (List.filterMap · _) (funext hg)
  have hclaims : rootClaims shape.n (Rom.skel h) = rootClaims shape.n h := by
    rw [rootClaims, rootClaims, key _ _ fun e ↦ by cases e <;> rfl]
  rw [pcsCmp, pcsCmp, hclaims, Rom.skel, ← List.map_drop]
  exact PcsProgram.completionAt_skel _ _ _

/-- The skeleton of a root history is the root history of the empty word. -/
theorem skel_rootHistory (shape : Shape) (first : Level) (W₀ : Word) (point ood₁ ood₂ : List E)
    (value value₁ value₂ : E) :
    Rom.skel (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) =
      rootHistory shape first (fun _ ↦ []) point ood₁ ood₂ value value₁ value₂ := by
  simp only [rootHistory, Rom.skel, List.map_cons, List.map_map, Rom.skelEv]
  rfl

/-- **An accepting run of the verifier is an accepting run of the ghost with an extracted
history.** For answers in `Option`, on two levels at least: where `pcsRunWithHash` on `verifyWhir`
returns, from a state with the root of level `0` as commitment `0`, the engine's `xrunC` with
leanPCS's completion on the ghost's node after the statement, from the same state and the
statement's root history of any word `W₀`, returns `true`, and leaves the same sponge, bytes and
readings. -/
theorem xrunC_of_pcsRunWithHash (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) (shape : Shape) (levels : List Level) (first : Level)
    (hlen : 2 ≤ levels.length) (W₀ : Word) (root : Digest256) (point ood₁ ood₂ : List E)
    (value value₁ value₂ : E) (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) (sponge : Sponge) (proof : Bytes) (read : Read)
    {r : List (List E)} {s : VerifierProgramState}
    (hrun : pcsRunWithHash (M := Option) H F
      (verifyWhir levels [(point, value), (ood₁, value₁), (ood₂, value₂)])
      ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩ =
        some (some (r, s))) :
    ∃ s' hist, Rom.xrunC (pcsCmp shape levels) H F
        ((verifyWhirI levels [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind fun _ ↦
          VerifierProgram.ret true)
        ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩
        (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) = some (true, s', hist) ∧
      observed s' = observed s := by
  have e := pcsRunWithHash_eq_runWithHashC H F shape levels first hlen (fun _ ↦ []) root point
    ood₁ ood₂ value value₁ value₂ hpoint hood₁ hood₂ sponge proof read
  rw [hrun, ← skel_rootHistory shape first W₀] at e
  generalize hq : Rom.runWithHashC (pcsCmp shape levels) H F _ _ _ = q at e
  rcases q with _ | _ | ⟨b, s'⟩
  · cases e
  · cases e
  · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, hobs⟩ := e
    obtain ⟨hist, hh⟩ := Rom.xrunC_of_runWithHashC (fun h _ _ ↦ by rw [pcsCmp_skel]) H F _ _ _ hq
    exact ⟨s', hist, hh, hobs.symm⟩

/-- **An accepting run of the verifier at a valid shape is an accepting run of the ghost with an
extracted history**, on the levels `first :: rest` of the shape: `xrunC_of_pcsRunWithHash`, a valid
shape having two levels at least. -/
theorem xrunC_of_pcsRunWithHash_valid {H : Bytes → Option Digest256}
    {F : KeccakState → Option KeccakState} {shape : Shape} (hv : shape.Valid) {first : Level}
    {rest : List Level} (hl : ladder shape.n shape.logInvRate = some (first :: rest)) (W₀ : Word)
    {root : Digest256} {point ood₁ ood₂ : List E} {value value₁ value₂ : E}
    (hpoint : point.length = shape.n) (hood₁ : ood₁.length = shape.n)
    (hood₂ : ood₂.length = shape.n) {sponge : Sponge} {proof : Bytes} {read : Read}
    {r : List (List E)} {s : VerifierProgramState}
    (hrun : pcsRunWithHash (M := Option) H F
      (verifyWhir (first :: rest) [(point, value), (ood₁, value₁), (ood₂, value₂)])
      ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩ =
        some (some (r, s))) :
    ∃ s' hist, Rom.xrunC (pcsCmp shape (first :: rest)) H F
        ((verifyWhirI (first :: rest) [(point, value), (ood₁, value₁), (ood₂, value₂)]).bind
          fun _ ↦ VerifierProgram.ret true)
        ⟨sponge, proof, [(root, first.logDomain, shape.lanes, shape.lanes)], read⟩
        (rootHistory shape first W₀ point ood₁ ood₂ value value₁ value₂) = some (true, s', hist) ∧
      observed s' = observed s := by
  obtain ⟨levels, hl', hfacts⟩ := ladder_facts hv
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact xrunC_of_pcsRunWithHash H F shape _ first (by have := hfacts.three_le_length; omega) W₀
    root point ood₁ ood₂ value value₁ value₂ hpoint hood₁ hood₂ sponge proof read hrun

end
end LeanPcs
