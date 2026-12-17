module

public import Spec.Prover.Prove

/-!
# The prover's run as a tree branching on challenges

The prover's runner `Prover.runFrom` walks the verifier's program beside a prover's script. No
continuation of either ever receives a digest or a nonce: a read's continuation receives the
script's own scalar, a commitment's receives nothing, a query's receives the rows of a matrix the
script committed earlier, and only a sample's receives a value computed by the permutation, the
challenge. So the interaction is a tree (`FsTree`) whose only branching is on challenges, and the
permutation enters only through running the tree (`FsTree.run`): the challenges it squeezes, the
Merkle trees it builds, the nonces it searches and the bytes it writes.

* `FsTree.zip P S ws` is the tree of the program `P` beside the script `S`, the committed matrices
  so far given by their heights and rows (`ws`); `runFrom_eq_zip` proves that running it is
  `runFrom`, in every lawful monad, and `prove_eq_honestTree` the same of the honest prover
  `prove` and its tree `honestTree`.
* `FsTree.feed t τ` is the algebraic transcript of `t` on a challenge tape `τ`: the scalars
  absorbed, the challenges, the proofs of work, the committed matrices and the opened positions
  with their rows, along the path the tape picks, the `i`-th sample node on it taking `τ i`.
  A grind takes no entry of the tape: the challenge a proof of work draws is the one the next
  sample returns (`squeeze` returns the sponge's `ground` challenge), so it is that sample's entry.
* `FsTree.line es` is the tree with no branching that performs the events `es`, and
  `run_eq_line` proves, at a fixed permutation, that a run of `t` is the run of the line of
  `feed t τ` with `τ` the challenges the run squeezes (`challenges`). So every absorbed scalar,
  every committed matrix and every opened position is a function of the challenge sequence
  alone, the permutation adding only digests, nonces and openings (`run_eq_line_of_challenges`,
  and `prove_eq_line` for the honest prover).
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Prover

/-- **The interaction of a prover with the verifier's program**, as `runFrom` performs it: the
only branching is on the challenge a sample receives. A commitment carries the matrix the prover
commits (`2^height` rows, an opening reading the last `row` words of each), and a query the
index of the commitment it opens, the positions and the rows the prover receives. -/
inductive FsTree : Type where
  /-- The end: the program returned or failed, or a query opens a missing commitment. -/
  | done
  /-- Absorb and send the scalar `x`. -/
  | absorb (x : E) (k : FsTree)
  /-- Squeeze a challenge and continue on it. -/
  | sample (k : E → FsTree)
  /-- Search, absorb and send a proof-of-work nonce of `bits` bits. -/
  | grind (bits : Nat) (k : FsTree)
  /-- Commit the matrix `word` of `2^height` rows, an opening reading the last `row` words of
  each: build its Merkle tree, absorb and send its root. -/
  | commit (height row : Nat) (word : Word) (k : FsTree)
  /-- Open the `i`-th commitment at `positions`, whose rows are `rows`: append the opening. -/
  | query (i : Nat) (positions : List Nat) (rows : List (List K)) (k : FsTree)

namespace FsTree

/-- The committed trees' heights and matrices, what `zip` needs of them to answer a query. -/
def shapes (cs : List (Tree × Nat)) : List (Nat × Word) :=
  cs.map fun c ↦ (c.1.height, c.1.word)

/-- **The tree of the program `P` beside the script `S`**, the matrices committed so far being
`ws` (height and rows): each move of `P` with the script's answer as `runFrom` takes it
(`Script.msgOf`, `Script.wordOf`), a query answered by the rows of the matrix it opens. A query of
a missing commitment ends the tree, as it ends the run. The leaf width of a commitment is not used
by the prover and is dropped. -/
def zip {α β : Type} : VerifierProgram α → Option (Script β) → List (Nat × Word) → FsTree
  | .ret _, _, _ => .done
  | .fail, _, _ => .done
  | .read k, S, ws =>
    .absorb (Script.msgOf S) (zip (k (Script.msgOf S)) (Script.afterSend S) ws)
  | .sample k, S, ws => .sample fun c ↦ zip (k c) (Script.afterSample c S) ws
  | .grind bits k, S, ws => .grind bits (zip k (Script.afterGrind S) ws)
  | .commit ht _ row k, S, ws =>
    .commit ht row (Script.wordOf S)
      (zip k (Script.afterCommit S) (ws ++ [(ht, Script.wordOf S)]))
  | .query i ps k, S, ws => match ws[i]? with
    | none => .done
    | some (ht, w) =>
      let rows := ps.map fun q ↦ w (q % 2 ^ ht)
      .query i ps rows (zip (k rows) (Script.afterQuery rows S) ws)

/-- The tree of a script against a program from the start: nothing committed yet. -/
def ofScript {α β : Type} (P : VerifierProgram α) (S : Script β) : FsTree :=
  zip P (some S) []

section Run

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) (fuel : Nat)

/-- **A tree run against the permutation `F`** from the sponge `sp` and the trees `cs` committed
so far, each with its row width, as `runFrom` runs a program and a script: the bytes the proof
holds from there on, or `none` if a proof-of-work search finds no nonce below `fuel`. A query's
opening is read off the tree it opens in `cs`, not off the rows the node carries. -/
def run : FsTree → Sponge → List (Tree × Nat) → m (Option Bytes)
  | .done, _, _ => pure (some [])
  | .absorb x k, sp, cs => do
    let sp' ← Compile.absorb F sp x dsObserve
    let r ← run k sp' cs
    pure (r.map (x.toBytes ++ ·))
  | .sample k, sp, cs => do
    let r ← squeeze F sp
    run (k r.1) r.2 cs
  | .grind bits k, sp, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure none
    | some n => do
      let r ← absorbNonce F sp n
      let t ← run k r.2 cs
      pure (t.map (n.toBytes ++ ·))
  | .commit ht row w k, sp, cs => do
    let tree ← buildTreeM F ht w
    let sp0 ← Compile.absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← Compile.absorb F sp0 (digestHalves tree.root).2 dsObserve
    let r ← run k sp1 (cs ++ [(tree, row)])
    pure (r.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let r ← run k sp cs
      pure (r.map (· ++ tree.openingBytes row ps))

end Run

/-- The matrices of the trees committed after `cs`, one more tree built from `word`. -/
private theorem shapes_append_build (cs : List (Tree × Nat)) (ht row : Nat) (w : Word)
    (levels : List (Array Digest256)) :
    shapes (cs ++ [(⟨ht, w, levels.toArray⟩, row)]) = shapes cs ++ [(ht, w)] := by
  simp only [shapes, List.map_append, List.map_cons, List.map_nil]

/-- **`runFrom` is the run of the zipped tree**, in every lawful monad: the program `P` beside
the script `S`, from the sponge `sp` and the trees `cs`, is the tree `zip P S (shapes cs)` run
from the same sponge and trees. -/
theorem runFrom_eq_zip {m : Type → Type} [Monad m] [LawfulMonad m]
    (F : KeccakState → m KeccakState) (fuel : Nat) {α β : Type} (P : VerifierProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat)),
      runFrom F fuel P S sp cs = (zip P S (shapes cs)).run F fuel sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [runFrom, zip, run, ih]
  | sample k ih => intro S sp cs; simp only [runFrom, zip, run, ih]
  | grind bits k ih => intro S sp cs; simp only [runFrom, zip, run, ih]; rfl
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFrom, zip, run, buildTreeM, bind_assoc, pure_bind, ih, shapes_append_build]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFrom, zip, shapes, List.getElem?_map]
    cases h : cs[i]? with
    | none => rfl
    | some c =>
      obtain ⟨tree, row⟩ := c
      simp only [Option.map_some, run, h, ih, shapes]

/-- A script run against a program from a seed is the run of its tree. -/
theorem runScript_eq_ofScript {m : Type → Type} [Monad m] [LawfulMonad m]
    (F : KeccakState → m KeccakState) (P : VerifierProgram Unit) {β : Type} (S : Script β)
    (seed : KeccakState) (fuel : Nat) :
    runScript F P S seed fuel = (ofScript P S).run F fuel ⟨seed, [], none⟩ [] :=
  runFrom_eq_zip F fuel P (some S) _ []

/-- **The honest prover's tree**: the verifier's program of `prog` on `input` beside the honest
script of the witness `W` at the rate `2^-ρ`, nothing committed yet. -/
def honestTree (prog : LeanIsaProgram) (input : PublicInput) (W : Witness) (ρ : Nat) : FsTree :=
  ofScript (verifyExecution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
    (honestScript W ρ (publicInputDigest input))

/-- **The honest prover runs a tree**: on a valid execution with the witness `W` and a valid
rate, `prove` seeds the sponge and runs the honest tree, in every lawful monad. -/
theorem prove_eq_honestTree {m : Type → Type} [Monad m] [LawfulMonad m]
    (F : KeccakState → m KeccakState) (prog : LeanIsaProgram) (input : PublicInput)
    (t : Execution prog) (ρ fuel : Nat) {W : Witness} (hW : witness? prog input t = some W)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    prove F prog input t ρ fuel =
      spongeSeedWith F (bytecodeWords prog) (publicInputDigest input) >>= fun seed ↦
        (honestTree prog input W ρ).run F fuel ⟨seed, [], none⟩ [] := by
  simp only [prove, hW, hρ, and_self, ↓reduceIte, runScript_eq_ofScript, honestTree]

/-! ## The algebraic transcript -/

/-- One step of a path through a tree, without what the permutation computes (digests, nonces,
openings): an absorbed scalar, a sampled challenge, a proof of work, a committed matrix, an opened
commitment with its positions and rows. -/
inductive Event : Type where
  /-- A scalar absorbed and sent. -/
  | absorb (x : E)
  /-- A challenge sampled. -/
  | sample (c : E)
  /-- A proof of work of `bits` bits. -/
  | grind (bits : Nat)
  /-- The matrix `word` of `2^height` rows committed, an opening reading `row` words of each. -/
  | commit (height row : Nat) (word : Word)
  /-- The `i`-th commitment opened at `positions`, with its rows. -/
  | query (i : Nat) (positions : List Nat) (rows : List (List K))

/-- **The algebraic transcript of a tree on a challenge tape**: the events along the path the tape
picks, the `i`-th sample node taking `τ i`. A grind takes no entry: the challenge it draws is the
next sample's. -/
def feed : FsTree → (Nat → E) → List Event
  | .done, _ => []
  | .absorb x k, τ => .absorb x :: feed k τ
  | .sample k, τ => .sample (τ 0) :: feed (k (τ 0)) fun i ↦ τ (i + 1)
  | .grind bits k, τ => .grind bits :: feed k τ
  | .commit ht row w k, τ => .commit ht row w :: feed k τ
  | .query i ps rows k, τ => .query i ps rows :: feed k τ

/-- **The tree with no branching that performs the events `es`**: a sample's continuation ignores
the challenge, the recorded one included. -/
def line : List Event → FsTree
  | [] => .done
  | .absorb x :: es => .absorb x (line es)
  | .sample _ :: es => .sample fun _ ↦ line es
  | .grind bits :: es => .grind bits (line es)
  | .commit ht row w :: es => .commit ht row w (line es)
  | .query i ps rows :: es => .query i ps rows (line es)

/-- A finite list of challenges as a tape, `0` after its end. -/
def tapeOf (cs : List E) : Nat → E := fun i ↦ cs.getD i 0

/-- A tape's tail after its first entry. -/
theorem tapeOf_cons (c : E) (cs : List E) : (fun i ↦ tapeOf (c :: cs) (i + 1)) = tapeOf cs := by
  funext i
  simp only [tapeOf, List.getD_cons_succ]

/-- **The challenges a run squeezes** at the permutation `π`, in order, from the sponge `sp` and
the trees `cs`: one per sample node on the path the run takes, up to the end of the tree, a query
of a missing commitment or a proof-of-work search that finds no nonce below `fuel`. -/
def challenges (π : KeccakState → KeccakState) (fuel : Nat) :
    FsTree → Sponge → List (Tree × Nat) → List E
  | .done, _, _ => []
  | .absorb x k, sp, cs =>
    challenges π fuel k (Id.run (Compile.absorb π sp x dsObserve)) cs
  | .sample k, sp, cs =>
    let r := Id.run (squeeze π sp)
    r.1 :: challenges π fuel (k r.1) r.2 cs
  | .grind bits k, sp, cs => match Id.run (findNonceM π bits sp fuel) with
    | none => []
    | some n => challenges π fuel k (Id.run (absorbNonce π sp n)).2 cs
  | .commit ht row w k, sp, cs =>
    let tree := Id.run (buildTreeM π ht w)
    let sp0 := Id.run (Compile.absorb π sp (digestHalves tree.root).1 dsObserve)
    let sp1 := Id.run (Compile.absorb π sp0 (digestHalves tree.root).2 dsObserve)
    challenges π fuel k sp1 (cs ++ [(tree, row)])
  | .query i _ _ k, sp, cs => match cs[i]? with
    | none => []
    | some _ => challenges π fuel k sp cs

/-- A grind's run at a fixed permutation: the search, then the rest after its nonce. -/
private theorem run_grind (π : KeccakState → KeccakState) (fuel bits : Nat) (k : FsTree)
    (sp : Sponge) (cs : List (Tree × Nat)) :
    run (m := Id) π fuel (.grind bits k) sp cs =
      match Id.run (findNonceM π bits sp fuel) with
      | none => none
      | some n => (run (m := Id) π fuel k (Id.run (absorbNonce π sp n)).2 cs).map
          (n.toBytes ++ ·) := by
  simp only [run]
  cases findNonceM (m := Id) π bits sp fuel <;> rfl

/-- A query's run at a fixed permutation: the opening of the tree it names, if there is one. -/
private theorem run_query (π : KeccakState → KeccakState) (fuel i : Nat) (ps : List Nat)
    (rows : List (List K)) (k : FsTree) (sp : Sponge) (cs : List (Tree × Nat)) :
    run (m := Id) π fuel (.query i ps rows k) sp cs =
      match cs[i]? with
      | none => some []
      | some (tree, row) => (run (m := Id) π fuel k sp cs).map
          (· ++ tree.openingBytes row ps) := by
  simp only [run]
  split <;> rfl

/-- **A run follows the line of its algebraic transcript**: at a fixed permutation `π`, the run
of `t` is the run of the line of `feed t τ`, `τ` the challenges the run squeezes. Every scalar
absorbed, matrix committed and position opened is therefore a function of the challenges: the
permutation adds only the digests, the nonces and the openings, and decides where a proof-of-work
search fails. -/
theorem run_eq_line (π : KeccakState → KeccakState) (fuel : Nat) (t : FsTree) :
    ∀ (sp : Sponge) (cs : List (Tree × Nat)),
      run (m := Id) π fuel t sp cs =
        run (m := Id) π fuel (line (feed t (tapeOf (challenges π fuel t sp cs)))) sp cs := by
  induction t with
  | done => intro sp cs; rfl
  | absorb x k ih =>
    intro sp cs
    exact congrArg (Option.map (x.toBytes ++ ·)) (ih _ cs)
  | sample k ih =>
    intro sp cs
    simp only [challenges, feed, tapeOf_cons, line]
    exact ih (Id.run (squeeze π sp)).1 _ cs
  | grind bits k ih =>
    intro sp cs
    cases h : Id.run (findNonceM π bits sp fuel) with
    | none => simp only [run_grind, challenges, feed, line, h]
    | some n =>
      simp only [run_grind, challenges, feed, line, h]
      exact congrArg (Option.map (n.toBytes ++ ·)) (ih _ cs)
  | commit ht row w k ih =>
    intro sp cs
    have h := ih (Id.run (Compile.absorb π (Id.run (Compile.absorb π sp
      (digestHalves (Id.run (buildTreeM π ht w)).root).1 dsObserve))
      (digestHalves (Id.run (buildTreeM π ht w)).root).2 dsObserve))
      (cs ++ [(Id.run (buildTreeM π ht w), row)])
    exact congrArg (Option.map (digestBytes (Id.run (buildTreeM π ht w)).root ++ ·)) h
  | query i ps rows k ih =>
    intro sp cs
    cases h : cs[i]? with
    | none => simp only [run_query, challenges, feed, line, h]
    | some c =>
      obtain ⟨tree, row⟩ := c
      simp only [run_query, challenges, feed, line, h]
      exact congrArg (Option.map (· ++ tree.openingBytes row ps)) (ih _ cs)

/-- **Two runs with the same challenges follow the same line**: at permutations `π₁` and `π₂`,
from any sponges and trees, if the runs of `t` squeeze the same challenges, each is the run of
the same tree with no branching, the line of `feed t τ`, against its own permutation. -/
theorem run_eq_line_of_challenges (π₁ π₂ : KeccakState → KeccakState) (fuel : Nat)
    (t : FsTree) (sp₁ sp₂ : Sponge) (cs₁ cs₂ : List (Tree × Nat))
    (h : challenges π₁ fuel t sp₁ cs₁ = challenges π₂ fuel t sp₂ cs₂) :
    let A := feed t (tapeOf (challenges π₁ fuel t sp₁ cs₁))
    run (m := Id) π₁ fuel t sp₁ cs₁ = run (m := Id) π₁ fuel (line A) sp₁ cs₁ ∧
      run (m := Id) π₂ fuel t sp₂ cs₂ = run (m := Id) π₂ fuel (line A) sp₂ cs₂ := by
  refine ⟨run_eq_line π₁ fuel t sp₁ cs₁, ?_⟩
  rw [h]
  exact run_eq_line π₂ fuel t sp₂ cs₂

/-- **The honest prover at a fixed permutation follows a line**: on a valid execution with the
witness `W` and a valid rate, `prove` at `π` is the run, from the seeded sponge, of the line of
the honest tree's algebraic transcript on the challenges the run squeezes. -/
theorem prove_eq_line (π : KeccakState → KeccakState) (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : Nat) {W : Witness}
    (hW : witness? prog input t = some W) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    let sp : Sponge := ⟨Id.run (spongeSeedWith π (bytecodeWords prog) (publicInputDigest input)),
      [], none⟩
    let T := honestTree prog input W ρ
    prove (m := Id) π prog input t ρ fuel =
      run (m := Id) π fuel (line (feed T (tapeOf (challenges π fuel T sp [])))) sp [] := by
  intro sp T
  rw [prove_eq_honestTree (m := Id) π prog input t ρ fuel hW hρ]
  exact run_eq_line π fuel T sp []

end FsTree


end LeanVM.Privacy

end
