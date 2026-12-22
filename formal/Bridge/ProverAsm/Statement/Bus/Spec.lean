module

public import Bridge.ProverAsm.Statement.Bus.Layout
public import Spec.Prover.Bus
public import Spec.Prover.Table

/-!
# What the bus's entry points compute, on the specification

The bus's entry points talk to the transcript in the honest prover's moves (`Spec/Prover/Script.lean`): a sent
scalar is the `ProverState`'s `add_scalar` (the sponge absorbs it, `Transcript.observed`, and the proof gets its 24
bytes), a challenge its `sample` (`Transcript.sampled`). So their effect on the transcript is a script's run on the
sponge (`transcriptRun`), and the scripts are the specification's:

- the batched GKR over three product trees, `gkrA` (`Spec/Prover/Gkr.lean`), on the trees whose leaves the three
  `Leaves` hold (`LeavesOf`);
- the table sumcheck, `tableFast` after its `ξ` (`tableSumcheckA`, from `tableRounds` of `Spec/Prover/Table.lean`),
  on the tables' summands as monomials (`busFormTerms`) and their columns lifted to `E`, to the point it binds and
  the evaluations it sends.
-/

namespace ProverAsm.Statement.Bus

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-! ## A script on the transcript -/

/-- **A script of sends and challenges run on the sponge `sp`**: its value, the sponge after it, and the bytes it
appends to the proof, a sent scalar's 24 bytes each. `none` if the script grinds, commits or queries, which the
bus's entry points never do. -/
def transcriptRun {α : Type} : Script α → Sponge → Option (α × Sponge × List UInt8)
  | .ret a, sp => some (a, sp, [])
  | .send x k, sp =>
    (transcriptRun k (Transcript.observed sp x)).map fun r ↦ (r.1, r.2.1, x.toBytes ++ r.2.2)
  | .sample k, sp => transcriptRun (k (Transcript.sampled sp).1) (Transcript.sampled sp).2
  | .grind _, _ => none
  | .commit _ _, _ => none
  | .query _, _ => none

/-! ## The GKR's leaves -/

/-- `s` stores the level `T`: at least one and at most `T`'s entries, and `T` is `s` then the identity. -/
def StoresLevel (s : List E) (T : Array E) : Prop :=
  0 < s.length ∧ s.length ≤ T.size ∧ ∀ i < T.size, T.getD i 0 = s.getD i 1

/-- **The leaves `l` are those of the product tree of `P`**, `2^D` leaves: `values` stores the leaf level,
`fours` and `sixteens` the levels two and four above it (`treeLayers`) when the tree has them, and `ones` are
sorted, disjoint, nonempty runs of leaves that are the identity. -/
def LeavesOf (P : Array E) (D : Nat) (l : LeafVecs) : Prop :=
  P.size = 2 ^ D ∧ StoresLevel l.values P ∧
    (2 ≤ D → StoresLevel l.fours ((treeLayers D P).getD 2 #[])) ∧
    (4 ≤ D → StoresLevel l.sixteens ((treeLayers D P).getD 4 #[])) ∧
    l.ones.Pairwise (fun r r' ↦ r.2 ≤ r'.1) ∧
    ∀ r ∈ l.ones, r.1 < r.2 ∧ ∀ p, r.1 ≤ p → p < r.2 → P.getD p 1 = 1

/-- The batched GKR's run on the trees of the leaves `P 0`, `P 1`, `P 2`, `2^D` each: the point and the leaves'
values there (`gkrA`'s, without the third root). -/
def productsA (D : Nat) (P : Fin 3 → Array E) : Script (List E × List E) :=
  (gkrA D (treeLayers D (P 0)) (treeLayers D (P 1)) (treeLayers D (P 2))).bind fun g ↦ .ret g.2

/-! ## The table sumcheck -/

/-- A table's summand as monomials: the constant, each column at its coefficient, each product at its. -/
def busFormTerms (t : TableInputData) : List (List Nat × E) :=
  ([], t.constant) :: (t.coeffs.zipIdx.map fun ci ↦ ([ci.2], ci.1)) ++
    t.prods.map fun p ↦ ([p.1, p.2.1], p.2.2)

/-- The tables' columns lifted to `E`. -/
def tableColsA (ts : List TableInputData) : Array (Array (Array E)) :=
  (ts.map fun t ↦ (t.cols.map fun c ↦ (c.map ofK).toArray).toArray).toArray

/-- **The table sumcheck** on the tables `ts` at the bus's point `zeta`: `tableFast`'s rounds (`tableRounds`) from
every table's columns, then every table's evaluations; its value is the point `chi` the rounds bound, coordinate `m`
the challenge of the round binding `m` (the reversed challenges: the highest coordinate is bound first), and the
evaluations sent. -/
def tableSumcheckA (zeta : List E) (ts : List TableInputData) : Script (List E × List E) :=
  (tableRounds zeta (ts.map (·.tau)) (ts.map busFormTerms).toArray (tableColsA ts)).bind fun r ↦
    (Script.sendList (tableEvals r.2)).bind fun _ ↦ .ret (r.1.reverse, tableEvals r.2)

/-- A table's claims at the sumcheck's point `chi`: its point `chi[..τ]` and its columns' evaluations there. -/
def tableClaim (chi : List E) (t : TableInputData) : List E × List E :=
  (chi.take t.tau, t.cols.map fun c ↦ mleK c.toArray (chi.take t.tau))

end

end ProverAsm.Statement.Bus
