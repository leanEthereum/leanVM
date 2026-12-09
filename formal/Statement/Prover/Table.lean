module

public import Statement.Prover.Script
public import Statement.Prover.Mle

/-!
# The table sumcheck, executable

The prover of `tablePhase` (`tableSumcheck`): receive `ξ`, run the plain sumcheck of four
coefficients per round over `n = max_t τ_t` coordinates, the highest coordinate bound first, then
send every table's column evaluations at the point.

The state holds per table its columns folded at the challenges so far (`foldHigh`) and its running
weight. In the round binding coordinate `m` a table of log-height `τ_t ≤ m` *waits*: it
contributes the line `X·ω_t·σ_t`, `σ_t` its rows summed against the equality weights, computed
once. An *active* table contributes `ω_t·(1 + e_m + X)·Σ_x eq(e_{<m}, x)·P_t(row x at X)`, each
row a line in `X` between the folded columns' halves and `P_t` its constraints and forms batched by
the powers of `ξ`, expanded as a polynomial in `X` (`formPoly`).
-/

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

/-! ## The high fold -/

/-- Fix a table's highest coordinate at `c`: the table halves, entry `i` becoming
`a[i]·(1 + c) + a[i + h]·c` for `h` the half. -/
def foldHigh (c : E) (a : Array E) : Array E :=
  let h := a.size / 2
  Array.ofFn (n := h) fun i ↦ a.getD i 0 * (1 + c) + a.getD (i + h) 0 * c

/-! ## Polynomials in the round's variable -/

/-- A monomial `c · Π_i x_i` with each column `x_i` the line `line i`, as a polynomial. -/
def termPoly (line : Nat → E × E) (term : List Nat × E) : List E :=
  term.1.foldl (fun a i ↦ mulLine (line i).1 (line i).2 a) [term.2]

/-- A polynomial in the columns (a `Form`'s terms) with each column a line, as a polynomial. -/
def formPoly (terms : List (List Nat × E)) (line : Nat → E × E) : List E :=
  terms.foldl (fun acc term ↦ addCoeffs acc (termPoly line term)) []

/-! ## A table's polynomial -/

/-- `JUMP`'s constraints batched by `cp`, as monomials: `cp₀·(b + cond·w) + cp₁·cond·(b + 1)`
(`jumpConstraints`). -/
def jumpTerms (cp : List E) : List (List Nat × E) :=
  let c := columnIndexByName jumpColumns
  [([c "b"], cp.getD 0 0), ([c "v_cond", c "w"], cp.getD 0 0),
    ([c "v_cond", c "b"], cp.getD 1 0), ([c "v_cond"], cp.getD 1 0)]

/-- `KECCAK`'s constraints batched by `cp`, as monomials (`keccakConstraints`): for each capacity
lane `17 + i`, `cp_i·(in + (cont_e + cont_o)·prev)`; then `cp_8·nodeL·(lo16(in_7) + prev_piece)`. -/
def keccakTerms (cp : List E) : List (List Nat × E) :=
  let pair := fun (a b : Nat) ↦ [min a b, max a b]
  let contE := keccakInw + keccakFlagContEven
  let contO := keccakInw + keccakFlagContOdd
  let nodeL := keccakInw + keccakFlagNodeL
  ((List.range 8).flatMap fun i ↦
    let w := cp.getD i 0
    let prev := keccakPrev + 17 + i
    [([keccakIn + 17 + i], w), (pair contE prev, w), (pair contO prev, w)]) ++
    [(pair nodeL (keccakInw + iwLo16In7), cp.getD 8 0), (pair nodeL (keccakPrev + 25), cp.getD 8 0)]

/-- The forms batched by the form powers, as monomials: `Σ_side fp_side · form_side`. -/
def formTerms (fp : List E) (forms : List Form) : List (List Nat × E) :=
  (fp.zip forms).flatMap fun wf ↦ wf.2.terms.map fun term ↦ (term.1, wf.1 * term.2)

/-- Table `t`'s polynomial in its row: its batched constraints (`JUMP`'s and `KECCAK`'s, each from
its first power after the tables before it) and its batched forms, the terms the verifier's loop
(`tableTerms`) evaluates. -/
def rowTerms (cp fp : List E) (forms : List (List Form)) (t : Nat) : List (List Nat × E) :=
  (if t = 4 then jumpTerms cp else if t = 5 then keccakTerms (cp.drop 2) else []) ++
    formTerms fp (forms.getD t [])

/-- The factor of coordinate `v` in the weight of a table of log-height `h` at the challenge `c`
(`tableWeights`): `1 + e_v + c` below the height, `c` above. -/
def tableFactor (e : List E) (h v : Nat) (c : E) : E :=
  if v < h then 1 + e.getD v 0 + c else c

/-! ## The prover's state -/

/-- The table sumcheck's state: per table, its columns folded at the challenges so far, and its
running weight; and the number of free coordinates. -/
structure TableState where
  /-- Per table, per column, the folded column. -/
  cols : Array (Array (Array E))
  /-- Per table, the product of its weight's factors at the challenges so far. -/
  weights : Array E
  /-- The number of free coordinates. -/
  free : Nat

/-- Column `i` of a table at row `x` of a folded table of `2·half` rows, as the line
`lo + X·(hi + lo)` between its two halves. -/
def rowLine (F : Array (Array E)) (half x : Nat) (i : Nat) : E × E :=
  let col := F.getD i #[]
  let lo := col.getD x 0
  (lo, col.getD (x + half) 0 + lo)

/-- An active table's rows summed against the equality weights: `Σ_x eq[x] · P(row x at X)`,
a quadratic, the forms and constraints having degree at most two. -/
def activePoly (terms : List (List Nat × E)) (F : Array (Array E)) (eqm : Array E) (half : Nat) :
    List E :=
  sumCoeffs 3 half fun x ↦ scaleCoeffs (eqm.getD x 0) (formPoly terms (rowLine F half x))

/-- A table's contribution to the round binding coordinate `m`: `X·ω·σ` if it is waiting,
`ω·(1 + e_m + X)·Σ_x eq[x]·P(row x at X)` if it is active. -/
def tablePoly (e : List E) (m : Nat) (eqm : Array E) (h : Nat) (w σ : E)
    (terms : List (List Nat × E)) (F : Array (Array E)) : List E :=
  if h ≤ m then [0, w * σ]
  else mulLine (w * (1 + e.getD m 0)) w (activePoly terms F eqm (2 ^ m))

/-- **The round polynomial**, its four coefficients constant first: the six tables'
contributions, the equality weights of the coordinates below the bound one computed once. -/
def tableRound (e : List E) (logs : List Nat) (terms : Array (List (List Nat × E)))
    (sigma : Array E) (st : TableState) : List E :=
  let m := st.free - 1
  let eqm := eqTable (e.take m)
  sumCoeffs 4 6 fun t ↦ tablePoly e m eqm (logs.getD t 0) (st.weights.getD t 0) (sigma.getD t 0)
    (terms.getD t []) (st.cols.getD t #[])

/-- **The fold** at the challenge `c`, binding the highest free coordinate `m`: the active tables'
columns fixed there, every weight times its factor. -/
def tableFold (e : List E) (logs : List Nat) (st : TableState) (c : E) : TableState :=
  let m := st.free - 1
  { cols := Array.ofFn (n := 6) fun t ↦
      if m < logs.getD t 0 then (st.cols.getD t #[]).map (foldHigh c) else st.cols.getD t #[]
    weights := Array.ofFn (n := 6) fun t ↦
      st.weights.getD t 0 * tableFactor e (logs.getD t 0) m c
    free := m }

/-! ## The tables' data -/

/-- A table's rows summed against the equality weights of the point's first `h` coordinates,
`σ = Σ_y eq(e_{<h}, y)·P(row y)`, needed when the table waits (`h < n`). -/
def tableSigma (e : List E) (n h : Nat) (terms : List (List Nat × E)) (F : Array (Array E)) : E :=
  if h < n then
    let eqT := eqTable (e.take h)
    Nat.fold (2 ^ h) (fun y _ acc ↦
      acc + eqT.getD y 0 * (Form.mk terms).evaluate fun i ↦ (F.getD i #[]).getD y 0) 0
  else 0

/-- A table's column evaluations at the end: each folded column's one entry. -/
def finalEvals (F : Array (Array E)) : List E :=
  F.toList.map (·.getD 0 0)

/-- Every table's column evaluations at the end that the prover sends (`sent`), in table order:
all but `KECCAK`'s `idx`, which the verifier evaluates itself. -/
def tableEvals (st : TableState) : List E :=
  (List.range 6).flatMap fun t ↦
    ((finalEvals (st.cols.getD t #[])).zipIdx.filter fun (_, l) ↦ sent t l).map (·.1)

/-- The number of powers of `ξ`: the constraints' and one per side. -/
def xiCount : Nat := (tables.map Table.nConstraints).sum + nTrees

/-- The constraint powers of `ξ` and its form powers, one per side. -/
def xiPowers (xi : E) : List E × List E :=
  let nc := (tables.map Table.nConstraints).sum
  ((powers xi xiCount).take nc, (powers xi xiCount).drop nc)

/-- Every table's polynomial, batched by the powers of `ξ`. -/
def tableTermsOf (xi : E) (bus : BusResult) : Array (List (List Nat × E)) :=
  Array.ofFn (n := 6) fun t ↦ rowTerms (xiPowers xi).1 (xiPowers xi).2 bus.forms t

/-- Every table's columns, lifted to `E`, from the instance's columns by global number. -/
def tableInit (cols : Array (Array K)) : Array (Array (Array E)) :=
  Array.ofFn (n := 6) fun t ↦ Array.ofFn (n := (tables.getD t default).width) fun i ↦
    (cols.getD (globalColumnBases.getD t 0 + i.val) #[]).map ofK

/-- Every table's `σ`. -/
def tableSigmas (e : List E) (logs : List Nat) (terms : Array (List (List Nat × E)))
    (F0 : Array (Array (Array E))) : Array E :=
  Array.ofFn (n := 6) fun t ↦
    tableSigma e (logs.foldl max 0) (logs.getD t 0) (terms.getD t []) (F0.getD t #[])

/-- **The table phase, executable.** From the instance's columns `cols` (indexed by global
column), the tables' log-heights `logs` and the bus's result: a grind for the batch's degree in
`ξ`, receive `ξ`, run the rounds, send every table's evaluations. -/
def tableFast (cols : Array (Array K)) (logs : List Nat) (bus : BusResult) : Script Unit :=
  let F0 := tableInit cols
  (Script.grindBits (grindingBits (xiCount - 1))).bind fun _ ↦
  Script.sampleE.bind fun xi ↦
    let terms := tableTermsOf xi bus
    let sigma := tableSigmas bus.point logs terms F0
    (sumcheckBy (tableRound bus.point logs terms sigma) (tableFold bus.point logs)
      (List.replicate (logs.foldl max 0) none) ⟨F0, Array.replicate 6 1, logs.foldl max 0⟩).bind
      fun r ↦ Script.sendList (tableEvals r.2)

end LeanVM.Prover

end
