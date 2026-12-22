module

public import ProverAsm.Model.Table.Kernel

/-!
# The table sumcheck's driver, as the Rust runs it

`table_sumcheck::prove`: one sumcheck over `n = max_t τ_t` variables, the highest bound first. A
table waits until the round binding variable `τ_t - 1`, where `Table::message` expands its state
and adds its sum `σ = (1 + ζ_m)·p(0) + ζ_m·p(1)` to `waiting`; every later round's message was
built by the fold before it (`Table::bind`). The active tables' messages, weighted, make the
quadratic cofactor, `round_polynomial` recovers its missing endpoint from the running claim, which
starts at zero rather than at the target, and its constant, quadratic and cubic coefficients go on
the wire. Each table's claims are its columns' evaluations at its point `χ[..τ_t]`, by `mle_eval`.

The transcript's calls are the script's moves (`add_scalar` a `send`, `sample` a `sample`,
`add_round_poly` its coefficients but the linear one), and `eq_table`, `mle_eval` and `F192::inv`
are their specifications (`eqTable`, `mleK`, `⁻¹`), whose contracts the field library proves.
`tablePhase` adds the caller's part (`cpu::prove_execution`, `table_inputs`): sample `ξ`, batch
each table's forms by its powers.

Parallel site: the claims' `parallel::map_collect`, one task per column, each writing its own
evaluation; modeled as the columns in order.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `TableInput`: a table's log-height, its committed columns, its summand's form. -/
structure TableInput where
  tau : Nat
  cols : List (Array K)
  form : BusForm
  deriving Inhabited

/-- `Claims`: a table's point and its columns' evaluations there. -/
structure Claims where
  chi : List E
  evals : List E

/-- `Table`: a table of the batch and what the rounds have made of it. -/
structure Table where
  tau : Nat
  weight : E
  form : Summand
  cols : List (Array K)
  state : Option State
  nextMessage : Option (E × E)
  deriving Inhabited

/-- `Table::message`: the message of the round binding `m`, built by the last fold, or, in the
table's first active round, from its expanded state, its sum added to `waiting`. -/
def Table.message (t : Table) (eqr : Array E) (m : Nat) (zeta waiting : E) : (E × E) × Table × E :=
  match t.nextMessage with
  | some p => (p, { t with nextMessage := none }, waiting)
  | none =>
    let (state, p0, p1, quadratic) := expand t.form t.cols eqr (2 ^ m)
    ((if zeta = 0 then p1 else p0, quadratic), { t with state := some state },
      waiting + ((1 + zeta) * p0 + zeta * p1))

/-- `Table::bind`: the state folded at `r`, the next round's message built on the way. -/
def Table.bind (t : Table) (r : E) (m : Nat) (eqr : Array E) (atOne : Bool) : Table :=
  match t.state with
  | none => t
  | some state =>
    let (st, msg) := foldAndMessage t.form state r (2 ^ m) eqr atOne
    { t with state := some st, nextMessage := some msg }

/-- `round_polynomial`: the cubic `eq(ζ, Y)·p(Y) + Y·u` from the cofactor's one endpoint and
quadratic coefficient, the other endpoint from `claim = (1 + ζ)·p(0) + ζ·p(1) + u`. -/
def roundPolynomial (msg : E × E) (zeta claim u : E) : List E :=
  let eqZ := 1 + zeta
  let (p0, p1) := if zeta = 0 then (claim + u, msg.1)
    else (msg.1, (claim + u + eqZ * msg.1) * zeta⁻¹)
  let h2 := eqZ * msg.2 + p0 + p1 + msg.2
  [eqZ * p0, claim + h2 + msg.2, h2, msg.2]

/-- `shrink_eq_high`: the upper half of the weights added into the lower, which is kept. -/
def shrinkEqHigh (eqr : Array E) : Array E :=
  Array.ofFn (n := eqr.size / 2) fun i ↦ eqr.getD i 0 + eqr.getD (i + eqr.size / 2) 0

/-- `poly_eval`: Horner's rule from the highest coefficient. -/
def polyEvalR (coeffs : List E) (x : E) : E := coeffs.reverse.foldl (fun acc c ↦ acc * x + c) 0

/-- The driver's state between rounds. -/
structure Driver where
  tables : List Table
  eqr : Array E
  chi : List E
  k : E
  claim : E
  waiting : E

/-- The active tables' messages of the round binding `m`, weighted and summed, in table order. -/
def messages (eqr : Array E) (m : Nat) (zeta : E) :
    List Table → E → (E × E) × List Table × E
  | [], waiting => ((0, 0), [], waiting)
  | t :: ts, waiting =>
    if m < t.tau then
      let (p, t', waiting) := t.message eqr m zeta waiting
      let (msg, ts', waiting) := messages eqr m zeta ts waiting
      ((t.weight * p.1 + msg.1, t.weight * p.2 + msg.2), t' :: ts', waiting)
    else
      let (msg, ts', waiting) := messages eqr m zeta ts waiting
      (msg, t :: ts', waiting)

/-- The tables after the challenge `rk` of the round binding `m`: an active table's weight times
`1 + ζ_m + rk` and its state folded (but in the last round), a waiting one's times `rk`. -/
def bindAll (zeta : List E) (m : Nat) (rk : E) (eqr : Array E) (t : Table) : Table :=
  if m < t.tau then
    let t := { t with weight := t.weight * (1 + zeta.getD m 0 + rk) }
    if 0 < m then t.bind rk m eqr (zeta.getD (m - 1) 0 = 0) else t
  else { t with weight := t.weight * rk }

/-- One round, binding `m`: the messages, the round polynomial on the wire, the challenge. -/
def round (zeta : List E) (m : Nat) (d : Driver) : Script Driver :=
  let (msg, tables, waiting) := messages d.eqr m (zeta.getD m 0) d.tables d.waiting
  let eqr := shrinkEqHigh d.eqr
  let u := d.k * waiting
  let h := roundPolynomial msg (zeta.getD m 0) d.claim u
  (Script.sendList (h.eraseIdx 1)).bind fun _ ↦ Script.sampleE.bind fun rk ↦
    .ret ⟨tables.map (bindAll zeta m rk eqr), eqr, d.chi.set m rk, d.k * rk, polyEvalR h rk,
      waiting⟩

/-- The last `left` rounds, the first of them binding `left - 1`. -/
def rounds (zeta : List E) : Nat → Driver → Script Driver
  | 0, d => .ret d
  | left + 1, d => (round zeta left d).bind (rounds zeta left)

/-- The claims: per table its point and its columns' evaluations there, each sent. -/
def claimsOf (chi : List E) : List Table → Script (List Claims)
  | [] => .ret []
  | t :: ts =>
    let evals := t.cols.map fun col ↦ mleK col (chi.take t.tau)
    (Script.sendList evals).bind fun _ ↦
      (claimsOf chi ts).bind fun cs ↦ .ret (⟨chi.take t.tau, evals⟩ :: cs)

/-- `table_sumcheck::prove`. -/
def prove (inputs : List TableInput) (zeta : List E) : Script (List Claims) :=
  let n := (inputs.map (·.tau)).foldl max 0
  let tables := inputs.map fun i ↦ (⟨i.tau, 1, Summand.new i.form, i.cols, none, none⟩ : Table)
  (rounds zeta n ⟨tables, eqTable (zeta.take (n - 1)), List.replicate n 0, 1, 0, 0⟩).bind
    fun d ↦ claimsOf d.chi d.tables

/-- `table_inputs`: per table its log-height, its columns (from its first global column, `width`
of them), and its forms, one per bus tree (`forms[s][t]`), each scaled by that tree's power of
`ξ` and summed. -/
def tableInputs (taus : List Nat) (forms : List (List BusForm)) (cols : Array (Array K)) (xi : E) :
    List TableInput :=
  let pows := powers xi nTrees
  (List.range 6).map fun t ↦
    { tau := taus.getD t 0
      cols := (cols.toList.drop (globalColumnBases.getD t 0)).take (tables.getD t default).width
      form := BusForm.sum ((List.range nTrees).map fun s ↦
        ((forms.getD s []).getD t default).scaled (pows.getD s 0)) }

/-- The table phase: sample `ξ`, then `prove` on the batched inputs at the bus's point `ζ`. -/
def tablePhase (cols : Array (Array K)) (taus : List Nat) (forms : List (List BusForm))
    (zeta : List E) : Script (List Claims) :=
  Script.sampleE.bind fun xi ↦ prove (tableInputs taus forms cols xi) zeta

end ProverAsm.Model.Table

end
