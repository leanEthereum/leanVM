module

public import LeanVM.Protocol.Spine.Instance
import LeanVM.ToMathlib.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Claims, seams and the Keccak predicate

The statements between the protocol's phases. In order:

* the Keccak predicate along a point: the table sumcheck carries it as a zero test, and after it
  the predicate holds at the point drawn (`KeccakRegion.HoldsOn`, `card_auxStage_push_le`);
* claims and seams: the statement types between phases and their relations, so a phase is built
  and proved knowing only its two seams.
-/

namespace LeanVM.Protocol

@[expose] public section

/-!
## The Keccak predicate along a point

`M3Holds` asks of the Keccak region (`KeccakRegion.Holds`) that at every step `x` the state in
slots `25 … 49` is the first twelve rounds of the state in slots `0 … 24`. The protocol does not
check this with challenges of its own: the Keccak reduction's first claim compares the two at the
point `inst` of the `KECCAK` table's claims, which the table sumcheck draws. So the predicate is
carried through the table sumcheck as a zero test that the sumcheck's challenges evaluate one
coordinate at a time, and after the table sumcheck it is the predicate at `inst`
(`KeccakRegion.HoldsOn`): for every output word (`outputWords`: the lanes, the piece, the value
windows), the multilinear extension of the difference (`KeccakRegion.delta`) over the steps
vanishes at `inst`. The test is per output word, not per lane: the reduction weighs the middle
state's bits by the output words, and a word that is a window of a lane is not an `E`-linear
function of the lane.

The table sumcheck binds the variables highest first (its point is its challenges reversed), so
the zero test binds the *high* coordinates first: `ZeroOnHi δ acc n` says the extension of `δ` on
`n` bits, its last `|acc|` coordinates bound to `acc`, vanishes on the whole remaining cube
(`foldHi`). With nothing bound it is `δ = 0` on the cube (`zeroOnHi_nil`), so `HoldsOn [] ↔ Holds`
(`holdsOn_nil`); with everything bound it is the extension at the point (`zeroOnHi_full`); and a
fresh coordinate keeps a failing test failing except at one value at most
(`card_zeroOnHi_cons_le`), the escape the table sumcheck's rounds absorb within their own
`3/|E|`: a candidate alive after a round either had a true claim and passed the test before it,
or the challenge is among the round polynomial's three agreements with the honest one, or it is
the test's one root.

Written from the specification (the Keccak reduction's first claim, `verify_keccak` in
`crates/verifier/src/keccak.rs` at leanVM `40f877dc`); nothing here transcribes Rust.
-/

section

open LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier (outputWords keccakOutputWords windowOffsets outputWordWindows wordOf)

namespace KeccakZero

/-- The equality weight of the bits of `w` against the point `acc`: bit `i` of `w` weighs
`acc[i]` when set and `1 - acc[i]` when not. -/
def eqAt : List E → ℕ → E
  | [], _ => 1
  | a :: acc, w => (if w % 2 = 1 then a else 1 - a) * eqAt acc (w / 2)

/-- The table `δ` on `n` bits with its high `|acc|` coordinates bound to `acc`, at the index `v`
of the low coordinates. -/
def foldHi (δ : ℕ → E) (n : ℕ) (acc : List E) (v : ℕ) : E :=
  ∑ w ∈ Finset.range (2 ^ acc.length), eqAt acc w * δ (v + 2 ^ (n - acc.length) * w)

/-- The multilinear extension of `δ` on `n` bits, its high coordinates bound to `acc`, vanishes on
the remaining cube. -/
def ZeroOnHi (δ : ℕ → E) (acc : List E) (n : ℕ) : Prop :=
  ∀ v < 2 ^ (n - acc.length), foldHi δ n acc v = 0

/-- Nothing bound: the table itself. -/
theorem foldHi_nil (δ : ℕ → E) (n v : ℕ) : foldHi δ n [] v = δ v := by
  simp [foldHi, eqAt]

/-- Binding one more coordinate, the next lower one. -/
theorem foldHi_cons (δ : ℕ → E) {n : ℕ} (c : E) {acc : List E} (h : acc.length < n) (v : ℕ) :
    foldHi δ n (c :: acc) v =
      (1 - c) * foldHi δ n acc v + c * foldHi δ n acc (v + 2 ^ (n - acc.length - 1)) := by
  obtain ⟨m, h1, h2, h3⟩ : ∃ m, n - (acc.length + 1) = m ∧ n - acc.length = m + 1 ∧
      n - acc.length - 1 = m := ⟨n - (acc.length + 1), rfl, by omega, by omega⟩
  unfold foldHi
  rw [List.length_cons, h1, h2, Nat.add_sub_cancel, pow_succ, mul_comm _ 2, Finset.sum_range_two_mul,
    Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have e0 : eqAt (c :: acc) (2 * w) = (1 - c) * eqAt acc w := by
    simp [eqAt, Nat.mul_mod_right, Nat.mul_div_cancel_left w (by norm_num : 0 < 2)]
  have e1 : eqAt (c :: acc) (2 * w + 1) = c * eqAt acc w := by
    simp only [eqAt]
    rw [ite_eq_left (by omega), show (2 * w + 1) / 2 = w by omega]
  have i0 : v + 2 ^ m * (2 * w) = v + 2 ^ (m + 1) * w := by
    rw [pow_succ]; ring
  have i1 : v + 2 ^ m * (2 * w + 1) = v + 2 ^ m + 2 ^ (m + 1) * w := by
    rw [pow_succ]; ring
  rw [e0, e1, i0, i1]
  ring

/-- Nothing bound: the table vanishes on the cube. -/
theorem zeroOnHi_nil (δ : ℕ → E) (n : ℕ) : ZeroOnHi δ [] n ↔ ∀ v < 2 ^ n, δ v = 0 := by
  simp [ZeroOnHi, foldHi_nil]

/-- Everything bound: the extension vanishes at the point. -/
theorem zeroOnHi_full (δ : ℕ → E) {acc : List E} {n : ℕ} (h : acc.length = n) :
    ZeroOnHi δ acc n ↔ ∑ w ∈ Finset.range (2 ^ n), eqAt acc w * δ w = 0 := by
  unfold ZeroOnHi foldHi
  rw [h, Nat.sub_self, pow_zero]
  constructor
  · intro hz
    simpa using hz 0 Nat.one_pos
  · intro hz v hv
    obtain rfl : v = 0 := by omega
    simpa using hz

/-- A table that vanishes on the cube passes the test at every point. -/
theorem zeroOnHi_of_zero (δ : ℕ → E) {n : ℕ} (hδ : ∀ v < 2 ^ n, δ v = 0) (acc : List E)
    (hacc : acc.length ≤ n) : ZeroOnHi δ acc n := by
  intro v hv
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw' := Finset.mem_range.1 hw
  have hlt : v + 2 ^ (n - acc.length) * w < 2 ^ n := by
    calc v + 2 ^ (n - acc.length) * w < 2 ^ (n - acc.length) + 2 ^ (n - acc.length) * w := by
          omega
      _ = 2 ^ (n - acc.length) * (w + 1) := by ring
      _ ≤ 2 ^ (n - acc.length) * 2 ^ acc.length := Nat.mul_le_mul_left _ hw'
      _ = 2 ^ n := by rw [← pow_add, Nat.sub_add_cancel hacc]
  rw [hδ _ hlt, mul_zero]

/-- **The escape**: a failing test passes after a fresh coordinate at one value at most. -/
theorem card_zeroOnHi_cons_le (δ : ℕ → E) {n : ℕ} {acc : List E} (hacc : acc.length < n)
    (hne : ¬ ZeroOnHi δ acc n) : Nat.card {c : E // ZeroOnHi δ (c :: acc) n} ≤ 1 := by
  obtain ⟨u, hu, hfu⟩ : ∃ u < 2 ^ (n - acc.length), foldHi δ n acc u ≠ 0 := by
    by_contra hall
    exact hne fun v hv ↦ by_contra fun h0 ↦ hall ⟨v, hv, h0⟩
  set m := n - acc.length - 1 with hm
  have hpow : 2 ^ (n - acc.length) = 2 * 2 ^ m := by
    rw [show n - acc.length = m + 1 by omega, pow_succ, mul_comm]
  obtain ⟨v, hv, hAB⟩ : ∃ v < 2 ^ m,
      foldHi δ n acc v ≠ 0 ∨ foldHi δ n acc (v + 2 ^ m) ≠ 0 := by
    by_cases hum : u < 2 ^ m
    · exact ⟨u, hum, Or.inl hfu⟩
    · refine ⟨u - 2 ^ m, by omega, Or.inr ?_⟩
      rwa [Nat.sub_add_cancel (by omega)]
  rw [Finite.card_le_one_iff_subsingleton]
  refine ⟨fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ Subtype.ext ?_⟩
  have hv' : v < 2 ^ (n - (c₁ :: acc).length) := by
    simp only [List.length_cons]; rw [show n - (acc.length + 1) = m by omega]; exact hv
  have z₁ := h₁ v hv'
  have z₂ := h₂ v hv'
  rw [foldHi_cons δ c₁ hacc] at z₁
  rw [foldHi_cons δ c₂ hacc] at z₂
  set A := foldHi δ n acc v
  set B := foldHi δ n acc (v + 2 ^ m)
  have hdiff : (c₁ - c₂) * (B - A) = 0 := by linear_combination z₁ - z₂
  rcases mul_eq_zero.1 hdiff with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have hBA : B = A := sub_eq_zero.1 h
    rw [hBA] at z₁
    have hA : A = 0 := by linear_combination z₁
    rcases hAB with h' | h'
    · exact h' hA
    · exact h' (hBA.trans hA)

/-- The escape for a family of tests: if one fails, all pass after a fresh coordinate at one
value at most. -/
theorem card_forall_zeroOnHi_cons_le {ι : Type} (δ : ι → ℕ → E) {n : ℕ} {acc : List E}
    (hacc : acc.length < n) (hne : ¬ ∀ i, ZeroOnHi (δ i) acc n) :
    Nat.card {c : E // ∀ i, ZeroOnHi (δ i) (c :: acc) n} ≤ 1 := by
  push Not at hne
  obtain ⟨i, hi⟩ := hne
  refine le_trans ?_ (card_zeroOnHi_cons_le (δ i) hacc hi)
  have := Fintype.ofFinite E
  exact Nat.card_le_card_of_injective (fun c ↦ ⟨c.1, c.2 i⟩)
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h :)

end KeccakZero

open KeccakZero

/-! ### The Keccak region along a point -/

namespace KeccakRegion

variable {S : Shape} (r : KeccakRegion S)

/-- Output word `w` of a state as an element of `E`. -/
def outWordE (a : KeccakState) (w : ℕ) : E := ofK (K.ofLane ((outputWords a).getD w 0))

/-- Output word `w < 25` of a state is its lane `w`. -/
theorem outputWords_getD_lane (a : KeccakState) {w : ℕ} (hw : w < 25) :
    (outputWords a).getD w 0 = Keccak.lane a w := by
  rw [outputWords, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by simp [keccakOutputWords, windowOffsets]; omega)]
  simp [outputWordWindows, hw, wordOf]

/-- Output word `w` of the difference at step `x`: word `w` of the first twelve rounds of the
input state, minus word `w` of the state committed in slots `25 … 49`; zero past the steps. -/
def delta (c : Column (r.logSteps + 6)) (w : Fin keccakOutputWords) (x : ℕ) : E :=
  if hx : x < 2 ^ r.logSteps then
    outWordE (keccakSegment 0 (r.state c 0 ⟨x, hx⟩)) w - outWordE (r.state c 25 ⟨x, hx⟩) w
  else 0

/-- The Keccak predicate along the bound coordinates `acc` (high first): every output word's
difference passes the zero test. -/
def HoldsOn (c : Column (r.logSteps + 6)) (acc : List E) : Prop :=
  ∀ w : Fin keccakOutputWords, ZeroOnHi (r.delta c w) acc r.logSteps

/-- With nothing bound, the Keccak predicate along a point is the Keccak predicate: the output
words hold the lanes. -/
theorem holdsOn_nil (c : Column (r.logSteps + 6)) : r.HoldsOn c [] ↔ r.Holds c := by
  unfold HoldsOn Holds
  simp only [zeroOnHi_nil, delta]
  constructor
  · intro h x
    refine (state_ext fun l hl ↦ ?_).symm
    have e := h ⟨l, by simp [keccakOutputWords, windowOffsets]; omega⟩ x.val x.isLt
    rw [dite_eq_left x.isLt, sub_eq_zero, outWordE, outWordE, outputWords_getD_lane _ hl,
      outputWords_getD_lane _ hl] at e
    have hl' : ∀ u : UInt64, (K.ofLane u).lane = u := fun _ ↦ rfl
    have e' := congrArg K.lane (ofK_injective e)
    rwa [hl', hl'] at e'
  · intro h w x hx
    rw [dite_eq_left hx, sub_eq_zero, ← h ⟨x, hx⟩]

/-- The Keccak predicate passes the test at every point. -/
theorem holdsOn_of_holds {c : Column (r.logSteps + 6)} (h : r.Holds c) (acc : List E)
    (hacc : acc.length ≤ r.logSteps) : r.HoldsOn c acc := fun l ↦
  zeroOnHi_of_zero _ (((r.holdsOn_nil c).mpr h) l |> (zeroOnHi_nil _ _).mp) acc hacc

end KeccakRegion

/-! ### The instance's Keccak predicate along the table sumcheck -/

namespace M3Instance

variable (I : M3Instance)

/-- The Keccak predicate at a point of the table sumcheck, in coordinate order: along the region's
low `logSteps` coordinates (all of them when the region fits in the sumcheck), the point of the
`KECCAK` table's claims. -/
def auxAt (point : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, r.HoldsOn (I.keccakColumn r q) (point.take (min r.logSteps I.τmax))

/-- The Keccak predicate during the table sumcheck, after the challenges `ch` (in the order
drawn): the challenges past the first `τmax − logSteps` bind the region's coordinates, highest
first. -/
def auxStage (ch : List E) (q : Column I.μ) : Prop :=
  ∀ r ∈ I.keccak, r.HoldsOn (I.keccakColumn r q) ((ch.drop (I.τmax - r.logSteps)).reverse)

/-- Before the first challenge, the Keccak predicate. -/
theorem auxStage_nil (q : Column I.μ) : I.auxStage [] q ↔ I.aux q := by
  simp only [auxStage, aux, List.drop_nil, List.reverse_nil, KeccakRegion.holdsOn_nil]

/-- After the last challenge, the Keccak predicate at the point, the challenges reversed. -/
theorem auxStage_full (q : Column I.μ) {ch : List E} (hch : ch.length = I.τmax) :
    I.auxStage ch q ↔ I.auxAt ch.reverse q := by
  unfold auxStage auxAt
  refine forall₂_congr fun r _ ↦ ?_
  rw [List.reverse_drop, hch, show I.τmax - (I.τmax - r.logSteps) = min r.logSteps I.τmax by
    omega]

/-- The Keccak predicate holds along every point. -/
theorem auxAt_of_aux {q : Column I.μ} (h : I.aux q) (point : List E) : I.auxAt point q :=
  fun r hr ↦ r.holdsOn_of_holds (h r hr) _ ((List.length_take_le _ _).trans (min_le_left _ _))

/-- **The escape at a round of the table sumcheck**: a failing Keccak predicate passes after a
fresh challenge at one value at most. -/
theorem card_auxStage_push_le (q : Column I.μ) {ch : List E} (hch : ch.length < I.τmax)
    (hne : ¬ I.auxStage ch q) : Nat.card {x : E // I.auxStage (ch ++ [x]) q} ≤ 1 := by
  unfold auxStage at hne ⊢
  rcases hk : I.keccak with _ | r
  · exact absurd (fun r hr ↦ by simp [hk] at hr) hne
  · simp only [hk, Option.mem_def, Option.some.injEq, forall_eq'] at hne ⊢
    by_cases hlt : ch.length < I.τmax - r.logSteps
    · have hd : ∀ x : E, (ch ++ [x]).drop (I.τmax - r.logSteps) = [] := fun x ↦
        List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_singleton]; omega)
      have hd' : ch.drop (I.τmax - r.logSteps) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hd'] at hne
      simp only [hd]
      have : IsEmpty {x : E // r.HoldsOn (I.keccakColumn r q) [].reverse} :=
        ⟨fun x ↦ hne x.2⟩
      rw [Nat.card_of_isEmpty]
      exact Nat.zero_le _
    · have hd : ∀ x : E, ((ch ++ [x]).drop (I.τmax - r.logSteps)).reverse =
          x :: (ch.drop (I.τmax - r.logSteps)).reverse := fun x ↦ by
        rw [List.drop_append_of_le_length (by omega), List.reverse_append]
        rfl
      simp only [hd]
      exact KeccakZero.card_forall_zeroOnHi_cons_le _
        (by simp only [List.length_reverse, List.length_drop]; omega) hne

end M3Instance

end

/-!
## Claims and seams

The oracle protocol's front is four phases, `commit ⟫ bus ⟫ table ⟫ pub`, then the Keccak
reduction, ring switching and the opening, each a
reduction from a statement to a statement over the one committed stack `q`. The statement
types between phases and the relations on them are fixed here, so a phase is built and proved
knowing only its two seams.

Two kinds of claim, each a statement about an extension read off `q` at a point of `E`:

* a `ColumnClaim`: one column's extension at a point equals a value;
* a `WeightedClaim`: `Σ_x W(x)·q(x)` over the stack equals a value, with `W` a weight of the
  stack's oracle interface (`LeanVM.Protocol.Field`): its cube values and an evaluator the
  verifier can run (§3, Definition 3.13).

The bus phase hands on more than claims: the point `ζ` it ended at, since the table sumcheck
runs at it (§5.5), and the *forms* it built, one per side and sumcheck table, each a weighted
sum of row polynomials of the table (`Form`); the forms' values at `ζ` must add up, side by
side, to the totals the bus phase computed (`totals`). A row polynomial is one of the instance's
degree, at most `d` by type: the table sumcheck's round polynomials have degree `d + 1`, so its
completeness is owed only on terms within the bound. No polynomial with coefficients in `E` is
built: the row polynomials are over `K` and the weights carry `E`.

* `commit`: the statement is the public input; it holds when `M3Holds` of the oracle itself.
  Completeness starts from `commitHonest`, which also asks the padding rows to be honest
  (`M3Honest`): soundness cannot extract them.
* `bus`: the point, the forms and totals, and the boundary claims; it holds when every
  constraint's extension is zero at the point, the forms sum to the totals, every claim holds,
  and so do the public lines and the Keccak predicate.
* `table`: column claims and the table sumcheck's point; it holds when every claim and the public
  lines hold, and the Keccak predicate along the point (`M3Instance.auxAt`: the table sumcheck
  turns the predicate on the cube into its multilinear test at the point it draws, above).
* `pub`: column claims and the point; it holds when every claim holds, and the Keccak predicate
  along the point.
* `done`: nothing, and holds.

The claim pools have the sizes the instance fixes (`busClaims`, `tableClaims`, `pubClaims`): one
claim per boundary column, then per column of each sumcheck table, then per public line. A seam says which
claims hold, not which values a phase pools: that is fixed by the phase's knowledge soundness.
Seams carry no challenge; the escape "violated on the cube, zero at `ζ`" is charged to the bus
phase, where `ζ` is drawn (§5.5).
-/

section

open LeanVM.Parameters CompPoly CPoly CMlPolynomialEval

/-! ### Claims -/

/-- A claim on one column of the stack: its extension at a point equals a value. -/
structure ColumnClaim (I : M3Instance) where
  /-- The column. -/
  col : I.ColumnId
  /-- The point, in `E`. -/
  point : Vector E (I.κ col)
  /-- The claimed value. -/
  value : E

/-- The claim holds of the stack `q`. -/
def ColumnClaim.Holds {I : M3Instance} (q : Column I.μ) (c : ColumnClaim I) : Prop :=
  eval₂Mle (I.column q c.col).values (algebraMap K E) c.point = c.value

/-- A weighted claim on the stack: the inner product of a weight with the stack, the stack's
oracle answer to that weight, equals a value. -/
structure WeightedClaim (I : M3Instance) where
  /-- The weight. -/
  weight : Weight E I.μ
  /-- The claimed value. -/
  value : E

/-- The claim holds of the stack `q`. -/
def WeightedClaim.Holds {I : M3Instance} (q : Column I.μ) (c : WeightedClaim I) : Prop :=
  c.weight.pair (algebraMap K E) q.values = c.value

/-! ### Row polynomials and forms -/

namespace M3Instance

variable (I : M3Instance)

/-- A polynomial of a row of table `j` within the instance's degree bound. -/
abbrev RowPoly (j : Fin I.ntab) : Type :=
  {p : CMvPolynomial (I.width j) K // p.totalDegree ≤ I.d}

/-- A form on table `j`: a weighted sum, with weights in `E`, of row polynomials. -/
abbrev Form (j : Fin I.ntab) : Type := List (E × I.RowPoly j)

/-- The virtual table of a row polynomial: its value on every row of the table, lifted to
`E`. -/
def virtualTable (q : Column I.μ) (j : Fin I.ntab) (P : CMvPolynomial (I.width j) K) :
    CMlPolynomialEval E (I.τ j) :=
  Vector.ofFn fun x ↦ ofK (P.eval (I.row q j x))

/-- The value of a form on the stack at a point of its table: the weighted sum of the virtual
tables' extensions there. -/
def Form.eval {j : Fin I.ntab} (f : I.Form j) (q : Column I.μ) (z : Vector E (I.τ j)) : E :=
  (f.map fun t ↦ t.1 * evalMle (I.virtualTable q j t.2.1) z).sum

/-- The point of a sumcheck table inside the point of the table sumcheck: its low `τ j`
coordinates. -/
def lowPoint (p : Vector E I.τmax) (j : I.SumcheckTables) : Vector E (I.τ j.1) :=
  Vector.cast (min_eq_left (I.τ_le_τmax j)) (p.take (I.τ j.1))

end M3Instance

/-! ### Seam statements -/

/-- What the bus phase hands on, in the shape of the Rust verifier's `BusResult`: the point `ζ`
the bus phase ended at, the forms it built per side (push, pull, count) and sumcheck table, their
totals per side, and the boundary columns' claims. -/
structure BusOut (I : M3Instance) where
  /-- The point, on the sumcheck tables' variables. -/
  point : Vector E I.τmax
  /-- The forms, per side and sumcheck table. -/
  forms : Fin 3 → (j : I.SumcheckTables) → I.Form j.1
  /-- The totals the forms must sum to, per side. -/
  totals : Fin 3 → E
  /-- The boundary columns' claims. -/
  columns : Vector (ColumnClaim I) I.busClaims

/-- What the table sumcheck hands on: column claims, and the point it ended at, along which the
Keccak predicate now holds. -/
structure TableOut (I : M3Instance) where
  /-- The column claims. -/
  columns : Vector (ColumnClaim I) I.tableClaims
  /-- The sumcheck's final point, in coordinate order. -/
  point : Vector E I.τmax

/-- What the public-input phase hands on: column claims, now with the public lines' claims, and
the table sumcheck's point. -/
structure PubOut (I : M3Instance) where
  /-- The column claims. -/
  columns : Vector (ColumnClaim I) I.pubClaims
  /-- The table sumcheck's final point. -/
  point : Vector E I.τmax

/-! ### Seam relations

Each is a set of `((statement, oracle), witness)` with the one oracle the stack and the witness
trivial: after the commit phase the oracle is the witness. -/

/-- The stack behind the one oracle. -/
abbrev theStack {I : M3Instance} (o : ∀ i, TheOracle I i) : Column I.μ := o 0

namespace Seam

variable (I : M3Instance)

/-- The seam of a predicate of the statement and the stack behind the one oracle. -/
def of {S : Type} (P : S → Column I.μ → Prop) : Set ((S × ∀ i, TheOracle I i) × Unit) :=
  {p | P p.1.1 (theStack p.1.2)}

/-- After the commit phase: `M3Holds` of the oracle itself, which pins the oracle to the witness
of record. -/
def commit := of I (M3Holds I)

/-- Before the bus phase, for completeness: `M3Honest`, the stack's padding rows honest too. -/
def commitHonest := of I (M3Honest I)

/-- After the bus phase: every constraint of every sumcheck table has extension zero at the
point, every side's forms sum to the side's total at the point, every boundary claim holds, and
what the bus did not touch. -/
def bus := of I fun (s : I.Stmt × BusOut I) q ↦
  (∀ j : I.SumcheckTables, ∀ C ∈ I.constraints j.1,
    evalMle (I.virtualTable q j.1 C) (I.lowPoint s.2.point j) = 0) ∧
  (∀ side, ∑ j : I.SumcheckTables,
    M3Instance.Form.eval I (s.2.forms side j) q (I.lowPoint s.2.point j) = s.2.totals side) ∧
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.PublicLinesHold s.1 q ∧ I.aux q

/-- After the table sumcheck: every column claim holds, the public lines hold, and the Keccak
predicate holds at the point. -/
def table := of I fun (s : I.Stmt × TableOut I) q ↦
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.PublicLinesHold s.1 q ∧ I.auxAt s.2.point.toList q

/-- After the public-input phase: every column claim holds, and the Keccak predicate at the table
sumcheck's point. -/
def pub := of I fun (s : I.Stmt × PubOut I) q ↦
  (∀ c ∈ s.2.columns.toList, c.Holds q) ∧ I.auxAt s.2.point.toList q

/-- After the opening phase: nothing is left to check. -/
def done := of I fun (_ : Unit) _ ↦ True

end Seam

end

end

end LeanVM.Protocol
