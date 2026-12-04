/-
  Snark.Gadgets.RbrSpec

  Specifications of the verifier program's building blocks on the invalid state along a history
  and on committed oracles: reading scalars, a sumcheck round in either mode, and a sequence of
  rounds, from the security of the oracle protocol's sumcheck components; the errors of the grand
  product's challenges.
-/

module

public import Common.Statement.Grinding
public import Iop.Statement.Sumcheck
public import Snark.Compiler.Ood
public import Iop.RoundByRound.SpecRules.Leaves
public import Snark.Gadgets.RbrState
public import Snark.Bridges.ToArkLib.SumcheckRound
public import Snark.M3.Seams

/-!
# Building blocks on the invalid state along a history

The invalid state is stated along the history, `HistoryInvalidState cands R x h`: the history `h`
fixes a set of candidate oracles (`cands h`), none of which puts the statement `x` in the relation
`R` (`InvalidState`). The candidates once fixed stay fixed along extensions (`CandsStable`), and
every candidate set is finite with at most `L₀` elements (`CandsBounded`). Two instances:

* the front phases' invalid state on committed oracles, `CommittedInvalidState cands R x h`: the
  history's first commitment is a word `W`, and the candidates are `cands W`
  (`committedInvalidState_iff_historyInvalidState`);
* a claim reduction's one oracle: the one candidate of the empty family of oracles, the oracle read
  through the public data (`candsOne`, `historyInvalidState_one_iff`), with no commitment in the
  history.

This module specifies, in the calculus of `Iop.Statement.Verifier.RoundByRound`:

* `readNSpec`: reading `n` scalars keeps any property stable under reads;
* `sumcheckSpecC`: the verifier program's `sumcheck` (`Iop.sumcheck`), round by
  round, from the invalid state on stage `j` of a sumcheck family to the invalid state on its last
  stage, each challenge charged `L₀ · d / |E|`: the wire's round polynomial (the coefficient the
  claim fixes left out) is decoded into the protocol's message, which passes the protocol's check
  by construction. It is the one proof of the sumcheck rounds: `wireSumcheckSpec` is it at the
  first word's candidates, and `Snark.Piop.sumcheck_sound` at one oracle;
* the errors of the grand product's challenges: `unitError` (a challenge restoring a relation at
  one value at most) and `interpEntry` (a group of such challenges before a continuation).
-/

namespace Snark.Gadgets

open Common.Parameters Common.Transcript Iop Common.Grinding
open OracleComp OracleSpec
open scoped NNReal ENNReal

@[expose] public section

/-! ## The invalid state of a relation, on committed oracles -/

/-- **The invalid state on committed oracles**: the history's first commitment is a word `W`, and
no oracle of `cands W` puts `x` in `R`. -/
def CommittedInvalidState {S : Type} {ι : Type} {O : ι → Type} (cands : Word → Set (∀ i, O i))
    (R : Set ((S × ∀ i, O i) × Unit)) (x : S) (h : List Ev) : Prop :=
  ∃ W, firstWord h = some W ∧ InvalidState (cands W) R x

/-- The invalid state on committed oracles survives later events. -/
theorem CommittedInvalidState.append {S : Type} {ι : Type} {O : ι → Type} {cands : Word → Set (∀ i, O i)}
    {R : Set ((S × ∀ i, O i) × Unit)} {x : S} {h : List Ev} (hD : CommittedInvalidState cands R x h)
    (l : List Ev) : CommittedInvalidState cands R x (h ++ l) := by
  obtain ⟨W, hW, hR⟩ := hD
  exact ⟨W, firstWord_append hW l, hR⟩

section InvalidState

variable {S : Type} {ι : Type} {O : ι → Type}

/-- **The invalid state along a history**: the history fixes a set of candidate oracles, none of
which puts the statement `x` in the relation `R`. -/
def HistoryInvalidState (cands : List Ev → Option (Set (∀ i, O i))) (R : Set ((S × ∀ i, O i) × Unit)) (x : S)
    (h : List Ev) : Prop :=
  ∃ C, cands h = some C ∧ InvalidState C R x

/-- The candidates, once fixed, stay fixed along extensions of the history. -/
def CandsStable (cands : List Ev → Option (Set (∀ i, O i))) : Prop :=
  ∀ h l C, cands h = some C → cands (h ++ l) = some C

/-- Every candidate set is finite with at most `L₀` elements. -/
def CandsBounded (cands : List Ev → Option (Set (∀ i, O i))) (L₀ : ℕ) : Prop :=
  ∀ h C, cands h = some C → C.Finite ∧ C.ncard ≤ L₀

variable {cands : List Ev → Option (Set (∀ i, O i))}

/-- The invalid state along a history survives later events. -/
theorem HistoryInvalidState.append (hs : CandsStable cands) {R : Set ((S × ∀ i, O i) × Unit)} {x : S}
    {h : List Ev} (hD : HistoryInvalidState cands R x h) (l : List Ev) : HistoryInvalidState cands R x (h ++ l) := by
  obtain ⟨C, hC, hR⟩ := hD
  exact ⟨C, hs h l C hC, hR⟩

/-- The first word's candidates are stable. -/
theorem candsStable_firstWord (c : Word → Set (∀ i, O i)) :
    CandsStable fun h ↦ (firstWord h).map c := fun h l C hC ↦ by
  obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hC
  simp [firstWord_append hW l]

/-- The first word's candidates are bounded when every word's are. -/
theorem candsBounded_firstWord {c : Word → Set (∀ i, O i)} {L₀ : ℕ} (hfin : ∀ W, (c W).Finite)
    (hcard : ∀ W, (c W).ncard ≤ L₀) : CandsBounded (fun h ↦ (firstWord h).map c) L₀ :=
  fun _ C hC ↦ by
    obtain ⟨W, -, rfl⟩ := Option.map_eq_some_iff.1 hC
    exact ⟨hfin W, hcard W⟩

/-- **`CommittedInvalidState` is the invalid state along a history** at the first word's
candidates. -/
theorem committedInvalidState_iff_historyInvalidState (c : Word → Set (∀ i, O i)) (R : Set ((S × ∀ i, O i) × Unit)) (x : S)
    (h : List Ev) : CommittedInvalidState c R x h ↔ HistoryInvalidState (fun h ↦ (firstWord h).map c) R x h := by
  constructor
  · rintro ⟨W, hW, hR⟩
    exact ⟨c W, by simp [hW], hR⟩
  · rintro ⟨C, hC, hR⟩
    obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hC
    exact ⟨W, hW, hR⟩

/-- One fixed candidate set is stable. -/
theorem candsStable_const (C : Set (∀ i, O i)) : CandsStable fun _ ↦ some C :=
  fun _ _ _ h ↦ h

end InvalidState

/-! ## One oracle -/

/-- The one point of the empty family of oracles (`Snark.NoOracle`): a claim reduction's oracle
is read through the public data. -/
def noOracle : ∀ i, NoOracle i := fun i ↦ i.elim0

/-- The one candidate. -/
def candsOne : List Ev → Option (Set (∀ i, NoOracle i)) := fun _ ↦ some {noOracle}

theorem candsBounded_one : CandsBounded candsOne 1 := fun _ C hC ↦ by
  obtain rfl := (Option.some.inj hC).symm
  exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]⟩

/-- The invalid state at the one candidate is the relation's failure. -/
theorem historyInvalidState_one_iff {S : Type} (R : Set ((S × ∀ i, NoOracle i) × Unit)) (x : S) (h : List Ev) :
    HistoryInvalidState candsOne R x h ↔ ((x, noOracle), ()) ∉ R := by
  constructor
  · rintro ⟨C, hC, hR⟩
    obtain rfl := (Option.some.inj hC).symm
    exact hR _ rfl
  · intro hn
    exact ⟨_, rfl, fun o ho ↦ by rw [Set.mem_singleton_iff.1 ho]; exact hn⟩

variable {εmax T : ENNReal}

/-! ## Reading scalars -/

/-- **Reading `n` scalars** keeps a property of the history that reads keep, and returns `n`
values. Its entry error is the continuation error. -/
noncomputable def readNSpec (P : List Ev → Prop) (hP : ∀ h x, P h → P (h ++ [Ev.read x]))
    (hT : T ≤ εmax) : (n : ℕ) →
      Spec (VerifierProgram.readScalars n) P (fun xs h ↦ xs.length = n ∧ P h) εmax T T
  | 0 => (Spec.ret (Post := fun xs h ↦ xs.length = 0 ∧ P h) []).mono
      (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1 =>
    ((Spec.readE (Post := fun _ h ↦ P h) (fun h₀ x hp ↦ hP h₀ x hp) hT).bind' fun x ↦
      (readNSpec P hP hT n).bind' fun xs ↦
        (Spec.ret (Post := fun xs h ↦ xs.length = n + 1 ∧ P h) (x :: xs)).mono
          (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

/-- **Reading `n + 1` scalars** ends the current group of challenges: its entry error is `0`. -/
noncomputable def readNSuccSpec (P : List Ev → Prop) (hP : ∀ h x, P h → P (h ++ [Ev.read x]))
    (hT : T ≤ εmax) (n : ℕ) :
    Spec (VerifierProgram.readScalars (n + 1)) P (fun xs h ↦ xs.length = n + 1 ∧ P h) εmax 0 T :=
  (Spec.readE (Post := fun _ h ↦ P h) (fun h₀ x hp ↦ hP h₀ x hp) hT).bind' fun x ↦
    (readNSpec P hP hT n).bind' fun xs ↦
      (Spec.ret (Post := fun xs h ↦ xs.length = n + 1 ∧ P h) (x :: xs)).mono
        (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-- A specification from a precondition that cannot hold. -/
def specOfFalse {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {L : ℝ≥0∞} (h : ∀ h, Pre h → False) :
    Spec p Pre Post εmax L T :=
  (Spec.dead (p := p) (Post := Post) (εmax := εmax) (L := L) (T := T)).mono (fun h' hp ↦ h h' hp)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

/-! ## Wire messages -/

/-- The weighted domain of a wire round: the plain round's unit weights on `0, 1`, or the
weights `1 - r, r` against the equality factor `r`. -/
def wireDomain : Option E → SumcheckRound.WeightedDomain E
  | none => [(0, 1), (1, 1)]
  | some r => [(0, 1 - r), (1, r)]

/-- A wire round polynomial read as the protocol's message: its first `d + 1` coefficients. -/
def toMessage (d : ℕ) (msg : List E) : SumcheckRound.Message E d :=
  Vector.ofFn fun i ↦ msg.getD i 0

/-- `E.sum` is the list's sum. -/
theorem sumE_eq_sum (l : List E) : sumE l = l.sum := by
  unfold sumE
  rw [List.sum_eq_foldl]

/-- Horner's rule is the sum of the coefficients against the powers. -/
theorem polyEval_eq_sum_range (l : List E) (x : E) :
    polyEval l x = ∑ i ∈ Finset.range l.length, l.getD i 0 * x ^ i := by
  induction l with
  | nil => simp [polyEval]
  | cons a l ih =>
    show polyEval l x * x + a = _
    rw [ih, List.length_cons, Finset.sum_range_succ', Finset.sum_mul]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ, mul_assoc]

/-- A wire message of `d + 1` coefficients evaluates as the protocol's message. -/
theorem evaluate_toMessage {d : ℕ} (msg : List E) (hlen : msg.length = d + 1) (x : E) :
    SumcheckRound.evaluate d (toMessage d msg) x = polyEval msg x := by
  rw [polyEval_eq_sum_range, hlen, SumcheckRound.evaluate, ← Fin.sum_univ_eq_sum_range]
  simp [toMessage]

/-- Horner at `0` is the constant coefficient. -/
theorem polyEval_zero (a : E) (l : List E) : polyEval (a :: l) 0 = a := by
  show polyEval l 0 * 0 + a = a
  rw [mul_zero, zero_add]

/-- Horner at `1` is the sum of the coefficients. -/
theorem polyEval_one (l : List E) : polyEval l 1 = l.sum := by
  rw [polyEval_eq_sum_range]
  simp only [one_pow, mul_one]
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih]
    simp [add_comm]

/-- **The plain wire round passes the protocol's check**: the coefficient `c₁ = claim + Σ_{k≥2}
c_k` makes `q(0) + q(1)` the claim. -/
theorem weightedSum_plain {d : ℕ} (claim c₀ : E) (tail : List E) (hlen : tail.length + 2 = d + 1) :
    SumcheckRound.weightedSum d (wireDomain none)
      (toMessage d (c₀ :: (claim + sumE tail) :: tail)) = claim := by
  have hl : (c₀ :: (claim + sumE tail) :: tail).length = d + 1 := by simp; omega
  simp only [SumcheckRound.weightedSum, wireDomain, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, one_mul]
  rw [evaluate_toMessage _ hl, evaluate_toMessage _ hl, polyEval_zero, polyEval_one]
  simp only [List.sum_cons, sumE_eq_sum]
  linear_combination (CharTwo.add_self_eq_zero c₀) + CharTwo.add_self_eq_zero tail.sum

/-- **The equality-mode wire round passes the protocol's check**: the coefficient
`c₀ = claim + r · Σ_{k≥1} c_k` makes `(1 - r) q(0) + r q(1)` the claim. -/
theorem weightedSum_eq {d : ℕ} (claim r : E) (tail : List E) (hlen : tail.length + 1 = d + 1) :
    SumcheckRound.weightedSum d (wireDomain (some r))
      (toMessage d ((claim + r * sumE tail) :: tail)) = claim := by
  have hl : ((claim + r * sumE tail) :: tail).length = d + 1 := by simp; omega
  simp only [SumcheckRound.weightedSum, wireDomain, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  rw [evaluate_toMessage _ hl, evaluate_toMessage _ hl, polyEval_zero, polyEval_one]
  simp only [List.sum_cons, sumE_eq_sum]
  linear_combination r * CharTwo.add_self_eq_zero tail.sum

/-! ## Vectors of lists, grinds, errors -/

/-- The vector of `m` coordinates a list gives, `0` past its end. -/
def vecOf (m : ℕ) (l : List E) : Vector E m := Vector.ofFn fun i ↦ l.getD i 0

/-- A vector is the vector of its list. -/
theorem vecOf_toList {m : ℕ} (v : Vector E m) : vecOf m v.toList = v := by
  apply Vector.ext
  intro i hi
  simp [vecOf]

/-- The vector of a list of the right length lists back to it. -/
theorem toList_vecOf {k : ℕ} (l : List E) (hlen : l.length = k) : (vecOf k l).toList = l := by
  subst hlen
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [vecOf]

/-- A grind keeps a stable property of the history: whatever it adds, `grindEvs b`. -/
noncomputable def grindKeepSpec (P : List Ev → Prop) (hP : ∀ h l, P h → P (h ++ l)) (b : ℕ)
    (hT : T ≤ εmax) :
    Spec (VerifierProgram.grindProofOfWork b) P (fun _ h ↦ P h) εmax (if b = 0 then T else 0) T :=
  Spec.grindP b (fun h₀ hp ↦ hP h₀ _ hp)
    (le_trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))) hT)

/-- The grind's entry error is at most the continuation error. -/
theorem grindEntry_le (b : ℕ) (T : ENNReal) : (if b = 0 then T else 0) ≤ T := by
  split_ifs <;> simp

/-- The error of a round's challenge over at most `L₀` candidates: `L₀ · d / |E|`. -/
noncomputable def roundError (L₀ d : ℕ) : ℝ≥0∞ :=
  L₀ * (((d : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

theorem roundError_mono (L₀ : ℕ) {a b : ℕ} (hab : a ≤ b) : roundError L₀ a ≤ roundError L₀ b := by
  unfold roundError
  gcongr

/-- The entry error of the wire's sumcheck: the continuation error with no round, `0` otherwise
(it starts with a read). -/
def sumcheckEntry : List (Option E) → ℝ≥0∞ → ℝ≥0∞
  | [], T => T
  | _ :: _, _ => 0

theorem sumcheckEntry_le (eqs : List (Option E)) (T : ℝ≥0∞) : sumcheckEntry eqs T ≤ T := by
  cases eqs <;> simp [sumcheckEntry]

/-- The error of a challenge restoring a relation at one value at most, over at most `L₀`
candidates: `L₀ / |E|`. -/
noncomputable def unitError (L₀ : ℕ) : ℝ≥0∞ := L₀ * (Fintype.card E : ℝ≥0∞)⁻¹

/-- The entry error of `n` such challenges before a continuation error `T`. -/
noncomputable def interpEntry (L₀ : ℕ) : ℕ → ℝ≥0∞ → ℝ≥0∞
  | 0, T => T
  | n + 1, T => unitError L₀ + interpEntry L₀ n T

theorem interpEntry_eq (L₀ n : ℕ) (T : ℝ≥0∞) : interpEntry L₀ n T = n * unitError L₀ + T := by
  induction n with
  | zero => simp [interpEntry]
  | succ n ih => rw [interpEntry, ih]; push_cast; ring

theorem le_interpEntry (L₀ n : ℕ) (T : ℝ≥0∞) : T ≤ interpEntry L₀ n T := by
  rw [interpEntry_eq]
  exact le_add_self

theorem interpEntry_mono (L₀ : ℕ) {ρ : ℕ} (hρ : ρ ≤ 2) {x y : ℝ≥0∞} (hxy : x ≤ y) :
    interpEntry L₀ ρ x ≤ interpEntry L₀ 2 y := by
  rw [interpEntry_eq, interpEntry_eq]
  gcongr

/-! ## The wire's sumcheck on the invalid state along a history -/

section Sumcheck

variable {ι : Type} {O : ι → Type} [∀ i, OracleInterface (O i)] {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X O Unit d) (cands : List Ev → Option (Set (∀ i, O i)))

omit [∀ i, OracleInterface (O i)] in
/-- The message's invalid state from the stage's: any message is recorded. -/
theorem historyInvalidState_relMid {j : ℕ} {s : SumcheckRound.Stmt X E j} {h : List Ev}
    (hD : HistoryInvalidState cands (SumcheckRound.rel Φ j) s h) (q : SumcheckRound.Message E d) :
    HistoryInvalidState cands (SumcheckRound.relMid Φ j) (s, q) h := by
  obtain ⟨C, hC, hR⟩ := hD
  exact ⟨C, hC, proverMove_preserves (chk := fun _ _ ↦ true) (f := fun s q ↦ (s, q))
    (relIn := SumcheckRound.rel Φ j) (relOut := SumcheckRound.relMid Φ j)
    (fun _ _ _ _ _ h ↦ h.1) hR q rfl⟩

/-- What a round's wire polynomial gives: `d + 1` coefficients that pass the protocol's check at
the running claim, and the invalid state after the protocol's message. -/
def RoundPolyPostC (j : ℕ) (s : SumcheckRound.Stmt X E j) (eq : Option E) (msg : List E)
    (h : List Ev) : Prop :=
  msg.length = d + 1 ∧ SumcheckRound.weightedSum d (wireDomain eq) (toMessage d msg) = s.2.2 ∧
    HistoryInvalidState cands (SumcheckRound.relMid Φ j) (s, toMessage d msg) h

/-- **The wire's round polynomial** (`Transcript::sumcheck_round_poly`, `transcript.rs`):
reading it preserves the invalid state, and it returns the protocol's message, which passes the
check and is invalid. The grind for the round's degree that follows it preserves the invalid
state too. It starts with a read, so it ends the group of challenges before it: its entry error is
`0`. -/
noncomputable def roundPolySpecC (hs : CandsStable cands) (hd : 1 ≤ d) (j : ℕ)
    (s : SumcheckRound.Stmt X E j) (eq : Option E) (hT : T ≤ εmax) :
    Spec (sumcheckRoundPoly (d + 1) s.2.2 eq) (HistoryInvalidState cands (SumcheckRound.rel Φ j) s)
      (RoundPolyPostC Φ cands j s eq) εmax 0 T :=
  have hr : ∀ h x, HistoryInvalidState cands (SumcheckRound.rel Φ j) s h →
      HistoryInvalidState cands (SumcheckRound.rel Φ j) s (h ++ [Ev.read x]) := fun _ _ hD ↦ hD.append hs _
  match eq with
  | none =>
    (Spec.readE (Post := fun _ h ↦ HistoryInvalidState cands (SumcheckRound.rel Φ j) s h)
      (fun h₀ x hp ↦ hr h₀ x hp) ((grindEntry_le _ T).trans hT)).bind' fun c ↦
      (readNSpec (HistoryInvalidState cands (SumcheckRound.rel Φ j) s) hr
        ((grindEntry_le _ T).trans hT) (d + 1 - 2)).bind' fun tail ↦
        (grindKeepSpec
          (fun h ↦ tail.length = d + 1 - 2 ∧ HistoryInvalidState cands (SumcheckRound.rel Φ j) s h)
          (fun _ l hp ↦ ⟨hp.1, hp.2.append hs l⟩) (grindingBits (d + 1 - 1)) hT).bind' fun _ ↦
        (Spec.ret (Post := RoundPolyPostC Φ cands j s none)
          (c :: (s.2.2 + sumE tail) :: tail)).mono
          (fun h hp ↦ ⟨by simp [hp.1]; omega, weightedSum_plain _ _ _ (by rw [hp.1]; omega),
            historyInvalidState_relMid Φ cands hp.2 _⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | some r =>
    Spec.congr (show (do
        let tail ← VerifierProgram.readScalars (d - 1 + 1)
        VerifierProgram.grindProofOfWork (grindingBits (d + 1 - 1 + 1))
        return (s.2.2 + r * sumE tail) :: tail : VerifierProgram (List E)) =
          sumcheckRoundPoly (d + 1) s.2.2 (some r) by
        show _ = (do
          let tail ← VerifierProgram.readScalars (d + 1 - 1)
          VerifierProgram.grindProofOfWork (grindingBits (d + 1 - 1 + 1))
          return (s.2.2 + r * sumE tail) :: tail)
        rw [show d - 1 + 1 = d + 1 - 1 by omega])
      ((readNSuccSpec (HistoryInvalidState cands (SumcheckRound.rel Φ j) s) hr
        ((grindEntry_le _ T).trans hT) (d - 1)).bind' fun tail ↦
        (grindKeepSpec
          (fun h ↦ tail.length = d - 1 + 1 ∧ HistoryInvalidState cands (SumcheckRound.rel Φ j) s h)
          (fun _ l hp ↦ ⟨hp.1, hp.2.append hs l⟩) (grindingBits (d + 1 - 1 + 1)) hT).bind' fun _ ↦
        (Spec.ret (Post := RoundPolyPostC Φ cands j s (some r))
          ((s.2.2 + r * sumE tail) :: tail)).mono
          (fun h hp ↦ ⟨by simp [hp.1]; omega, weightedSum_eq _ _ _ (by rw [hp.1]; omega),
            historyInvalidState_relMid Φ cands hp.2 _⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)

open Classical in
/-- **A round's challenge**: from an invalid message that passes the check, it leaves the invalid
state on the next stage with probability at most `L₀ · d / |E|`. -/
noncomputable def roundChallengeSpecC {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) (j : ℕ) (hj : j < m)
    (s : SumcheckRound.Stmt X E j) (eq : Option E) (hw : Φ.weight s.1 j = wireDomain eq)
    (msg : List E) :
    Spec VerifierProgram.sampleChallenge (RoundPolyPostC Φ cands j s eq msg)
      (fun c h ↦ HistoryInvalidState cands (SumcheckRound.rel Φ (j + 1)) (s.1, (s.2.1.push c, polyEval msg c)) h)
      εmax (roundError L₀ d + T) T :=
  Spec.sampleE (roundError L₀ d) fun h₀ hpre ↦ by
    obtain ⟨hlen, hcheck, C, hC, hR⟩ := hpre
    obtain ⟨hfin, hcard⟩ := hb h₀ C hC
    refine le_trans ?_ (challenge_error_le
      (fun p c ↦ SumcheckRound.next j p.1 (SumcheckRound.evaluate d p.2 c) c)
      (fun o ↦ SumcheckRound.card_badChallenge_le j Φ H S hj _ o
        (by rw [SumcheckRound.check, hw, hcheck]; exact decide_eq_true rfl)) hfin hcard hR)
    gcongr with c _
    intro hR'
    refine ⟨C, hs _ _ _ hC, ?_⟩
    have he := evaluate_toMessage msg hlen c
    simp only [SumcheckRound.next, he] at hR'
    exact hR'

/-- What the wire's sumcheck gives from stage `j`: the invalid state on its last stage `m`, at the
point the challenges complete and the final claim. -/
def SumcheckPostC (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) :
    Prop :=
  j + r.1.length = m ∧
    HistoryInvalidState cands (SumcheckRound.rel Φ m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h

/-- **The wire's sumcheck** (`sumcheck`, `transcript.rs`) from stage `j`, the rounds' modes given
by `eqs`: from the invalid state on stage `j` at the challenges `cv` so far and the running claim,
to the invalid state on the last stage `m`; each challenge charged `L₀ · d / |E|`, every group of
challenges being one challenge followed by a read. -/
noncomputable def sumcheckSpecC {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) (hd : 1 ≤ d)
    (he : roundError L₀ d + T ≤ εmax) (x : X) :
    (eqs : List (Option E)) → (j : ℕ) → (cv : Vector E j) → (claim : E) →
      j + eqs.length = m → (∀ k (hk : k < eqs.length), Φ.weight x (j + k) = wireDomain eqs[k]) →
      Spec (sumcheck claim (d + 1) eqs) (HistoryInvalidState cands (SumcheckRound.rel Φ j) (x, (cv, claim)))
        (SumcheckPostC Φ cands x m cv) εmax (sumcheckEntry eqs T) T
  | [], j, cv, claim, hj, _ =>
    (Spec.ret (Post := SumcheckPostC Φ cands x m cv) ([], claim)).mono (fun h hp ↦ by
      obtain rfl : m = j := by simpa using hj.symm
      exact ⟨rfl, by simpa [vecOf_toList] using hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | eq :: eqs, j, cv, claim, hj, hw =>
    (roundPolySpecC (T := roundError L₀ d + sumcheckEntry eqs T) Φ cands hs hd j (x, (cv, claim))
      eq (le_trans (add_le_add_right (sumcheckEntry_le eqs T) _) he)).bind' fun msg ↦
      (roundChallengeSpecC Φ cands H S hs hb j (by simp at hj; omega) (x, (cv, claim)) eq
        (hw 0 (by simp)) msg).bind' fun c ↦
        (sumcheckSpecC H S hs hb hd he x eqs (j + 1) (cv.push c) (polyEval msg c)
          (by simp at hj; omega)
          (fun k hk ↦ by
            have h := hw (k + 1) (by simp; omega)
            rwa [show j + (k + 1) = j + 1 + k by omega] at h)).bind'
          fun ⟨pt, fin⟩ ↦ (Spec.ret (Post := SumcheckPostC Φ cands x m cv) (c :: pt, fin)).mono
            (fun h hp ↦ ⟨by have := hp.1; dsimp only at this ⊢; simp only [List.length_cons]; omega,
              by simpa [Vector.toList_push] using hp.2⟩)
            (fun _ _ h ↦ h)
            le_rfl le_rfl le_rfl

end Sumcheck

/-! ## The front phases' sumcheck, on the first word's candidates -/

section FirstWord

variable {I : M3.Generic.OracleInstance} {X : Type} {d : ℕ}
  (Φ : SumcheckRound.Family E X (TheOracle I) Unit d)
  (cands : Word → Set (∀ i, TheOracle I i))

/-- What the wire's sumcheck gives from stage `j`, on the first word's candidates. -/
def SumcheckPost (x : X) (m : ℕ) {j : ℕ} (cv : Vector E j) (r : List E × E) (h : List Ev) :
    Prop :=
  j + r.1.length = m ∧ CommittedInvalidState cands (SumcheckRound.rel Φ m) (x, (vecOf m (cv.toList ++ r.1), r.2)) h

/-- **The wire's sumcheck on the first word's candidates**: `sumcheckSpecC` at
`fun h ↦ (firstWord h).map cands`. -/
noncomputable def wireSumcheckSpec {m : ℕ} (H : Φ.Consistent m) (S : Φ.Sound m) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) (hd : 1 ≤ d)
    (he : roundError L₀ d + T ≤ εmax) (x : X) (eqs : List (Option E)) (j : ℕ) (cv : Vector E j)
    (claim : E) (hj : j + eqs.length = m)
    (hw : ∀ k (hk : k < eqs.length), Φ.weight x (j + k) = wireDomain eqs[k]) :
    Spec (sumcheck claim (d + 1) eqs) (CommittedInvalidState cands (SumcheckRound.rel Φ j) (x, (cv, claim)))
      (SumcheckPost Φ cands x m cv) εmax (sumcheckEntry eqs T) T :=
  (sumcheckSpecC Φ (fun h ↦ (firstWord h).map cands) H S (candsStable_firstWord cands)
    (candsBounded_firstWord hfin hcard) hd he x eqs j cv claim hj hw).mono
    (fun h hp ↦ (committedInvalidState_iff_historyInvalidState _ _ _ h).1 hp)
    (fun _ h hp ↦ ⟨hp.1, (committedInvalidState_iff_historyInvalidState _ _ _ h).2 hp.2⟩) le_rfl le_rfl le_rfl

end FirstWord

end
end Snark.Gadgets
