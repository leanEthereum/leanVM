module

public import LeanVM.Protocol.TableSumcheck
public import LeanVM.Protocol.EndToEnd.Front.BusDoom
public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Front.BusSpec
public import LeanVM.Protocol.EndToEnd.Front.BusShare
public import LeanVM.Protocol.EndToEnd.Complete.BusLayout
import LeanVM.Protocol.BusSecurity
public import LeanVM.Protocol.EndToEnd.Front.BusGkr

/-!
# The bus and table phases on doom

The bus phase and the table sumcheck as the verifier runs them, specified on the oracle
protocol's relations in the calculus of verifier programs. In order:

* the table sumcheck's relations read as doom transitions (`xiSecurity`, `finalValuesSecurity`);
* the table sumcheck's final values: the loop `tableTerms` returns `refTableTerms` of what it
  reads (`tableTermsSpec`);
* the bus phase on doom (`verifyBusBalance`, `gkrLayersSpec`);
* the table sumcheck on doom, under the identities `TableFid` that make the program's target,
  final value and claims the protocol's.
-/

namespace LeanVM.Protocol.EndToEnd.Front

@[expose] public section

/-!
## The table sumcheck's relations

The table sumcheck phase's parts on the typed framework (`LeanVM.Protocol.TableSumcheck`): the
batching challenge's and the final values' securities (`xiSecurity`, `finalValuesSecurity`) and
the rounds' family. Read as doom transitions:

* `xi_escape`: the batching challenge `ξ` escapes doom on the bus seam with probability at most
  `L₀ · (B + 2) / |E|`;
* `tableFamily_sound`: the rounds' family (`Sumcheck.familyInv` of `tableSummand`, with the
  invariant `TableSumcheck.inv`: the side condition, the Keccak predicate along the challenges)
  is sound, a challenge restoring a broken invariant at one value at most;
* `finalValues_keep`: values that pass the final check carry doom on the rounds' last stage to doom
  on the table seam at `tableOut`.
-/

section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

variable (I : M3Instance)

/-- The error of the batching challenge over at most `L₀` candidates: `L₀ · (B + 2) / |E|`. -/
noncomputable def xiError (L₀ : ℕ) : ℝ≥0∞ :=
  L₀ * ((((I.B + 3 - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

open Classical in
/-- **The batching challenge escapes** doom on the bus seam with probability at most
`L₀ · (B + 2) / |E|`. -/
theorem xi_escape {L₀ : ℕ} {C : Set (∀ i, TheOracle I i)} (hfin : C.Finite)
    (hcard : C.ncard ≤ L₀) (s : I.Stmt × BusOut I) (hpre : RelDoom C (Seam.bus I) s) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ξ ↦ ¬ RelDoom C
      (Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I))
      (start I s ξ (powerBatch (claimed I s) ξ))).card : ℝ≥0∞) ≤ xiError I L₀ :=
  draw_escape_le (xiSecurity I) hfin hcard hpre rfl

/-- The rounds' family. -/
noncomputable abbrev tableFamily : SumcheckRound.Family E (Data I) (TheOracle I) Unit 3 :=
  Sumcheck.familyInv (tableSummand I) Sumcheck.unitWeights nodes (inv I)

/-- The rounds' family is consistent (the summand has degree at most three in each variable). -/
theorem tableFamily_consistent (hd : I.d ≤ 2) : (tableFamily I).Consistent I.τmax :=
  Sumcheck.familyInv_consistent (tableSummand I) Sumcheck.unitWeights nodes
    (tableSummand_degree I hd) nodes_injective (inv I)

/-- The rounds' family is sound: a challenge restores a broken invariant at one value at most
(`inv_sound`). -/
theorem tableFamily_sound : (tableFamily I).Sound I.τmax :=
  fun ctx j c hj h ↦ inv_sound I ctx j c hj h

/-- The rounds' first stage is the batching challenge's output relation. -/
theorem tableFamily_rel_zero :
    SumcheckRound.rel (tableFamily I) 0 =
      Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I) :=
  (Sumcheck.rel_zero_inv (tableSummand I) Sumcheck.unitWeights nodes (inv I)).trans (relIn_inv I)

/-- **The final values keep doom**: values that pass the final check carry doom on the rounds'
last stage to doom on the table seam. -/
theorem finalValues_keep {C : Set (∀ i, TheOracle I i)}
    {s : SumcheckRound.Stmt (Data I) E I.τmax}
    (hpre : RelDoom C (SumcheckRound.rel (tableFamily I) I.τmax) s) (v : Vector E I.tableColumns)
    (hc : Sumcheck.finalCheck (tableSummand I) s v = true) :
    RelDoom C (Seam.table I) (tableOut I s v) :=
  say_keep (finalValuesSecurity I) hpre v hc

end

/-!
## The table sumcheck's final values

`tableTerms` (`crates/verifier/src/bus.rs`) reads each table's row evaluations, in table
order, and accumulates the final check's value and the column claims. `refTableTerms` is the same
computation on the evaluations read, a pure function; `tableTermsSpec` says the loop reads them (one
list per table, of the table's width) and returns `refTableTerms` of them, keeping any property of
the history that reads keep.
-/

section

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open scoped ENNReal

/-- The per-table loop of `table_sumcheck` on the evaluations read, one list per table. -/
def refTableTerms (constraintPowers formPowers point : List E) :
    List (Table × ℕ × List Form × E) → List (List E) → ℕ → E → List Verifier.ColumnClaim →
      E × List Verifier.ColumnClaim
  | [], _, _, final, claims => (final, claims)
  | _ :: _, [], _, final, claims => (final, claims)
  | (table, height, forms, weight) :: rest, evaluations :: evs, cursor, final, claims =>
    let summand := dot ((constraintPowers.drop cursor).take table.nConstraints)
      (table.constraints evaluations)
    let final := final +
      weight * (summand + dot formPowers (forms.map (·.evaluate (evaluations.getD · 0))))
    let claims := claims ++ evaluations.zipIdx.map fun (value, column) ↦
      ⟨globalColumnBases.getD table.opcode 0 + column, point.take height, value⟩
    refTableTerms constraintPowers formPowers point rest evs (cursor + table.nConstraints) final
      claims

/-- The lead of the loop: the follower's with no table, `0` otherwise (it starts with a read). -/
def rowsLead : List (Table × ℕ × List Form × E) → ℝ≥0∞ → ℝ≥0∞
  | [], T => T
  | _ :: _, _ => 0

theorem rowsLead_le (rows : List (Table × ℕ × List Form × E)) (T : ℝ≥0∞) : rowsLead rows T ≤ T := by
  cases rows <;> simp [rowsLead]

/-- What the loop read: one list per table, of the table's width. -/
def ReadShape (rows : List (Table × ℕ × List Form × E)) (evs : List (List E)) : Prop :=
  List.Forall₂ (fun r ev ↦ ev.length = r.1.width) rows evs

variable {εmax : ℝ≥0∞}

/-- The lead of reading columns `l` of table `op`: `0` if the first is read, the follower's
otherwise. -/
def colsLead (op : ℕ) : List ℕ → ℝ≥0∞ → ℝ≥0∞
  | c :: _, T => if sent op c then 0 else T
  | [], T => T

theorem colsLead_le (op : ℕ) (l : List ℕ) (T : ℝ≥0∞) : colsLead op l T ≤ T := by
  cases l with
  | nil => exact le_rfl
  | cons c l => by_cases hs : sent op c <;> simp [colsLead, hs]

/-- A table's first column is read: its lead is `0`. -/
theorem colsLead_range (op w : ℕ) (hw : 0 < w) (T : ℝ≥0∞) : colsLead op (List.range w) T = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [List.range_succ_eq_map]
  have hidx : keccakIdx = 105 := by decide +kernel
  simp [colsLead, sent, hidx]

/-- **Reading one column** of table `op`: read when the prover sends it, the row index at
`point` otherwise. -/
noncomputable def readColSpec {T : ℝ≥0∞} (hT : T ≤ εmax) (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) (op c : ℕ) (point : List E) :
    Spec (if sent op c then VerifierProgram.readScalar else pure (indexMle point)) P
      (fun _ h ↦ P h) εmax (if sent op c then 0 else T) T :=
  if hs : sent op c then
    Spec.congr (by simp [hs]) ((Spec.readE (Post := fun _ h ↦ P h)
      (fun h₀ x hp ↦ hP h₀ x hp) hT).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl)
  else
    Spec.congr (by simp [hs]) ((Spec.ret (Post := fun _ h ↦ P h) (indexMle point)).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp [hs]) le_rfl)

/-- **Reading a table's columns** `l` (`readTableEvaluations`): one value per column, keeping
`P`. -/
noncomputable def readColsSpec {T : ℝ≥0∞} (hT : T ≤ εmax) (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) (op : ℕ) (point : List E) :
    (l : List ℕ) → Spec (l.mapM fun c ↦
        if sent op c then VerifierProgram.readScalar else pure (indexMle point)) P
      (fun xs h ↦ xs.length = l.length ∧ P h) εmax (colsLead op l T) T
  | [] => Spec.congr (by rw [List.mapM_nil]; rfl)
      ((Spec.ret (Post := fun xs h ↦ xs.length = ([] : List ℕ).length ∧ P h) []).mono
        (fun _ h ↦ ⟨rfl, h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl)
  | c :: l =>
    Spec.congr (List.mapM_cons ..).symm
      (((readColSpec ((colsLead_le op l T).trans hT) P hP op c point).bind' fun x ↦
        (readColsSpec hT P hP op point l).bind' fun xs ↦
        (Spec.ret (Post := fun ys h ↦ ys.length = (c :: l).length ∧ P h) (x :: xs)).mono
          (fun _ h ↦ ⟨by simp [h.1], h.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
        (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
        (by
          show _ ≤ (if sent op c then 0 else T)
          split_ifs
          exacts [le_rfl, colsLead_le op l T]) le_rfl)

/-- **The final values' loop**: it reads one list per table, of the table's width (each positive),
and returns `refTableTerms` of them, keeping `P`. -/
noncomputable def tableTermsSpec {T : ℝ≥0∞} (hT : T ≤ εmax) (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) (cps fps point : List E) :
    (rows : List (Table × ℕ × List Form × E)) → (∀ r ∈ rows, 0 < r.1.width) →
      (cursor : ℕ) → (final : E) → (claims : List Verifier.ColumnClaim) →
      Spec (tableTermsClaims cps fps point rows cursor final claims) P
        (fun r h ↦ ∃ evs, ReadShape rows evs ∧
          r = refTableTerms cps fps point rows evs cursor final claims ∧ P h) εmax
        (rowsLead rows T) T
  | [], _, cursor, final, claims =>
    (Spec.ret (Post := fun r h ↦ ∃ evs, ReadShape [] evs ∧
      r = refTableTerms cps fps point [] evs cursor final claims ∧ P h) (final, claims)).mono
      (fun _ hp ↦ ⟨[], List.Forall₂.nil, rfl, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | (table, height, forms, weight) :: rest, hw, cursor, final, claims =>
    have hw0 : 0 < table.width := hw _ List.mem_cons_self
    ((readColsSpec (le_trans (rowsLead_le rest T) hT) P hP table.opcode (point.take height)
      (List.range table.width)).bind' fun evaluations ↦
      (tableTermsSpec hT (fun h ↦ evaluations.length = (List.range table.width).length ∧ P h)
        (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) cps fps point rest
        (fun r hr ↦ hw r (List.mem_cons_of_mem _ hr)) _ _ _).mono (fun _ hp ↦ hp)
        (fun r h ⟨evs, hs, hr, hl, hp⟩ ↦ ⟨evaluations :: evs,
          List.Forall₂.cons (by rw [hl, List.length_range]) hs, hr, hp⟩) le_rfl le_rfl
          le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl
      (le_of_eq (colsLead_range _ _ hw0 _)) le_rfl

end

/-!
## The bus phase on doom

`verifyBusBalance layout` (`crates/verifier/src/bus.rs`) is the oracle protocol's `busPhase`
(`LeanVM.Protocol.Bus`) on the wire, with two parts the protocol does not have: the grind before
the fingerprint challenges (`busGrindingBits`, the challenges' error `2^{μ_bus}/|E|` discounted by
it) and the bytecode share's sumcheck (`BusShare`), which returns only the true share, the
fingerprint's part the protocol computes from the public bytecode. Its parts are specified
on the protocol's relations, in the calculus of verifier programs:

* `alwaysSpec`: a sub-program from a fact that already decides its postcondition (the count root
  `0`, which the later `require` rejects);
* `gkrSpec`: `verify_gkr_grand_products` (`bus.rs`), from doom on the relation after
  the fingerprint challenges (`Bus.afterChallenge`) to "the count root is `0`, or doom on the
  argument's output relation": the roots' message is the protocol's (`Bus.rootsSecurity`), the
  roots are the layer-`0` statement (`Gkr.relIn_iff_layerRel_zero`), and the walk, each step
  drawing its own combiner, is `gkrLayersSpec`.
-/

section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

/-! ### A decided postcondition -/

variable {εmax : ℝ≥0∞}

/-- **A sub-program whose postcondition is already decided**: if every return satisfies `Post`
(whatever the history), doom holds throughout and no challenge escapes it. The lead is the
follower's, capped at `1`. -/
noncomputable def alwaysSpec {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {T : ℝ≥0∞} (hpost : ∀ a h, Post a h) (hT : min 1 T ≤ εmax) :
    Spec p Pre Post εmax (min 1 T) T where
  D _ _ := True
  V _ _ := min 1 T
  le_one _ _ := min_le_left _ _
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read := by intros; trivial
  grind := by intros; trivial
  commit := by intros; trivial
  sample := by
    intros
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  query := by intros; exact le_rfl
  moveEnd := by intro _ _ _ _ _ _ hD; exact absurd trivial hD
  retEnd := by intro _ _ _ _ _ hD; exact absurd trivial hD
  retDoom := by intros; exact le_rfl
  post := by intros; exact hpost _ _
  bound := by
    intros
    exact le_trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))) hT

/-- `alwaysSpec` before a follower of lead `0`. -/
noncomputable def alwaysSpec0 {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} (hpost : ∀ a h, Post a h) : Spec p Pre Post εmax 0 0 :=
  (alwaysSpec (T := 0) hpost (by simp)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

/-! ### Several challenges in a row -/

/-- A sum over the tuples of `n + 1` challenges is a sum over the first and the rest. -/
theorem sum_fin_succ_fun (n : ℕ) (F : (Fin (n + 1) → E) → ℝ≥0∞) :
    ∑ w, F w = ∑ x : E, ∑ v : Fin n → E, F (Fin.cons x v) := by
  rw [← (Fin.consEquiv fun _ ↦ E).sum_comp, Fintype.sum_prod_type]
  rfl

/-- **`n` challenges in a row**, then a sub-program: the expectation of a function of the return
is at most the average, over the tuples of challenges, of a bound on the sub-program's. -/
theorem retExp_sampleN_bind_le {β : Type} (g : β → List Ev → ℝ≥0∞) (h₀ : List Ev) :
    ∀ (n : ℕ) (k : List E → VerifierProgram β) (B : List E → ℝ≥0∞),
      (∀ xs l, VerifierProgram.retExp g h₀ l (k xs) ≤ B xs) → ∀ l,
      VerifierProgram.retExp g h₀ l ((VerifierProgram.sampleChallenges n).bind k) ≤
        ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹ * ∑ v : Fin n → E, B (List.ofFn v)
  | 0, k, B, hk, l => by
    simpa [VerifierProgram.sampleChallenges] using hk [] l
  | n + 1, k, B, hk, l => by
    show (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ x : E, VerifierProgram.retExp g h₀ (l ++ [Ev.sample x])
        (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x ::
            xs)).bind k) ≤ _
    have ih : ∀ x : E, VerifierProgram.retExp g h₀ (l ++ [Ev.sample x])
        (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x ::
            xs)).bind k) ≤
        ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹ * ∑ v : Fin n → E, B (x :: List.ofFn v) := fun x ↦ by
      rw [VerifierProgram.bind_assoc]
      exact retExp_sampleN_bind_le g h₀ n (fun xs ↦ k (x :: xs)) (fun xs ↦ B (x :: xs))
        (fun xs l ↦ hk _ l) _
    calc (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ x : E, VerifierProgram.retExp g h₀ (l ++ [Ev.sample x])
          (((VerifierProgram.sampleChallenges n).bind fun xs ↦ VerifierProgram.ret (x ::
              xs)).bind k)
        ≤ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ x : E,
          ((Fintype.card E : ℝ≥0∞) ^ n)⁻¹ * ∑ v : Fin n → E, B (x :: List.ofFn v) := by
          gcongr with x
          exact ih x
      _ = ((Fintype.card E : ℝ≥0∞) ^ (n + 1))⁻¹ * ∑ v : Fin (n + 1) → E, B (List.ofFn v) := by
          rw [sum_fin_succ_fun, ← Finset.mul_sum, ← mul_assoc, pow_succ, ENNReal.mul_inv
            (by simp) (by simp), mul_comm ((Fintype.card E : ℝ≥0∞)⁻¹)]
          congr 2
          funext x
          congr 1
          funext v
          rw [List.ofFn_succ]
          rfl

/-- A program of challenges and returns only: no prover move. -/
inductive SampleOnly {α : Type} : VerifierProgram α → Prop
  | ret (a : α) : SampleOnly (.ret a)
  | fail : SampleOnly .fail
  | sample {k : E → VerifierProgram α} : (∀ c, SampleOnly (k c)) → SampleOnly (.sample k)

/-- What a program of challenges reaches is a program of challenges. -/
theorem SampleOnly.after {α : Type} {p : VerifierProgram α} (hp : SampleOnly p) :
    ∀ {l : List Ev} {q : VerifierProgram α}, p.after l = some q → SampleOnly q := by
  induction hp with
  | ret a =>
    intro l q h
    cases l with
    | nil => simp [VerifierProgram.after] at h; subst h; exact .ret a
    | cons e l => cases e <;> simp [VerifierProgram.after] at h
  | fail =>
    intro l q h
    cases l with
    | nil => simp [VerifierProgram.after] at h; subst h; exact .fail
    | cons e l => cases e <;> simp [VerifierProgram.after] at h
  | sample _ ih =>
    intro l q h
    cases l with
    | nil => simp [VerifierProgram.after] at h; subst h; exact .sample ‹_›
    | cons e l =>
      cases e <;> simp [VerifierProgram.after] at h
      exact ih _ h

/-- A program of challenges makes no prover move. -/
theorem SampleOnly.not_isMove {α : Type} {q : VerifierProgram α} (hq : SampleOnly q) : ¬
    q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]

/-- The fingerprint challenges `(α, β)` as the wire draws them: sixteen slot weights, then
`β`. -/
def abProg : VerifierProgram (List E × E) :=
  (VerifierProgram.sampleChallenges (2 ^ busBits)).bind fun as ↦
    VerifierProgram.sampleChallenge.bind fun b ↦ VerifierProgram.ret (as, b)

/-- The wire's sixteen weights as the protocol's. -/
def toAlpha (as : List E) : Fin 16 → E := fun i ↦ as.getD i 0

/-- Challenges, then a program of challenges, make a program of challenges. -/
theorem sampleOnly_sampleN_bind {β : Type} :
    ∀ (n : ℕ) (k : List E → VerifierProgram β), (∀ xs, SampleOnly (k xs)) →
      SampleOnly ((VerifierProgram.sampleChallenges n).bind k)
  | 0, k, hk => hk []
  | n + 1, k, hk => .sample fun x ↦ by
    have h := sampleOnly_sampleN_bind n (fun xs ↦ k (x :: xs)) fun xs ↦ hk (x :: xs)
    simpa only [VerifierProgram.ret_bind, VerifierProgram.bind_assoc, VerifierProgram.pure_eq,
      VerifierProgram.bind_eq] using h

theorem sampleOnly_abProg : SampleOnly abProg :=
  sampleOnly_sampleN_bind _ _ fun _ ↦ .sample fun _ ↦ .ret _

theorem toAlpha_ofFn (v : Fin 16 → E) : toAlpha (List.ofFn v) = v := by
  funext i
  fin_cases i <;> rfl

/-! ### The fingerprint challenges -/

section Challenges

variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i)) (input : I.Stmt)

/-- The error of the fingerprint challenges over at most `L₀` candidates:
`L₀ · 2^{μ_bus} / |E|` (Theorem 5.1). -/
noncomputable def abError (L₀ : ℕ) : ℝ≥0∞ := L₀ * (overE (2 ^ I.μBus) : ℝ≥0∞)

open Classical in
/-- From a stack outside `M3Holds`, the fingerprint challenges that satisfy the relation after
them are at most a fraction `2^{μ_bus} / |E|` (`Bus.challengeSecurity`). -/
theorem ab_card_le (hI : Bus.Conditions I) (o : ∀ i, TheOracle I i)
    (ho : ((input, o), ()) ∉ Seam.commit I) :
    (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ab ↦
      (((input, ab), o), ()) ∈ Bus.afterChallenge I).card : ℝ≥0∞) ≤
        (overE (2 ^ I.μBus) : ℝ≥0∞) := by
  have h := Typed.sample_escape (Bus.challengeSecurity hI) input o
    (fun w hw ↦ by cases w; exact ho hw) rfl
  have h : Pr{let c ← $ᵗ ((Fin 16 → E) × E)}[(((input, c), o), ()) ∈ Bus.afterChallenge I] ≤
      (overE (2 ^ I.μBus) : ℝ≥0∞) :=
    le_trans (prEvent_mono _ _ _ fun c hc ↦ ⟨(), hc⟩) h
  rw [SampleableType.prEvent_uniformSample, div_eq_mul_inv, mul_comm] at h
  exact h

variable {εmax : ℝ≥0∞}

open Classical in
/-- **The fingerprint challenges** (`weights = samples(2^BUS_BITS)`, `beta = sample()`,
`bus.rs`): one group of seventeen challenges, the protocol's one challenge `(α, β)`,
escaping the commitment's doom with probability at most `L₀ · 2^{μ_bus} / |E|`. -/
noncomputable def abSpec (hI : Bus.Conditions I) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hlt : abError I L₀ < 1) {T : ℝ≥0∞} :
    Spec abProg (HDoom cands (Seam.commit I) input)
      (fun ab h ↦ HDoom cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h) εmax
      (abError I L₀ + T) T :=
  Spec.ofNoMove (fun _ ha ↦ (sampleOnly_abProg.after ha).not_isMove) hlt fun h₀ hp ↦ by
    obtain ⟨W, hW, hR⟩ := hp
    let bad : (Fin 16 → E) × E → Prop := fun ab ↦
      ∃ o ∈ cands W, (((input, ab), o), ()) ∈ Bus.afterChallenge I
    unfold VerifierProgram.escRet abProg
    refine le_trans (retExp_sampleN_bind_le _ h₀ 16 _
      (fun as ↦ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, if bad (toAlpha as, b) then 1 else 0)
      (fun as l ↦ ?_) []) ?_
    · show (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, (if HDoom cands (Bus.afterChallenge I)
          (input, (toAlpha as, b)) (h₀ ++ (l ++ [Ev.sample b])) then 0 else 1) ≤ _
      gcongr with b
      by_cases h1 : HDoom cands (Bus.afterChallenge I) (input, (toAlpha as, b))
          (h₀ ++ (l ++ [Ev.sample b]))
      · simp [h1]
      · have h2 : bad (toAlpha as, b) := by
          by_contra h2
          exact h1 ⟨W, firstWord_append hW _, fun o ho hin ↦ h2 ⟨o, ho, hin⟩⟩
        simp [h1, h2]
    · simp only [toAlpha_ofFn]
      have hcardT : (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞) =
          (Fintype.card E : ℝ≥0∞) ^ 16 * Fintype.card E := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring
      calc ((Fintype.card E : ℝ≥0∞) ^ 16)⁻¹ * ∑ v : Fin 16 → E, (Fintype.card E : ℝ≥0∞)⁻¹ *
            ∑ b : E, (if bad (v, b) then 1 else 0)
          = (Fintype.card ((Fin 16 → E) × E) : ℝ≥0∞)⁻¹ *
              ((Finset.univ.filter fun ab ↦ bad ab).card : ℝ≥0∞) := by
            rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← hcardT,
              ← Fintype.sum_prod_type', Finset.sum_boole]
        _ ≤ L₀ * (overE (2 ^ I.μBus) : ℝ≥0∞) :=
            card_exists_le (hfin W) (hcard W)
              (fun o ab ↦ (((input, ab), o), ()) ∈ Bus.afterChallenge I)
              fun o ho ↦ ab_card_le I input hI o (hR o ho)

end Challenges

/-! ### The roots and the walk -/

section Gkr

variable (I : M3Instance) (cands : Word → Set (∀ i, TheOracle I i))
  (data : Bus.Data I)

/-- The roots' message keeps doom: from doom after the fingerprint challenges, a nonzero count
root makes doom on the grand product's input relation. -/
theorem roots_keep (hI : Bus.Conditions I) {C : Set (∀ i, TheOracle I i)}
    (hpre : RelDoom C (Bus.afterChallenge I) data) (shared count : E) (hc : count ≠ 0) :
    RelDoom C (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data, ![shared, shared, count]) :=
  say_keep (Bus.rootsSecurity hI) hpre (shared, count) (by simpa using hc)

/-- The protocol's roots statement is the wire's GKR state at layer `0`. -/
theorem rootStmt_eq (shared count : E) :
    Gkr.rootStmt 3 (data, ![shared, shared, count]) =
      layerStmtOf data 0 ⟨[shared, shared, count], []⟩ := by
  refine Prod.ext rfl (Prod.ext (Vector.ext fun i hi ↦ absurd hi (by omega)) ?_)
  funext t
  fin_cases t <;> rfl

/-- What the wire's GKR gives: the count root `0`, which the bus phase rejects, or doom on the
argument's output relation at the point and values it returns. -/
def GkrPost (r : E × List E × List E) (h : List Ev) : Prop :=
  r.1 = 0 ∨ (r.2.1.length = I.μBus ∧ r.2.2.length = 3 ∧
    HDoom cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
      (layerStmtOf data I.μBus ⟨r.2.2, r.2.1⟩) h)

variable {εmax : ℝ≥0∞}

open Classical in
/-- **`verify_gkr_grand_products`** at the depth `μ_bus`: from doom after the fingerprint
challenges to `GkrPost`. Each round's challenge is charged `L₀ · 4 / |E|` at most, each combiner
`L₀ · 2 / |E|`, each combination challenge `L₀ / |E|`. -/
noncomputable def gkrSpec (hI : Bus.Conditions I) {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hμ : I.μBus ≠ 0) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax) (hlam : lambdaError L₀ + 0 ≤ εmax) :
    Spec (verifyGkrGrandProducts I.μBus) (HDoom cands (Bus.afterChallenge I) data)
      (GkrPost I cands data) εmax 0 0 :=
  (Spec.readE (Post := fun _ h ↦ HDoom cands (Bus.afterChallenge I) data h)
    (fun _ _ hp ↦ hp.append _) zero_le).bind' fun shared ↦
  (Spec.readE (Post := fun count h ↦ count = 0 ∨ HDoom cands
      (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data, ![shared, shared, count]) h)
    (fun _ count hp ↦ by
      by_cases hz : count = 0
      · exact .inl hz
      · obtain ⟨W, hW, hR⟩ := hp
        exact .inr ⟨W, firstWord_append hW _, roots_keep I data hI hR shared count hz⟩)
    hlam).bind' fun count ↦
  if hz : count = 0 then
    ((alwaysSpec0 (Post := fun _ _ ↦ True) (fun _ _ ↦ trivial)).bind' fun (s : GkrState) ↦
      (Spec.ret (Post := GkrPost I cands data) (count, s.point, s.values)).mono
        (fun _ _ ↦ .inl hz) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ _ ↦ trivial) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else
    ((gkrLayersSpec (Bus.leaves I) (Bus.riders I) cands data hfin hcard he hT I.μBus 0 (by simp)
      ⟨[shared, shared, count], []⟩).bind' fun s ↦
    (Spec.ret (Post := GkrPost I cands data) (count, s.point, s.values)).mono
      (fun _ hp ↦ by
        unfold LayersPre at hp
        simp only [↓reduceIte] at hp
        exact .inr hp) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun h₀ hp ↦ by
        obtain ⟨W, hW, hR⟩ := hp.resolve_left hz
        unfold LayersPre
        simp only [hμ, ↓reduceIte]
        refine ⟨rfl, rfl, W, hW, fun o ho hin ↦ hR o ho
          ((Gkr.relIn_iff_layerRel_zero 3 I.μBus (Bus.leaves I) (Bus.riders I) _ o).mpr ?_)⟩
        rw [rootStmt_eq I data shared count]
        exact hin) (fun _ _ h ↦ h) le_rfl (by simp [nextError, hμ]) le_rfl

end Gkr

/-! ### The phase -/

section Phase

/-- What the bus phase reads after the fingerprint challenges: the sixteen slot weights and `β`,
the grand product's point and values, the boundary values, and the bytecode's share, point and
claimed value. -/
structure BusWit where
  /-- The sixteen slot weights. -/
  alphas : List E
  /-- `β`. -/
  beta : E
  /-- The grand product's point. -/
  point : List E
  /-- The three trees' values there. -/
  values : List E
  /-- The memory columns' values. -/
  memory : List E
  /-- `MEMORY_FINAL_COUNTERS`' value. -/
  mf : E
  /-- `BYTECODE_FINAL_COUNTERS`' value. -/
  bf : E
  /-- The bytecode's share of a bytecode leaf. -/
  share : E
  /-- The point the share's sumcheck leaves the bytecode at. -/
  bytecodePoint : List E
  /-- The bytecode's value there, as the proof claims it. -/
  value : E

/-- The bus phase's result on what it read (`Complete.busOut`). -/
def BusWit.result (layout : Verifier.Layout) (w : BusWit) : BusResult :=
  Complete.busOut layout w.alphas w.beta w.point w.values w.memory w.mf w.bf w.share
    w.bytecodePoint w.value

/-- The bus phase after the grand product, followed by `k`: the count root's check, the boundary
values, the bytecode's share and its evaluation (`shareProg`), and `k` of what was read. -/
def busTailK {β : Type} (layout : Verifier.Layout) (k : BusWit → VerifierProgram β)
    (alphas : List E) (beta : E) (r : E × List E × List E) : VerifierProgram β := do
  VerifierProgram.require (r.1 ≠ 0)
  let memory ← VerifierProgram.readScalars 2
  let mf ← VerifierProgram.readScalar
  let bf ← VerifierProgram.readScalar
  let (share, bytecodePoint, value) ← bytecodeShare alphas (r.2.1.take layout.logBytecode)
  computedBytecodeValue layout.bytecode bytecodePoint value
  k ⟨alphas, beta, r.2.1, r.2.2, memory, mf, bf, share, bytecodePoint, value⟩

/-- The share and its evaluation, the share's triple taken apart, are `shareProg`. -/
theorem shareProg_bind {β : Type} (weights low : List E) (words : List K)
    (k : E → List E → E → VerifierProgram β) :
    (bytecodeShare weights low >>= fun x ↦ match x with
      | (share, bytecodePoint, value) =>
        computedBytecodeValue words bytecodePoint value >>= fun _ ↦ k share bytecodePoint value) =
      shareProg weights low words >>= fun r ↦ k r.1 r.2.1 r.2.2 := by
  unfold shareProg
  simp only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  congr 1

/-- **The bus phase followed by `f`** is the depth's check, the grind, the fingerprint
challenges, the grand product at the push side's depth, and the tail followed by `f` of the
result. -/
theorem verifyBusBalance_bind_eq {β : Type} (layout : Verifier.Layout) (f : BusResult →
    VerifierProgram β) :
    (verifyBusBalanceEv computedBytecodeValue layout).bind f =
      (VerifierProgram.require
        ((busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth < 64)).bind
        fun _ ↦ (VerifierProgram.grindProofOfWork
          (busGrindingBits (busLayout [0, layout.logMemory, layout.logBytecode]
            layout.push).depth)).bind fun _ ↦
      abProg.bind fun ab ↦ (verifyGkrGrandProducts
        (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth).bind
        fun r ↦ busTailK layout (fun w ↦ f (w.result layout)) ab.1 ab.2 r := by
  rw [Complete.verifyBusBalanceEv_eq]
  simp only [abProg, busTailK, BusWit.result, VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind, VerifierProgram.pure_eq]

variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (layout : Verifier.Layout)

/-- `n` challenges are a list of `n`: continuations that agree on such lists give one program. -/
theorem sampleN_bind_congr {β : Type} : ∀ (n : ℕ) (k k' : List E → VerifierProgram β),
    (∀ as, as.length = n → k as = k' as) →
      (VerifierProgram.sampleChallenges n).bind k = (VerifierProgram.sampleChallenges n).bind k'
  | 0, k, k', h => h [] rfl
  | n + 1, k, k', h => by
    simp only [VerifierProgram.sampleChallenges, VerifierProgram.bind_eq,
        VerifierProgram.bind_assoc]
    exact congrArg (VerifierProgram.sampleChallenge.bind ·) (funext fun x ↦
      sampleN_bind_congr n _ _ fun as has ↦ h (x :: as) (by simp [has]))

/-- The guard that the slot weights are sixteen. -/
def abGuard (ab : List E × E) : VerifierProgram (List E × E) :=
  if ab.1.length = 2 ^ busBits then VerifierProgram.ret ab else VerifierProgram.fail

/-- The wire's slot weights are sixteen: guarding them changes nothing. -/
theorem abProg_bind_guard : abProg.bind abGuard = abProg := by
  unfold abProg
  rw [VerifierProgram.bind_assoc]
  refine sampleN_bind_congr _ _ _ fun as has ↦ ?_
  rw [VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.sampleChallenge.bind ·) (funext fun b ↦ ?_)
  simp [abGuard, has]

/-- **The fingerprint challenges, with the slot weights' count**: `abSpec` with the length of the
weights recorded. -/
noncomputable def abSpec16 {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hlt : abError I L₀ < 1) :
    Spec abProg (HDoom cands (Seam.commit I) input)
      (fun ab h ↦ ab.1.length = 2 ^ busBits ∧
        HDoom cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h) εmax
      (abError I L₀ + 0) 0 :=
  let P : List E × E → List Ev → Prop := fun ab h ↦ ab.1.length = 2 ^ busBits ∧
    HDoom cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h
  let G : ∀ ab : List E × E, Spec (abGuard ab)
      (fun h ↦ HDoom cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h) P εmax 0 0 :=
    fun ab ↦ if h : ab.1.length = 2 ^ busBits then
      Spec.congr (p := VerifierProgram.ret ab) (by simp [abGuard, h])
        ((Spec.ret (Post := P) ab).mono (fun _ hp ↦ ⟨h, hp⟩) (fun _ _ hq ↦ hq) le_rfl le_rfl
          le_rfl)
    else Spec.congr (p := VerifierProgram.fail) (by simp [abGuard, h]) Spec.fail
  Spec.congr abProg_bind_guard ((abSpec I cands input hI hfin hcard hlt (T := 0)).bind' G)

/-- The boundary values keep doom: from doom on the grand product's output relation, the values
sent make doom on the bus seam at the protocol's output. -/
theorem values_keep {C : Set (∀ i, TheOracle I i)}
    {ℓ : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus}
    (hpre : RelDoom C (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)) ℓ)
    (vals : Vector E I.busClaims) : RelDoom C (Seam.bus I) (ℓ.1.1, Bus.busOut hI ℓ vals) :=
  say_keep (Bus.valuesSecurity hI) hpre vals rfl

/-- The grand product's last statement on what the bus phase read. -/
def BusWit.layer (w : BusWit) : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus :=
  layerStmtOf (input, (toAlpha w.alphas, w.beta)) I.μBus ⟨w.values, w.point⟩

/-- The boundary values as the protocol's message. -/
def BusWit.vals (w : BusWit) : Vector E I.busClaims := vecOf I.busClaims (w.memory ++ [w.mf, w.bf])

/-- **The bus seam on the wire, at what was read**: the share is the bytecode's true share, and
no candidate puts the protocol's output on the values read in the bus seam. -/
def BusAt (w : BusWit) (h : List Ev) : Prop :=
  w.point.length = I.μBus ∧ w.values.length = 3 ∧ w.memory.length = 2 ∧
    w.share = shareTotal (vecOf (2 ^ 4) w.alphas)
      (slotValues layout.bytecode (w.point.take layout.logBytecode)) ∧
    HDoom cands (Seam.bus I) (input, Bus.busOut hI (w.layer I input) (w.vals I)) h

/-- `BusAt` from its parts. -/
theorem busAt_of {alphas : List E} {beta : E} {point values memory : List E} {mf bf share : E}
    {bytecodePoint : List E} {value : E} {h : List Ev} (h1 : point.length = I.μBus) (h2 : values.length = 3)
    (h3 : memory.length = 2)
    (h4 : share = shareTotal (vecOf (2 ^ 4) alphas)
      (slotValues layout.bytecode (point.take layout.logBytecode)))
    (h5 : HDoom cands (Seam.bus I) (input, Bus.busOut hI
      (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩)
      (vecOf I.busClaims (memory ++ [mf, bf]))) h) :
    BusAt I hI cands input layout ⟨alphas, beta, point, values, memory, mf, bf, share,
      bytecodePoint, value⟩ h :=
  ⟨h1, h2, h3, h4, h5⟩

variable {εmax : ℝ≥0∞}

open Classical in
/-- **The bus phase's tail, then a continuation** specified from the bus seam at what was read:
the count root's check (which rejects the root `0`), the boundary values (the protocol's last
message), the bytecode's share (`shareCheckSpec`, through one candidate oracle `o₀`; each of its
rounds' challenges at `2/|E|`), then `k`. The bytecode has `2 ^ (logBytecode + busBits)` words and
its log-size is within the push side's depth, as `build_layout` makes them. -/
noncomputable def busTailSpec {β : Type} {k : BusWit → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ℝ≥0∞} (hLk : Lk ≤ εmax) (o₀ : ∀ i, TheOracle I i)
    (he : roundError 1 2 + 0 ≤ εmax)
    (hbc : layout.bytecode.length = 2 ^ (layout.logBytecode + busBits))
    (hlb : layout.logBytecode ≤ I.μBus)
    (K : ∀ w : BusWit, w.alphas.length = 2 ^ busBits →
      Spec (k w) (BusAt I hI cands input layout w) Q εmax Lk T)
    (alphas : List E) (halpha : alphas.length = 2 ^ busBits) (beta : E)
    (r : E × List E × List E) :
    Spec (busTailK layout k alphas beta r) (GkrPost I cands (input, (toAlpha alphas, beta)) r) Q
      εmax 0 T :=
  let P : List Ev → Prop := fun h ↦ r.2.1.length = I.μBus ∧ r.2.2.length = 3 ∧
    HDoom cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
      (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨r.2.2, r.2.1⟩) h
  have hP : ∀ h x, P h → P (h ++ [Ev.read x]) := fun _ _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.append _⟩
  (Spec.require (Post := fun _ h ↦ P h) fun _ hp hc ↦ hp.resolve_left hc).bind' fun _ ↦
  (readNSuccSpec P hP zero_le 1).bind' fun memory ↦
  (Spec.readE (Post := fun _ h ↦ memory.length = 2 ∧ P h)
    (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) zero_le).bind' fun mf ↦
  let P' : E → List Ev → Prop := fun bf h ↦ r.2.1.length = I.μBus ∧ r.2.2.length = 3 ∧
    memory.length = 2 ∧
    HDoom cands (Seam.bus I) (input, Bus.busOut hI
      (layerStmtOf (input, (toAlpha alphas, beta)) I.μBus ⟨r.2.2, r.2.1⟩)
      (vecOf I.busClaims (memory ++ [mf, bf]))) h
  (Spec.readE (Post := P')
    (fun _ bf hp ↦ by
      obtain ⟨hm, hl, hv, W, hW, hR⟩ := hp
      exact ⟨hl, hv, hm, W, firstWord_append hW _, values_keep I hI hR _⟩) zero_le).bind'
    fun bf ↦
  if hl : r.2.1.length = I.μBus then
    Spec.congr (shareProg_bind alphas (r.2.1.take layout.logBytecode) layout.bytecode
      fun share bytecodePoint value ↦
        k ⟨alphas, beta, r.2.1, r.2.2, memory, mf, bf, share, bytecodePoint, value⟩).symm <|
    ((shareCheckSpec (T := Lk) I o₀
      (by rw [hbc, List.length_take, hl, Nat.min_eq_left hlb]; rfl) (P' bf)
      (fun _ l hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.append l⟩)
      (fun _ hp ↦ by obtain ⟨W, hW, -⟩ := hp.2.2.2; exact ⟨W, hW⟩) hLk he).bind' fun s ↦
      (K ⟨alphas, beta, r.2.1, r.2.2, memory, mf, bf, s.1, s.2.1, s.2.2⟩ halpha).mono
        (fun _ hp ↦ busAt_of I hI cands input layout hp.1.1 hp.1.2.1 hp.1.2.2.1 hp.2 hp.1.2.2.2)
        (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else specOfFalse fun _ hp ↦ hl hp.1

/-- **The bus phase, then a continuation** (`verify_bus_balance`, `bus.rs`): from the
commitment's doom (no candidate satisfies `M3Holds`, `Seam.commit`) to the bus seam at what was
read, then `f` of the result, specified from there by `K`, at the depth `μ_bus` of the push side.
The fingerprint challenges are charged `L₀ · 2^{μ_bus} / |E|`, after the grind of
`busGrindingBits μ_bus` bits (`hab`, the discounted bound); every later group of challenges (a
sumcheck round's, the descendants' combination challenges with the next combiner, the bytecode
share's rounds) at most `L₀ · 4 / |E|`. -/
noncomputable def busThenSpec {β : Type} {f : BusResult → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ℝ≥0∞} (hLk : Lk ≤ εmax)
    (K : ∀ w : BusWit, w.alphas.length = 2 ^ busBits →
      Spec (f (w.result layout)) (BusAt I hI cands input layout w) Q εmax Lk T)
    {L₀ : ℕ} (hfin : ∀ W, (cands W).Finite)
    (hcard : ∀ W, (cands W).ncard ≤ L₀) (hμ : I.μBus ≠ 0)
    (hdepth : (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth = I.μBus)
    (hbc : layout.bytecode.length = 2 ^ (layout.logBytecode + busBits))
    (hlb : layout.logBytecode ≤ I.μBus) (o₀ : ∀ i, TheOracle I i)
    (hlt : abError I L₀ < 1)
    (hab : (2 : ℝ≥0∞)⁻¹ ^ busGrindingBits I.μBus * (abError I L₀ + 0) ≤ εmax)
    (he : roundError L₀ 4 ≤ εmax) (hT : interpLead L₀ 2 (lambdaError L₀) ≤ εmax)
    (hlam : lambdaError L₀ + 0 ≤ εmax) (hs : roundError 1 2 + 0 ≤ εmax) :
    Spec ((verifyBusBalanceEv computedBytecodeValue layout).bind f)
      (HDoom cands (Seam.commit I) input) Q εmax
      (if busGrindingBits I.μBus = 0 then abError I L₀ + 0 else 0) T :=
  Spec.congr (by rw [verifyBusBalance_bind_eq, hdepth]; rfl) <|
    (Spec.require (c := I.μBus < 64) (Post := fun _ h ↦ HDoom cands (Seam.commit I) input h)
      fun _ hp _ ↦ hp).bind' fun _ ↦
    (Spec.grindP (Post := fun _ h ↦ HDoom cands (Seam.commit I) input h)
      (busGrindingBits I.μBus) (fun _ hp ↦ hp.append _) hab).bind' fun _ ↦
    (abSpec16 I hI cands input hfin hcard hlt).bind' fun ab ↦
      if h : ab.1.length = 2 ^ busBits then
        ((gkrSpec I cands (input, (toAlpha ab.1, ab.2)) hI hfin hcard hμ he hT hlam).bind'
          fun r ↦ busTailSpec I hI cands input layout hLk o₀ hs hbc hlb K ab.1 h ab.2 r).mono
          (fun _ hp ↦ hp.2) (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl
      else specOfFalse fun _ hp ↦ h hp.1

end Phase

end

/-!
## The table sumcheck on doom

`tablePhase layout bus` (`crates/verifier/src/lib.rs` and `bus.rs`) is the oracle
protocol's `tableSumcheck` (`LeanVM.Protocol.TableSumcheck`) on the wire: a grind for the batch's
degree, which the protocol does not have, the batching challenge `ξ`, the plain sumcheck of four coefficients per round (one left out on the wire), the evaluations
of every table's columns, and the final check. Its doom is stated on the protocol's relations at the
protocol's statement `(input, busOut …)` of what the bus phase read (`BusWit`):

* `ξ`: from the bus seam to the sumcheck's input relation, charged `L₀ · (B + 2) / |E|`
  (`xi_escape`);
* the rounds: `wireSumcheckSpec` on the protocol's family, each charged `L₀ · 3 / |E|`;
* the evaluations and the check: the protocol's last message and its check (`finalValues_keep`),
  to the table seam at `tableOut`.

The program computes the target, the final check's value and the claims its own way. The four
identities that make them the protocol's are `TableFid` (the number of rounds is `τ_max`; the
target is the protocol's batched claim; the final check's value is the protocol's formula; every
claim of the protocol's output is among the program's, through a column numbering `colOf`); they
are statements about the instance and the layout only, discharged for leanISA separately.
-/

section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.TableSumcheck
open CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

/-! ### The program's quantities -/

/-- The number of constraints, `Σ n_constraints`. -/
def nCons : ℕ := (tables.map Table.nConstraints).sum

/-- The constraint powers of `ξ`. -/
def cpsOf (ξ : E) : List E := (powers ξ (nCons + nTrees)).take nCons

/-- The form powers of `ξ`. -/
def fpsOf (ξ : E) : List E := (powers ξ (nCons + nTrees)).drop nCons

/-- The rows of the final loop at the point `point` (the challenges reversed). -/
def rowsOf (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    List (Table × ℕ × List Form × E) :=
  List.zip tables (List.zip layout.tableLogHeights
    (List.zip bus.forms (Verifier.tableWeights layout.tableLogHeights bus.point point)))

theorem tables_width_pos : ∀ t ∈ tables, 0 < t.width := by decide +kernel

theorem rowsOf_width_pos (layout : Verifier.Layout) (bus : BusResult) (point : List E) :
    ∀ r ∈ rowsOf layout bus point, 0 < r.1.width := fun _ hr ↦
  tables_width_pos _ (List.of_mem_zip hr).1

variable (I : M3Instance) (hI : Bus.Conditions I) (cands : Word → Set (∀ i, TheOracle I i))
  (input : I.Stmt) (layout : Verifier.Layout)

/-- The protocol's statement after the bus phase, on what it read. -/
def busStmt (w : BusWit) : I.Stmt × BusOut I := (input, Bus.busOut hI (w.layer I input) (w.vals I))

/-- The sumcheck's statement after its rounds. -/
def tableStmt (w : BusWit) (ξ : E) (ch : List E) (claim : E) :
    SumcheckRound.Stmt (Data I) E I.τmax :=
  ((busStmt I hI input w, ξ), (vecOf I.τmax ch, claim))

/-- **The program's computations are the protocol's**: the identities between the table phase's
target, final check and claims and the protocol's batched claim, formula and output claims, at
what the bus phase read. `colOf` numbers the protocol's columns as the program does. -/
structure TableFid (colOf : I.ColumnId → ℕ) (w : BusWit) : Prop where
  /-- The rounds: `max` of the heights is `τ_max`. -/
  rounds : layout.tableLogHeights.foldl max 0 = I.τmax
  /-- The target is the protocol's batched claim. -/
  target : ∀ ξ, dot (fpsOf ξ) (w.result layout).totals =
    powerBatch (claimed I (busStmt I hI input w)) ξ
  /-- The final check's value is the protocol's formula. -/
  formula : ∀ ξ (ch : List E) (evs : List (List E)), ch.length = I.τmax →
    ReadShape (rowsOf layout (w.result layout) ch.reverse) evs →
    (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse (rowsOf layout (w.result layout) ch.reverse) evs
      0 0 []).1 = formula I (busStmt I hI input w, ξ) (vecOf I.τmax ch).reverse
        (vecOf I.tableColumns evs.flatten)
  /-- The protocol's output claims are among the program's. -/
  claims : ∀ ξ (ch : List E) (claim : E) (evs : List (List E)), ch.length = I.τmax →
    ReadShape (rowsOf layout (w.result layout) ch.reverse) evs →
    ∀ c ∈ (tableOut I (tableStmt I hI input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)).2.columns.toList,
      (⟨colOf c.col, c.point.toList, c.value⟩ : Verifier.ColumnClaim) ∈
        (w.result layout).claims ++ (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse
          (rowsOf layout (w.result layout) ch.reverse) evs 0 0 []).2
  /-- Every table has a row of the loop, so the final values are read after the last round. -/
  rows : ∀ pt, rowsOf layout (w.result layout) pt ≠ []

/-- **The table seam on the wire**: the protocol's output at what was read is doomed, its input
statement is `input`, its claims are among the program's, and it is the table sumcheck's output
(`tableOut`) at some final statement and values: its claims are the bus phase's and one per column
of every sumcheck table at the point's low coordinates. -/
def TablePost (colOf : I.ColumnId → ℕ) (claims : List Verifier.ColumnClaim) (h : List Ev) : Prop :=
  ∃ (W : Word) (tout : I.Stmt × TableOut I), firstWord h = some W ∧
    RelDoom (cands W) (Seam.table I) tout ∧ tout.1 = input ∧
    (∀ c ∈ tout.2.columns.toList, (⟨colOf c.col, c.point.toList, c.value⟩ : Verifier.ColumnClaim) ∈
      claims) ∧
    ∃ (st : SumcheckRound.Stmt (Data I) E I.τmax) (v : Vector E I.tableColumns),
      tout = tableOut I st v

variable {εmax : ℝ≥0∞}

/-- What the table sumcheck's rounds and final values give: the evaluations read, the claims
the program makes of them, and the table seam's doom at the protocol's output. -/
def TableSumcheckPost (w : BusWit) (ξ : E) (claims' : List Verifier.ColumnClaim) (h : List Ev) :
    Prop :=
  ∃ ch claim evs, ReadShape (rowsOf layout (w.result layout) ch.reverse) evs ∧
    ch.length = I.τmax ∧
    claims' = (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse
      (rowsOf layout (w.result layout) ch.reverse) evs 0 0 []).2 ∧
    HDoom cands (Seam.table I) (tableOut I (tableStmt I hI input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)) h

theorem sumcheckLead_mono (eqs : List (Option E)) {T T' : ℝ≥0∞} (h : T ≤ T') :
    sumcheckLead eqs T ≤ sumcheckLead eqs T' := by
  cases eqs <;> simp [sumcheckLead, h]

theorem rowsLead_eq_zero {rows : List (Table × ℕ × List Form × E)} (h : rows ≠ []) (T : ℝ≥0∞) :
    rowsLead rows T = 0 := by
  cases rows with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- **The table sumcheck's rounds and final values** (`table_sumcheck`, `bus.rs`),
from doom on the sumcheck's input relation after `ξ`: the plain sumcheck, each round charged
`L₀ · 3 / |E|`, then the evaluations and the final check. The evaluations are read after the last round, so
the last round's group does not carry the follower's lead `T`. -/
noncomputable def tableSumcheckSpec (colOf : I.ColumnId → ℕ) (w : BusWit)
    (fid : TableFid I hI input layout colOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ℝ≥0∞}
    (he : roundError L₀ 3 ≤ εmax) (hT : T ≤ εmax) (ξ : E) :
    Spec (Verifier.tableSumcheckClaims layout.tableLogHeights (w.result layout).forms (cpsOf ξ)
        (fpsOf ξ) (w.result layout).point (dot (fpsOf ξ) (w.result layout).totals))
      (HDoom cands (SumcheckRound.rel (tableFamily I) 0)
        ((busStmt I hI input w, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)))
      (TableSumcheckPost I hI cands input layout w ξ) εmax
      (sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T) T :=
  let s := busStmt I hI input w
  let bus := w.result layout
  let n := layout.tableLogHeights.foldl max 0
  ((wireSumcheckSpec (T := 0) (tableFamily I) cands (tableFamily_consistent I hd)
    (tableFamily_sound I) hfin hcard (by norm_num) (by rwa [add_zero]) (s, ξ) (List.replicate n none) 0 #v[]
    (dot (fpsOf ξ) bus.totals) (by simp [n, fid.rounds]) (fun k hk ↦ by
      have hk' : k < I.τmax := by simpa [n, fid.rounds] using hk
      simp [tableFamily, Sumcheck.familyInv, Sumcheck.domain, Sumcheck.unitWeights, wireDomain,
        hk'])).bind' fun ⟨ch, claim⟩ ↦
    let P := SumcheckPost (tableFamily I) cands (s, ξ) I.τmax #v[] (ch, claim)
    let rows := rowsOf layout bus ch.reverse
    ((tableTermsSpec hT P (fun _ _ hp ↦ ⟨hp.1, hp.2.append _⟩) (cpsOf ξ) (fpsOf ξ) ch.reverse
      rows (rowsOf_width_pos layout bus _) 0 0 []).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl
      (le_of_eq (rowsLead_eq_zero (fid.rows _) T)) le_rfl).bind' fun ⟨final, claims⟩ ↦
    (Spec.require (c := final = claim) (Post := fun _ h ↦ ∃ evs, ReadShape rows evs ∧
        ch.length = I.τmax ∧
        claims = (refTableTerms (cpsOf ξ) (fpsOf ξ) ch.reverse rows evs 0 0 []).2 ∧
        HDoom cands (Seam.table I) (tableOut I (tableStmt I hI input w ξ ch claim)
          (vecOf I.tableColumns evs.flatten)) h)
      (fun _ hp hc ↦ by
        obtain ⟨evs, hs, heq, hlen, W, hW, hR⟩ := hp
        have hl : ch.length = I.τmax := by simpa using hlen
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        simp only at hfst hsnd
        refine ⟨evs, hs, hl, hsnd, W, hW, finalValues_keep I hR _ ?_⟩
        rw [Sumcheck.finalCheck, decide_eq_true_eq]
        show formula I (s, ξ) (vecOf I.τmax ch).reverse (vecOf I.tableColumns evs.flatten) = claim
        rw [← fid.formula ξ ch evs hl hs, ← hfst, hc])).bind' fun _ ↦
    (Spec.ret (Post := TableSumcheckPost I hI cands input layout w ξ) claims).mono
      (fun _ ⟨evs, hs, hl, hc, hD⟩ ↦ ⟨ch, claim, evs, hs, hl, hc, hD⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (sumcheckLead_mono _ zero_le) le_rfl

open Classical in
/-- The grind before `ξ`: for the batch's degree in `ξ`, its `n_constraints + N_TREES` powers less
one (`lib.rs`). -/
def xiGrindBits : ℕ := grindingBits (nCons + nTrees - 1)

/-- **The table sumcheck** (`tablePhase`, `lib.rs`, `bus.rs`) after the bus phase
read `w`: from the bus seam at `w` to the table seam on the wire. `ξ`, after a grind of
`xiGrindBits` bits (`hxi`, the discounted bound), is charged `L₀ · (B + 2) / |E|`, each round
`L₀ · 3 / |E|`. -/
noncomputable def tablePhaseSpec (colOf : I.ColumnId → ℕ) (w : BusWit)
    (fid : TableFid I hI input layout colOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hfin : ∀ W, (cands W).Finite) (hcard : ∀ W, (cands W).ncard ≤ L₀) {T : ℝ≥0∞}
    (he : roundError L₀ 3 ≤ εmax) (hT : T ≤ εmax)
    (hxi : (2 : ℝ≥0∞)⁻¹ ^ xiGrindBits * (xiError I L₀ +
      sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T) ≤ εmax) :
    Spec (tablePhaseClaims layout (w.result layout)) (BusAt I hI cands input layout w)
      (TablePost I cands input colOf) εmax
      (if xiGrindBits = 0 then
        xiError I L₀ + sumcheckLead (List.replicate (layout.tableLogHeights.foldl max 0) none) T
      else 0) T :=
  let s := busStmt I hI input w
  (Spec.grindP (Post := fun _ h ↦ BusAt I hI cands input layout w h) xiGrindBits
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.append _⟩) hxi).bind' fun _ ↦
  (Spec.sampleE (xiError I L₀) (Post := fun ξ h ↦ HDoom cands
      (SumcheckRound.rel (tableFamily I) 0)
      ((s, ξ), (#v[], dot (fpsOf ξ) (w.result layout).totals)) h)
    (fun h₀ hp ↦ by
      obtain ⟨-, -, -, -, W, hW, hR⟩ := hp
      refine le_trans ?_ (xi_escape I (hfin W) (hcard W) s hR)
      gcongr with ξ _
      intro hD
      refine ⟨W, firstWord_append hW _, ?_⟩
      rw [fid.target ξ, tableFamily_rel_zero]
      exact hD)).bind' fun ξ ↦
  (tableSumcheckSpec I hI cands input layout colOf w fid hd hfin hcard he hT ξ).bind'
    fun tableClaims ↦
  (Spec.ret (Post := TablePost I cands input colOf) ((w.result layout).claims ++ tableClaims)).mono
    (fun _ hp ↦ by
      obtain ⟨ch, claim, evs, hs, hl, rfl, W, hW, hR⟩ := hp
      exact ⟨W, _, hW, hR, rfl, fid.claims ξ ch claim evs hl hs, _, _, rfl⟩) (fun _ _ h ↦ h)
      le_rfl le_rfl
    le_rfl

end

end

end LeanVM.Protocol.EndToEnd.Front
