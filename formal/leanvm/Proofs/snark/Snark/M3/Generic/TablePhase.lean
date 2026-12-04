/-
  Snark.M3.Generic.TablePhase

  The generic wire M3's bus phase and table sumcheck specified on the typed M3's relations, with
  the invalid state along a history (`HistoryInvalidState`): the fingerprint challenges, the GKR
  walk, the boundary hook through its specification, the batching challenge, the rounds and the
  final values.
-/

module

public import Snark.M3.Generic.Wire
public import Snark.M3.TableSumcheck
public import Snark.M3.BusSecurity
public import Snark.Gadgets.RbrSpec
public import Snark.Piop.GkrSound

/-!
# The generic wire M3 on the invalid state

The generic bus phase (`wire W lay`) and table sumcheck (`tablePhase W lay`) are the typed M3's bus phase (`Snark.M3.Bus`) and table sumcheck (`Snark.M3.TableSumcheck`) on the wire, with two parts the typed protocol does not have: the grind before the fingerprint challenges and the boundary hook, whose sub-protocols return only what the typed protocol computes from public data. The invalid state is stated along a history (`HistoryInvalidState cands`): the candidate oracles are fixed by the history, stable along it (`CandsStable`) and at most `L₀` (`CandsBounded`), so that a fixed candidate set needs no commitment in the history.

* **The fingerprint challenges** (`abSpec`): `2 ^ slotBits` slot weights and `β`, the typed protocol's challenge `(α, β)`, leaving the commitment's invalid state with probability at most `L₀ · 2^{μ_bus} / |E|` (`abError`).
* **The roots and the walk** (`gkrSpec`): the roots' message is the typed protocol's (`Bus.roots_reflect`), and the walk is the generic GKR walk over three trees (`Snark.Piop.gkrLayersSpec`).
* **The boundary hook** (`HookSpec`): from the invalid state on the GKR's output relation, the hook returns what keeps the bus seam invalid at the boundary values it sends (`HookFid.vals`), and a return of the wire's own kind (`HookFid.Good`).
* **The bus phase** (`busThenSpec`): from the commitment's invalid state to the bus seam at what was read (`BusAt`), then a continuation.
* **The table sumcheck** (`tablePhaseSpec`): `ξ` after its grind (`xi_escape`), the rounds (`sumcheckSpecC` on the typed family), the final values and the check (`finalValues_keep`), to the table seam on the wire (`TablePost`), given the program's identities (`TableFid`: rounds, target, formula and claims are the typed protocol's at what the bus phase read).
-/

namespace Snark.M3.Generic

open Common.Parameters Common.Transcript Iop Snark.Piop Snark.Gadgets Common.Grinding
open Snark.TableSumcheck hiding tableWeights
open CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

@[expose] public section

/-! ## The table sumcheck's relations -/

section TableArk

variable (I : OracleInstance)

/-- The error of the batching challenge over at most `L₀` candidates: `L₀ · (B + 2) / |E|`. -/
noncomputable def xiError (L₀ : ℕ) : ℝ≥0∞ :=
  L₀ * ((((I.B + 3 - 1 : ℕ) : ℝ≥0) / (Nat.card E : ℝ≥0) : ℝ≥0) : ℝ≥0∞)

open Classical in
/-- **The batching challenge leaves** the invalid state on the bus seam with probability at most
`L₀ · (B + 2) / |E|`. -/
theorem xi_escape {L₀ : ℕ} {C : Set (∀ i, TheOracle I i)} (hfin : C.Finite)
    (hcard : C.ncard ≤ L₀) (s : I.Stmt × Snark.BusOut I) (hpre : InvalidState C (Seam.bus I) s) :
    (Fintype.card E : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun ξ ↦ ¬ InvalidState C
      (Sumcheck.relIn (tableSummand I) Sumcheck.unitWeights (side I))
      (start I s ξ (powerBatch (claimed I s) ξ))).card : ℝ≥0∞) ≤ xiError I L₀ :=
  batch_escape_le (claimed I) (start I) (xi_batch I) hfin hcard hpre

/-- The rounds' family. -/
noncomputable abbrev tableFamily :
    SumcheckRound.Family E (TableSumcheck.Data I) (TheOracle I) Unit 3 :=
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

/-- **The final values preserve the invalid state**: values that pass the final check carry the
invalid state on the rounds' last stage to the invalid state on the table seam. -/
theorem finalValues_keep {C : Set (∀ i, TheOracle I i)}
    {s : SumcheckRound.Stmt (TableSumcheck.Data I) E I.τmax}
    (hpre : InvalidState C (SumcheckRound.rel (tableFamily I) I.τmax) s) (v : Vector E I.tableColumns)
    (hc : Sumcheck.finalCheck (tableSummand I) s v = true) :
    InvalidState C (Seam.table I) (tableOut I s v) :=
  proverMove_preserves (chk := Sumcheck.finalCheck (tableSummand I)) (f := tableOut I)
    (Sumcheck.final_reflect_inv (tableSummand I) Sumcheck.unitWeights nodes (inv I) (tableOut I)
      (finalValues_reflect I)) hpre v hc

end TableArk

/-! ## The table sumcheck's final values -/

section TableTerms

variable (V : Vocab)

/-- The per-table loop of the table sumcheck on the evaluations read, one list per table: the
final check's value and the claims. -/
def refTableTerms (constraintPowers formPowers point : List E) :
    List (V.Table × ℕ × List V.Form × E) → List (List E) → ℕ → E → List V.Claim →
      E × List V.Claim
  | [], _, _, final, claims => (final, claims)
  | _ :: _, [], _, final, claims => (final, claims)
  | (table, height, forms, weight) :: rest, evaluations :: evs, cursor, final, claims =>
    let summand := dot ((constraintPowers.drop cursor).take (V.nConstraints table))
      (V.constraints table evaluations)
    let final := final +
      weight * (summand + dot formPowers (forms.map (V.evaluate · (evaluations.getD · 0))))
    let claims := claims ++ evaluations.zipIdx.map fun (value, column) ↦
      V.colClaim table column (point.take height) value
    refTableTerms constraintPowers formPowers point rest evs (cursor + V.nConstraints table) final
      claims

/-- The entry error of the loop: the continuation error with no table, `0` otherwise (it starts
with a read). -/
def rowsEntry : List (V.Table × ℕ × List V.Form × E) → ℝ≥0∞ → ℝ≥0∞
  | [], T => T
  | _ :: _, _ => 0

theorem rowsEntry_le (rows : List (V.Table × ℕ × List V.Form × E)) (T : ℝ≥0∞) :
    rowsEntry V rows T ≤ T := by
  cases rows <;> simp [rowsEntry]

/-- What the loop read: one list per table, of the table's width. -/
def ReadShape (rows : List (V.Table × ℕ × List V.Form × E)) (evs : List (List E)) : Prop :=
  List.Forall₂ (fun r ev ↦ ev.length = V.width r.1) rows evs

variable {εmax : ℝ≥0∞}

/-- **The final values' loop**: it reads one list per table, of the table's width (each positive),
and returns `refTableTerms` of them, keeping `P`. -/
noncomputable def tableTermsSpec {T : ℝ≥0∞} (hT : T ≤ εmax) (P : List Ev → Prop)
    (hP : ∀ h x, P h → P (h ++ [Ev.read x])) (cps fps point : List E) :
    (rows : List (V.Table × ℕ × List V.Form × E)) → (∀ r ∈ rows, 0 < V.width r.1) →
      (cursor : ℕ) → (final : E) → (claims : List V.Claim) →
      Spec (tableTermsClaims V cps fps point rows cursor final claims) P
        (fun r h ↦ ∃ evs, ReadShape V rows evs ∧
          r = refTableTerms V cps fps point rows evs cursor final claims ∧ P h) εmax
        (rowsEntry V rows T) T
  | [], _, cursor, final, claims =>
    (Spec.ret (Post := fun r h ↦ ∃ evs, ReadShape V [] evs ∧
      r = refTableTerms V cps fps point [] evs cursor final claims ∧ P h) (final, claims)).mono
      (fun _ hp ↦ ⟨[], List.Forall₂.nil, rfl, hp⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | (table, height, forms, weight) :: rest, hw, cursor, final, claims =>
    have hw0 : 0 < V.width table := hw _ List.mem_cons_self
    Spec.congr (show (do
        let evaluations ← VerifierProgram.readScalars (V.width table - 1 + 1)
        tableTermsClaims V cps fps point rest (cursor + V.nConstraints table)
          (final + weight * (dot ((cps.drop cursor).take (V.nConstraints table))
            (V.constraints table evaluations) +
            dot fps (forms.map (V.evaluate · (evaluations.getD · 0)))))
          (claims ++ evaluations.zipIdx.map fun (value, column) ↦
            V.colClaim table column (point.take height) value)) =
        tableTermsClaims V cps fps point ((table, height, forms, weight) :: rest) cursor final
          claims by
      rw [Nat.sub_add_cancel hw0]
      rfl)
      ((readNSuccSpec P hP (le_trans (rowsEntry_le V rest T) hT) (V.width table - 1)).bind'
        fun evaluations ↦
        (tableTermsSpec hT (fun h ↦ evaluations.length = V.width table - 1 + 1 ∧ P h)
          (fun _ _ hp ↦ ⟨hp.1, hP _ _ hp.2⟩) cps fps point rest
          (fun r hr ↦ hw r (List.mem_cons_of_mem _ hr)) _ _ _).mono (fun _ hp ↦ hp)
          (fun r h ⟨evs, hs, hr, hl, hp⟩ ↦ ⟨evaluations :: evs,
            List.Forall₂.cons (by dsimp only; rw [hl]; omega) hs, hr, hp⟩) le_rfl le_rfl le_rfl)

end TableTerms

/-! ## A decided postcondition and several challenges in a row -/

section Challenges

variable {εmax : ℝ≥0∞}

/-- **A sub-program whose postcondition is already decided**: if every return satisfies `Post`
(whatever the history), the invalid state holds throughout and no challenge leaves it. The entry
error is the continuation error, capped at `1`. -/
noncomputable def alwaysSpec {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {T : ℝ≥0∞} (hpost : ∀ a h, Post a h) (hT : min 1 T ≤ εmax) :
    Spec p Pre Post εmax (min 1 T) T where
  Invalid _ _ := True
  V _ _ := min 1 T
  le_one _ _ := min_le_left _ _
  start_invalid _ _ := trivial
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
  retInvalid := by intros; exact le_rfl
  post := by intros; exact hpost _ _
  bound := by
    intros
    exact le_trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))) hT

/-- `alwaysSpec` with continuation error `0`. -/
noncomputable def alwaysSpec0 {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} (hpost : ∀ a h, Post a h) : Spec p Pre Post εmax 0 0 :=
  (alwaysSpec (T := 0) hpost (by simp)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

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
theorem SampleOnly.not_isMove {α : Type} {q : VerifierProgram α} (hq : SampleOnly q) :
    ¬ q.IsMove := by
  cases hq <;> simp [VerifierProgram.IsMove]

/-- The fingerprint challenges `(α, β)` as the wire draws them: `n` slot weights, then `β`. -/
def abProg (n : ℕ) : VerifierProgram (List E × E) :=
  (VerifierProgram.sampleChallenges n).bind fun as ↦
    VerifierProgram.sampleChallenge.bind fun b ↦ VerifierProgram.ret (as, b)

/-- The wire's slot weights as the protocol's. -/
def toAlpha {n : ℕ} (as : List E) : Fin n → E := fun i ↦ as.getD i 0

/-- Challenges, then a program of challenges, make a program of challenges. -/
theorem sampleOnly_sampleN_bind {β : Type} :
    ∀ (n : ℕ) (k : List E → VerifierProgram β), (∀ xs, SampleOnly (k xs)) →
      SampleOnly ((VerifierProgram.sampleChallenges n).bind k)
  | 0, k, hk => hk []
  | n + 1, k, hk => .sample fun x ↦ by
    have h := sampleOnly_sampleN_bind n (fun xs ↦ k (x :: xs)) fun xs ↦ hk (x :: xs)
    simpa only [VerifierProgram.ret_bind, VerifierProgram.bind_assoc, VerifierProgram.pure_eq,
      VerifierProgram.bind_eq] using h

theorem sampleOnly_abProg (n : ℕ) : SampleOnly (abProg n) :=
  sampleOnly_sampleN_bind _ _ fun _ ↦ .sample fun _ ↦ .ret _

theorem toAlpha_ofFn {n : ℕ} (v : Fin n → E) : toAlpha (List.ofFn v) = v := by
  funext i
  simp [toAlpha, List.getD_eq_getElem?_getD]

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

/-- The guard that the slot weights are `n`. -/
def abGuard (n : ℕ) (ab : List E × E) : VerifierProgram (List E × E) :=
  if ab.1.length = n then VerifierProgram.ret ab else VerifierProgram.fail

/-- The wire's slot weights are `n`: guarding them changes nothing. -/
theorem abProg_bind_guard (n : ℕ) : (abProg n).bind (abGuard n) = abProg n := by
  unfold abProg
  rw [VerifierProgram.bind_assoc]
  refine sampleN_bind_congr _ _ _ fun as has ↦ ?_
  rw [VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.sampleChallenge.bind ·) (funext fun b ↦ ?_)
  simp [abGuard, has]

end Challenges

/-! ## The fingerprint challenges -/

section Fingerprint

variable (I : OracleInstance) (cands : List Ev → Option (Set (∀ i, TheOracle I i)))
  (input : I.Stmt)

/-- The error of the fingerprint challenges over at most `L₀` candidates:
`L₀ · 2^{μ_bus} / |E|` (Theorem 5.1). -/
noncomputable def abError (L₀ : ℕ) : ℝ≥0∞ := L₀ * (overE (2 ^ I.μBus) : ℝ≥0∞)

variable {εmax : ℝ≥0∞}

open Classical in
/-- **The fingerprint challenges**: one group of `w + 1` challenges, the protocol's one challenge
`(α, β)`, leaving the commitment's invalid state with probability at most
`L₀ · 2^{μ_bus} / |E|`. -/
noncomputable def abSpec (hI : Bus.Conditions I) {n : ℕ} (hw : n = I.w) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) (hlt : abError I L₀ < 1)
    {T : ℝ≥0∞} :
    Spec (abProg n) (HistoryInvalidState cands (Seam.commit I) input)
      (fun ab h ↦ HistoryInvalidState cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h) εmax
      (abError I L₀ + T) T :=
  Spec.ofNoMove (fun _ ha ↦ ((sampleOnly_abProg n).after ha).not_isMove) hlt fun h₀ hp ↦ by
    obtain ⟨C, hC, hR⟩ := hp
    obtain ⟨hfin, hcard⟩ := hb h₀ C hC
    let bad : (Fin I.w → E) × E → Prop := fun ab ↦
      ∃ o ∈ C, (((input, ab), o), ()) ∈ Bus.afterChallenge I
    unfold VerifierProgram.escRet abProg
    subst hw
    refine le_trans (retExp_sampleN_bind_le _ h₀ I.w _
      (fun as ↦ (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, if bad (toAlpha as, b) then 1 else 0)
      (fun as l ↦ ?_) []) ?_
    · show (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ b : E, (if HistoryInvalidState cands (Bus.afterChallenge I)
          (input, (toAlpha as, b)) (h₀ ++ (l ++ [Ev.sample b])) then 0 else 1) ≤ _
      gcongr with b
      by_cases h1 : HistoryInvalidState cands (Bus.afterChallenge I) (input, (toAlpha as, b))
          (h₀ ++ (l ++ [Ev.sample b]))
      · simp [h1]
      · have h2 : bad (toAlpha as, b) := by
          by_contra h2
          exact h1 ⟨C, hs _ _ C hC, fun o ho hin ↦ h2 ⟨o, ho, hin⟩⟩
        simp [h1, h2]
    · simp only [toAlpha_ofFn]
      have hcardT : (Fintype.card ((Fin I.w → E) × E) : ℝ≥0∞) =
          (Fintype.card E : ℝ≥0∞) ^ I.w * Fintype.card E := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring
      calc ((Fintype.card E : ℝ≥0∞) ^ I.w)⁻¹ * ∑ v : Fin I.w → E, (Fintype.card E : ℝ≥0∞)⁻¹ *
            ∑ b : E, (if bad (v, b) then 1 else 0)
          = (Fintype.card ((Fin I.w → E) × E) : ℝ≥0∞)⁻¹ *
              ((Finset.univ.filter fun ab ↦ bad ab).card : ℝ≥0∞) := by
            rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.mul_inv (by simp) (by simp), ← hcardT,
              ← Fintype.sum_prod_type', Finset.sum_boole]
        _ ≤ L₀ * (overE (2 ^ I.μBus) : ℝ≥0∞) :=
            card_exists_le hfin hcard
              (fun o ab ↦ (((input, ab), o), ()) ∈ Bus.afterChallenge I)
              fun o ho ↦ Bus.challenge_card_le hI input o (hR o ho)

/-- **The fingerprint challenges, with the slot weights' count**: `abSpec` with the length of the
weights recorded. -/
noncomputable def abSpecLen (hI : Bus.Conditions I) {n : ℕ} (hw : n = I.w) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) (hlt : abError I L₀ < 1) :
    Spec (abProg n) (HistoryInvalidState cands (Seam.commit I) input)
      (fun ab h ↦ ab.1.length = n ∧
        HistoryInvalidState cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h) εmax
      (abError I L₀ + 0) 0 :=
  let P : List E × E → List Ev → Prop := fun ab h ↦ ab.1.length = n ∧
    HistoryInvalidState cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h
  let G : ∀ ab : List E × E, Spec (abGuard n ab)
      (fun h ↦ HistoryInvalidState cands (Bus.afterChallenge I) (input, (toAlpha ab.1, ab.2)) h) P εmax 0 0 :=
    fun ab ↦ if h : ab.1.length = n then
      Spec.congr (p := VerifierProgram.ret ab) (by simp [abGuard, h])
        ((Spec.ret (Post := P) ab).mono (fun _ hp ↦ ⟨h, hp⟩) (fun _ _ hq ↦ hq) le_rfl le_rfl
          le_rfl)
    else Spec.congr (p := VerifierProgram.fail) (by simp [abGuard, h]) Spec.fail
  Spec.congr (abProg_bind_guard n) ((abSpec I cands input hI hw hs hb hlt (T := 0)).bind' G)

end Fingerprint

/-! ## The roots and the walk -/

section Gkr

variable (I : OracleInstance) (cands : List Ev → Option (Set (∀ i, TheOracle I i)))
  (data : Bus.Data I)

/-- The roots' message preserves the invalid state: from the invalid state after the fingerprint
challenges, a nonzero count root gives the invalid state on the grand product's input relation. -/
theorem roots_keep (hI : Bus.Conditions I) {C : Set (∀ i, TheOracle I i)}
    (hpre : InvalidState C (Bus.afterChallenge I) data) (shared count : E) (hc : count ≠ 0) :
    InvalidState C (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data, ![shared, shared, count]) :=
  proverMove_preserves (chk := fun _ r ↦ decide (r.2 ≠ 0)) (f := fun x r ↦ (x, ![r.1, r.1, r.2]))
    (Bus.roots_reflect hI) hpre (shared, count) (by simpa using hc)

/-- The protocol's roots statement is the wire's GKR state at layer `0`. -/
theorem rootStmt_eq (shared count : E) :
    Gkr.rootStmt 3 (data, ![shared, shared, count]) =
      Snark.Piop.layerStmtOf 3 data 0 ⟨[shared, shared, count], []⟩ := by
  refine Prod.ext rfl (Prod.ext (Vector.ext fun i hi ↦ absurd hi (by omega)) ?_)
  funext t
  fin_cases t <;> rfl

/-- The roots, then the generic walk over three trees. -/
theorem gkrRoots_walk (depth : ℕ) :
    gkrRoots depth = (do
      let shared ← VerifierProgram.readScalar
      let count ← VerifierProgram.readScalar
      let s ← Snark.Piop.gkrLayers 3 depth ⟨[shared, shared, count], []⟩
      return (count, s.point, s.values)) := by
  simp only [gkrRoots, gkrReduction, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  rfl

/-- What the wire's GKR gives: the count root `0`, which the bus phase rejects, or the invalid
state on the argument's output relation at the point and values it returns. -/
def GkrPost (r : E × List E × List E) (h : List Ev) : Prop :=
  r.1 = 0 ∨ (r.2.1.length = I.μBus ∧ r.2.2.length = 3 ∧
    HistoryInvalidState cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
      (Snark.Piop.layerStmtOf 3 data I.μBus ⟨r.2.2, r.2.1⟩) h)

variable {εmax : ℝ≥0∞}

open Classical in
/-- **The roots and the GKR walk** at the depth `μ_bus`: from the invalid state after the
fingerprint challenges to `GkrPost`. Each round's challenge is charged `L₀ · 4 / |E|` at most,
each combiner `L₀ · 2 / |E|`, each combination challenge `L₀ / |E|`. -/
noncomputable def gkrSpec (hI : Bus.Conditions I) {L₀ : ℕ} (hs : CandsStable cands)
    (hb : CandsBounded cands L₀) (hμ : I.μBus ≠ 0) (he : roundError L₀ 4 ≤ εmax)
    (hT : interpEntry L₀ 2 (lambdaError 3 L₀) ≤ εmax) (hlam : lambdaError 3 L₀ + 0 ≤ εmax) :
    Spec (gkrRoots I.μBus) (HistoryInvalidState cands (Bus.afterChallenge I) data)
      (GkrPost I cands data) εmax 0 0 :=
  Spec.congr (gkrRoots_walk I.μBus).symm <|
  (Spec.readE (Post := fun _ h ↦ HistoryInvalidState cands (Bus.afterChallenge I) data h)
    (fun _ _ hp ↦ hp.append hs _) zero_le).bind' fun shared ↦
  (Spec.readE (Post := fun count h ↦ count = 0 ∨ HistoryInvalidState cands
      (Gkr.relIn 3 I.μBus (Bus.leaves I) (Bus.riders I)) (data, ![shared, shared, count]) h)
    (fun _ count hp ↦ by
      by_cases hz : count = 0
      · exact .inl hz
      · obtain ⟨C, hC, hR⟩ := hp
        exact .inr ⟨C, hs _ _ C hC, roots_keep I data hI hR shared count hz⟩)
    hlam).bind' fun count ↦
  if hz : count = 0 then
    ((alwaysSpec0 (Post := fun _ _ ↦ True) (fun _ _ ↦ trivial)).bind'
      fun (s : Snark.Piop.GkrState) ↦
      (Spec.ret (Post := GkrPost I cands data) (count, s.point, s.values)).mono
        (fun _ _ ↦ .inl hz) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ _ ↦ trivial) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  else
    ((Snark.Piop.gkrLayersSpec (τ := 0) (Bus.leaves I) (Bus.riders I) cands data (by decide) hs
      hb he hT ((interpEntry_mono L₀ le_rfl zero_le).trans hT) I.μBus 0 (by simp)
      ⟨[shared, shared, count], []⟩).bind' fun s ↦
    (Spec.ret (Post := GkrPost I cands data) (count, s.point, s.values)).mono
      (fun h hp ↦ by
        unfold Snark.Piop.LayersPre at hp
        simp only [↓reduceIte] at hp
        exact .inr ⟨hp.1, hp.2.1, hp.2.2⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun h₀ hp ↦ by
        obtain ⟨C, hC, hR⟩ := hp.resolve_left hz
        unfold Snark.Piop.LayersPre
        simp only [hμ, ↓reduceIte]
        refine ⟨rfl, rfl, C, hC, fun o ho hin ↦ hR o ho
          ((Gkr.relIn_iff_layerRel_zero 3 I.μBus (Bus.leaves I) (Bus.riders I) _ o).mpr ?_)⟩
        rw [rootStmt_eq I data shared count]
        exact hin) (fun _ _ h ↦ h) le_rfl
      (by simp [Snark.Piop.nextError, hμ, Snark.Piop.lambdaError]) le_rfl

end Gkr

/-! ## The bus phase -/

section Phase

variable {Lay : Type}

/-- What the bus phase reads after the fingerprint challenges: the slot weights and `β`, the
grand product's point and values, and the boundary hook's return. -/
structure BusWit (W : Wire Lay) where
  /-- The slot weights. -/
  alphas : List E
  /-- `β`. -/
  beta : E
  /-- The grand product's point. -/
  point : List E
  /-- The three trees' values there. -/
  values : List E
  /-- The boundary hook's return. -/
  hook : W.HookOut

/-- The bus phase's result on what it read. -/
def BusWit.result {W : Wire Lay} (lay : Lay) (w : BusWit W) : BusOut W :=
  busResult W lay w.alphas w.beta w.point w.values w.hook

/-- The bus phase after the grand product, followed by `k`: the count root's check, the boundary
hook, and `k` of what was read. -/
def busTail {β : Type} (W : Wire Lay) (lay : Lay) (k : BusWit W → VerifierProgram β)
    (alphas : List E) (beta : E) (r : E × List E × List E) : VerifierProgram β :=
  (VerifierProgram.require (r.1 ≠ 0)).bind fun _ ↦
    (W.hook lay alphas r.2.1).bind fun hk ↦ k ⟨alphas, beta, r.2.1, r.2.2, hk⟩

/-- **The bus phase followed by `f`** is the depth's check, the grind, the fingerprint
challenges, the grand product at the push side's depth, and the tail followed by `f` of the
result. -/
theorem wire_bind_eq {β : Type} (W : Wire Lay) (lay : Lay) (f : BusOut W → VerifierProgram β) :
    (wire W lay).bind f =
      (VerifierProgram.require
        ((W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth < 64)).bind fun _ ↦
      (VerifierProgram.grindProofOfWork
        (grindingBits (2 ^ (W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth))).bind
        fun _ ↦
      (abProg (2 ^ W.slotBits)).bind fun ab ↦
      (gkrRoots (W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth).bind fun r ↦
      busTail W lay (fun w ↦ f (w.result lay)) ab.1 ab.2 r := by
  simp only [wire, abProg, busTail, BusWit.result, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **The boundary hook's reading** into an instance: the values its return sends for the
boundary columns, and what a return of the wire's own kind satisfies. -/
structure HookFid (W : Wire Lay) (I : OracleInstance) where
  /-- The boundary columns' values a return sends. -/
  vals : W.HookOut → Vector E I.busClaims
  /-- A good return at a layout, the slot weights and the point. -/
  Good : Lay → List E → List E → W.HookOut → Prop

variable (W : Wire Lay) (I : OracleInstance) (hI : Bus.Conditions I) (F : HookFid W I)
  (cands : List Ev → Option (Set (∀ i, TheOracle I i))) (input : I.Stmt) (lay : Lay)

/-- The grand product's last statement on what the bus phase read. -/
def BusWit.layer (w : BusWit W) : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus :=
  Snark.Piop.layerStmtOf 3 (input, (toAlpha w.alphas, w.beta)) I.μBus ⟨w.values, w.point⟩

/-- **The bus seam on the wire, at what was read**: the shapes, a good hook return, and no
candidate puts the protocol's output on the values sent in the bus seam. -/
def BusAt (w : BusWit W) (h : List Ev) : Prop :=
  w.point.length = I.μBus ∧ w.values.length = 3 ∧ F.Good lay w.alphas w.point w.hook ∧
    HistoryInvalidState cands (Seam.bus I) (input, Bus.busOut hI (w.layer W I input) (F.vals w.hook)) h

/-- **The boundary hook's specification**: from the invalid state on the grand product's output
relation at a point and values of the right shape, the hook returns a good return whose values
keep the bus seam invalid. It starts with a read (entry error `0`), and allows any continuation
error within `εmax`. -/
def HookSpec (εmax : ℝ≥0∞) : Type :=
  ∀ (alphas : List E) (beta : E) (point values : List E) {T : ℝ≥0∞}, T ≤ εmax →
    alphas.length = 2 ^ W.slotBits → point.length = I.μBus → values.length = 3 →
    Spec (W.hook lay alphas point)
      (HistoryInvalidState cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
        (Snark.Piop.layerStmtOf 3 (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩))
      (fun hk h ↦ F.Good lay alphas point hk ∧ HistoryInvalidState cands (Seam.bus I)
        (input, Bus.busOut hI
          (Snark.Piop.layerStmtOf 3 (input, (toAlpha alphas, beta)) I.μBus ⟨values, point⟩)
          (F.vals hk)) h) εmax 0 T

/-- The boundary values preserve the invalid state: from the invalid state on the grand product's
output relation, the values sent give the invalid state on the bus seam at the protocol's
output. -/
theorem values_keep {C : Set (∀ i, TheOracle I i)}
    {ℓ : Gkr.LayerStmt (Bus.Data I) E 3 I.μBus}
    (hpre : InvalidState C (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I)) ℓ)
    (vals : Vector E I.busClaims) : InvalidState C (Seam.bus I) (ℓ.1.1, Bus.busOut hI ℓ vals) :=
  proverMove_preserves (chk := fun _ _ ↦ true) (f := fun ℓ vals ↦ (ℓ.1.1, Bus.busOut hI ℓ vals))
    (Bus.values_reflect hI) hpre vals rfl

variable {εmax : ℝ≥0∞}

open Classical in
/-- **The bus phase's tail, then a continuation**, specified from the GKR's output at what was
read: the count root's check (which rejects the root `0`), the boundary hook (`HookSpec`), then
`k`. -/
noncomputable def busTailSpec {β : Type} {k : BusWit W → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ℝ≥0∞} (hLk : Lk ≤ εmax) (hook : HookSpec W I hI F cands input lay εmax)
    (K : ∀ w : BusWit W, w.alphas.length = 2 ^ W.slotBits →
      Spec (k w) (BusAt W I hI F cands input lay w) Q εmax Lk T)
    (alphas : List E) (halpha : alphas.length = 2 ^ W.slotBits) (beta : E)
    (r : E × List E × List E) :
    Spec (busTail W lay k alphas beta r) (GkrPost I cands (input, (toAlpha alphas, beta)) r) Q
      εmax 0 T :=
  (Spec.require (Post := fun _ h ↦ r.2.1.length = I.μBus ∧ r.2.2.length = 3 ∧
      HistoryInvalidState cands (Gkr.relOut 3 I.μBus (Bus.leaves I) (Bus.riders I))
        (Snark.Piop.layerStmtOf 3 (input, (toAlpha alphas, beta)) I.μBus ⟨r.2.2, r.2.1⟩) h)
    fun _ hp hc ↦ hp.resolve_left hc).bind' fun _ ↦
  if hl : r.2.1.length = I.μBus ∧ r.2.2.length = 3 then
    ((hook alphas beta r.2.1 r.2.2 hLk halpha hl.1 hl.2).bind' fun hk ↦
      (K ⟨alphas, beta, r.2.1, r.2.2, hk⟩ halpha).mono
        (fun _ hp ↦ ⟨hl.1, hl.2, hp.1, hp.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ hp ↦ hp.2.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  else specOfFalse fun _ hp ↦ hl ⟨hp.1, hp.2.1⟩

/-- **The bus phase, then a continuation**: from the commitment's invalid state (no candidate
satisfies `Holds`, `Seam.commit`) to the bus seam at what was read, then `f` of the result,
specified from there by `K`, at the depth `μ_bus` of the push side. The fingerprint challenges are
charged `L₀ · 2^{μ_bus} / |E|`, after the grind of `grindingBits (2 ^ μ_bus)` bits (`hab`, the
discounted bound); every later group of challenges (a sumcheck round's, the descendants'
combination challenges with the next combiner, the hook's) at most `L₀ · 4 / |E|`. -/
noncomputable def busThenSpec {β : Type} {f : BusOut W → VerifierProgram β}
    {Q : β → List Ev → Prop} {Lk T : ℝ≥0∞} (hw : 2 ^ W.slotBits = I.w) (hLk : Lk ≤ εmax)
    (hook : HookSpec W I hI F cands input lay εmax)
    (K : ∀ w : BusWit W, w.alphas.length = 2 ^ W.slotBits →
      Spec (f (w.result lay)) (BusAt W I hI F cands input lay w) Q εmax Lk T)
    {L₀ : ℕ} (hs : CandsStable cands) (hb : CandsBounded cands L₀) (hμ : I.μBus ≠ 0)
    (hdepth : (W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth = I.μBus)
    (hlt : abError I L₀ < 1)
    (hab : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (2 ^ I.μBus) * (abError I L₀ + 0) ≤ εmax)
    (he : roundError L₀ 4 ≤ εmax) (hT : interpEntry L₀ 2 (lambdaError 3 L₀) ≤ εmax)
    (hlam : lambdaError 3 L₀ + 0 ≤ εmax) :
    Spec ((wire W lay).bind f) (HistoryInvalidState cands (Seam.commit I) input) Q εmax
      (if grindingBits (2 ^ I.μBus) = 0 then abError I L₀ + 0 else 0) T :=
  Spec.congr (by rw [wire_bind_eq, hdepth]; rfl) <|
    (Spec.require (c := I.μBus < 64) (Post := fun _ h ↦ HistoryInvalidState cands (Seam.commit I) input h)
      fun _ hp _ ↦ hp).bind' fun _ ↦
    (Spec.grindP (Post := fun _ h ↦ HistoryInvalidState cands (Seam.commit I) input h)
      (grindingBits (2 ^ I.μBus)) (fun _ hp ↦ hp.append hs _) hab).bind' fun _ ↦
    (abSpecLen I cands input hI hw hs hb hlt).bind' fun ab ↦
      if h : ab.1.length = 2 ^ W.slotBits then
        ((gkrSpec I cands (input, (toAlpha ab.1, ab.2)) hI hs hb hμ he hT hlam).bind'
          fun r ↦ busTailSpec W I hI F cands input lay hLk hook K ab.1 h ab.2 r).mono
          (fun _ hp ↦ hp.2) (fun _ _ hq ↦ hq) le_rfl le_rfl le_rfl
      else specOfFalse fun _ hp ↦ h hp.1

end Phase

/-! ## The table sumcheck -/

section Table

variable {Lay : Type} (W : Wire Lay)

/-- The number of constraints of the wire's tables. -/
def nCons : ℕ := (W.tables.map W.V.nConstraints).sum

/-- The constraint powers of `ξ`. -/
def cpsOf (ξ : E) : List E := (powers ξ (nCons W + 3)).take (nCons W)

/-- The form powers of `ξ`. -/
def fpsOf (ξ : E) : List E := (powers ξ (nCons W + 3)).drop (nCons W)

/-- The rows of the final loop at the point `point` (the challenges reversed). -/
def rowsOf (lay : Lay) (bus : BusOut W) (point : List E) :
    List (W.V.Table × ℕ × List W.V.Form × E) :=
  List.zip W.tables (List.zip (W.tableLogHeights lay)
    (List.zip bus.forms (tableWeights (W.tableLogHeights lay) bus.point point)))

/-- The grind before `ξ`: for the batch's degree in `ξ`, its `nCons + 3` powers less one. -/
def xiGrindBits : ℕ := grindingBits (nCons W + 3 - 1)

variable (I : OracleInstance) (hI : Bus.Conditions I) (F : HookFid W I)
  (cands : List Ev → Option (Set (∀ i, TheOracle I i))) (input : I.Stmt) (lay : Lay)

/-- The protocol's statement after the bus phase, on what it read. -/
def busStmt (w : BusWit W) : I.Stmt × Snark.BusOut I :=
  (input, Bus.busOut hI (w.layer W I input) (F.vals w.hook))

/-- The sumcheck's statement after its rounds. -/
def tableStmt (w : BusWit W) (ξ : E) (ch : List E) (claim : E) :
    SumcheckRound.Stmt (TableSumcheck.Data I) E I.τmax :=
  ((busStmt W I hI F input w, ξ), (vecOf I.τmax ch, claim))

/-- **The program's computations are the protocol's**: the identities between the table phase's
target, final check and claims and the protocol's batched claim, formula and output claims, at
what the bus phase read. `claimOf` writes the protocol's claims as the program's. -/
structure TableFid (claimOf : Snark.ColumnClaim I → W.V.Claim) (w : BusWit W) : Prop where
  /-- Every table has a column. -/
  widths : ∀ t ∈ W.tables, 0 < W.V.width t
  /-- The rounds: `max` of the heights is `τ_max`. -/
  rounds : (W.tableLogHeights lay).foldl max 0 = I.τmax
  /-- The target is the protocol's batched claim. -/
  target : ∀ ξ, dot (fpsOf W ξ) (w.result lay).totals =
    powerBatch (claimed I (busStmt W I hI F input w)) ξ
  /-- The final check's value is the protocol's formula. -/
  formula : ∀ ξ (ch : List E) (evs : List (List E)), ch.length = I.τmax →
    ReadShape W.V (rowsOf W lay (w.result lay) ch.reverse) evs →
    (refTableTerms W.V (cpsOf W ξ) (fpsOf W ξ) ch.reverse (rowsOf W lay (w.result lay) ch.reverse)
      evs 0 0 []).1 = TableSumcheck.formula I (busStmt W I hI F input w, ξ)
        (vecOf I.τmax ch).reverse (vecOf I.tableColumns evs.flatten)
  /-- The protocol's output claims are among the program's. -/
  claims : ∀ ξ (ch : List E) (claim : E) (evs : List (List E)), ch.length = I.τmax →
    ReadShape W.V (rowsOf W lay (w.result lay) ch.reverse) evs →
    ∀ c ∈ (tableOut I (tableStmt W I hI F input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)).2.columns.toList,
      claimOf c ∈ (w.result lay).claims ++ (refTableTerms W.V (cpsOf W ξ) (fpsOf W ξ) ch.reverse
          (rowsOf W lay (w.result lay) ch.reverse) evs 0 0 []).2
  /-- Every table has a row of the loop, so the final values are read after the last round. -/
  rows : ∀ pt, rowsOf W lay (w.result lay) pt ≠ []

/-- **The table seam on the wire**: the protocol's output at what was read is invalid, its input
statement is `input`, its claims are among the program's, and it is the table sumcheck's output
(`tableOut`) at some final statement and values. -/
def TablePost (claimOf : Snark.ColumnClaim I → W.V.Claim) (claims : List W.V.Claim)
    (h : List Ev) : Prop :=
  ∃ tout : I.Stmt × TableOut I, HistoryInvalidState cands (Seam.table I) tout h ∧ tout.1 = input ∧
    (∀ c ∈ tout.2.columns.toList, claimOf c ∈ claims) ∧
    ∃ (st : SumcheckRound.Stmt (TableSumcheck.Data I) E I.τmax) (v : Vector E I.tableColumns),
      tout = tableOut I st v

variable {εmax : ℝ≥0∞}

/-- What the table sumcheck's rounds and final values give: the evaluations read, the claims
the program makes of them, and the table seam's invalid state at the protocol's output. -/
def TableSumcheckPost (w : BusWit W) (ξ : E) (claims' : List W.V.Claim) (h : List Ev) : Prop :=
  ∃ ch claim evs, ReadShape W.V (rowsOf W lay (w.result lay) ch.reverse) evs ∧
    ch.length = I.τmax ∧
    claims' = (refTableTerms W.V (cpsOf W ξ) (fpsOf W ξ) ch.reverse
      (rowsOf W lay (w.result lay) ch.reverse) evs 0 0 []).2 ∧
    HistoryInvalidState cands (Seam.table I) (tableOut I (tableStmt W I hI F input w ξ ch claim)
      (vecOf I.tableColumns evs.flatten)) h

theorem sumcheckEntry_mono (eqs : List (Option E)) {T T' : ℝ≥0∞} (h : T ≤ T') :
    sumcheckEntry eqs T ≤ sumcheckEntry eqs T' := by
  cases eqs <;> simp [sumcheckEntry, h]

theorem rowsEntry_eq_zero {rows : List (W.V.Table × ℕ × List W.V.Form × E)} (h : rows ≠ [])
    (T : ℝ≥0∞) : rowsEntry W.V rows T = 0 := by
  cases rows with
  | nil => exact absurd rfl h
  | cons _ _ => rfl

/-- **The table sumcheck's rounds and final values**, from the invalid state on the sumcheck's
input relation after `ξ`: the plain sumcheck, each round charged `L₀ · 3 / |E|`, then the
evaluations and the final check. The evaluations are read after the last round, so the last
round's group does not carry the continuation error `T`. -/
noncomputable def tableSumcheckSpec (claimOf : Snark.ColumnClaim I → W.V.Claim) (w : BusWit W)
    (fid : TableFid W I hI F input lay claimOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) {T : ℝ≥0∞}
    (he : roundError L₀ 3 ≤ εmax) (hT : T ≤ εmax) (ξ : E) :
    Spec (tableSumcheckClaims W (W.tableLogHeights lay) (w.result lay).forms (cpsOf W ξ)
        (fpsOf W ξ) (w.result lay).point (dot (fpsOf W ξ) (w.result lay).totals))
      (HistoryInvalidState cands (SumcheckRound.rel (tableFamily I) 0)
        ((busStmt W I hI F input w, ξ), (#v[], dot (fpsOf W ξ) (w.result lay).totals)))
      (TableSumcheckPost W I hI F cands input lay w ξ) εmax
      (sumcheckEntry (List.replicate ((W.tableLogHeights lay).foldl max 0) none) T) T :=
  let s := busStmt W I hI F input w
  let bus := w.result lay
  let n := (W.tableLogHeights lay).foldl max 0
  ((sumcheckSpecC (T := 0) (tableFamily I) cands (tableFamily_consistent I hd)
    (tableFamily_sound I) hs hb (by norm_num) (by rwa [add_zero]) (s, ξ) (List.replicate n none)
    0 #v[] (dot (fpsOf W ξ) bus.totals) (by simp [n, fid.rounds]) (fun k hk ↦ by
      have hk' : k < I.τmax := by simpa [n, fid.rounds] using hk
      simp [tableFamily, Sumcheck.familyInv, Sumcheck.domain, Sumcheck.unitWeights, wireDomain,
        hk'])).bind' fun ⟨ch, claim⟩ ↦
    let P := SumcheckPostC (tableFamily I) cands (s, ξ) I.τmax #v[] (ch, claim)
    let rows := rowsOf W lay bus ch.reverse
    ((tableTermsSpec W.V hT P (fun _ _ hp ↦ ⟨hp.1, hp.2.append hs _⟩) (cpsOf W ξ) (fpsOf W ξ)
      ch.reverse rows (fun r hr ↦ fid.widths _ (List.of_mem_zip hr).1) 0 0 []).mono
      (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl
      (le_of_eq (rowsEntry_eq_zero W (fid.rows _) T)) le_rfl).bind' fun ⟨final, claims⟩ ↦
    (Spec.require (c := final = claim) (Post := fun _ h ↦ ∃ evs, ReadShape W.V rows evs ∧
        ch.length = I.τmax ∧
        claims = (refTableTerms W.V (cpsOf W ξ) (fpsOf W ξ) ch.reverse rows evs 0 0 []).2 ∧
        HistoryInvalidState cands (Seam.table I) (tableOut I (tableStmt W I hI F input w ξ ch claim)
          (vecOf I.tableColumns evs.flatten)) h)
      (fun _ hp hc ↦ by
        obtain ⟨evs, hsh, heq, hlen, C, hC, hR⟩ := hp
        have hl : ch.length = I.τmax := by simpa using hlen
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        simp only at hfst hsnd
        refine ⟨evs, hsh, hl, hsnd, C, hC, finalValues_keep I hR _ ?_⟩
        rw [Sumcheck.finalCheck, decide_eq_true_eq]
        show TableSumcheck.formula I (s, ξ) (vecOf I.τmax ch).reverse
          (vecOf I.tableColumns evs.flatten) = claim
        rw [← fid.formula ξ ch evs hl hsh, ← hfst, hc])).bind' fun _ ↦
    (Spec.ret (Post := TableSumcheckPost W I hI F cands input lay w ξ) claims).mono
      (fun _ ⟨evs, hsh, hl, hc, hD⟩ ↦ ⟨ch, claim, evs, hsh, hl, hc, hD⟩) (fun _ _ h ↦ h) le_rfl
      le_rfl le_rfl).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (sumcheckEntry_mono _ zero_le)
      le_rfl

/-- **The table sumcheck** after the bus phase read `w`: from the bus seam at `w` to the table
seam on the wire. `ξ`, after a grind of `xiGrindBits` bits (`hxi`, the discounted bound), is
charged `L₀ · (B + 2) / |E|`, each round `L₀ · 3 / |E|`. -/
noncomputable def tablePhaseSpec (claimOf : Snark.ColumnClaim I → W.V.Claim) (w : BusWit W)
    (fid : TableFid W I hI F input lay claimOf w) (hd : I.d ≤ 2) {L₀ : ℕ}
    (hs : CandsStable cands) (hb : CandsBounded cands L₀) {T : ℝ≥0∞}
    (he : roundError L₀ 3 ≤ εmax) (hT : T ≤ εmax)
    (hxi : (2 : ℝ≥0∞)⁻¹ ^ xiGrindBits W * (xiError I L₀ +
      sumcheckEntry (List.replicate ((W.tableLogHeights lay).foldl max 0) none) T) ≤ εmax) :
    Spec (tablePhase W lay (w.result lay)) (BusAt W I hI F cands input lay w)
      (TablePost W I cands input claimOf) εmax
      (if xiGrindBits W = 0 then
        xiError I L₀ + sumcheckEntry (List.replicate ((W.tableLogHeights lay).foldl max 0) none) T
      else 0) T :=
  let s := busStmt W I hI F input w
  Spec.congr (show (do
      VerifierProgram.grindProofOfWork (xiGrindBits W)
      let xi ← VerifierProgram.sampleChallenge
      let tableClaims ← tableSumcheckClaims W (W.tableLogHeights lay) (w.result lay).forms
        (cpsOf W xi) (fpsOf W xi) (w.result lay).point (dot (fpsOf W xi) (w.result lay).totals)
      return (w.result lay).claims ++ tableClaims) = tablePhase W lay (w.result lay) from rfl) <|
  (Spec.grindP (Post := fun _ h ↦ BusAt W I hI F cands input lay w h) (xiGrindBits W)
    (fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.append hs _⟩) hxi).bind' fun _ ↦
  (Spec.sampleE (xiError I L₀) (Post := fun ξ h ↦ HistoryInvalidState cands
      (SumcheckRound.rel (tableFamily I) 0)
      ((s, ξ), (#v[], dot (fpsOf W ξ) (w.result lay).totals)) h)
    (fun h₀ hp ↦ by
      obtain ⟨-, -, -, C, hC, hR⟩ := hp
      obtain ⟨hfin, hcard⟩ := hb h₀ C hC
      refine le_trans ?_ (xi_escape I hfin hcard s hR)
      gcongr with ξ _
      intro hD
      refine ⟨C, hs _ _ C hC, ?_⟩
      rw [fid.target ξ, tableFamily_rel_zero]
      exact hD)).bind' fun ξ ↦
  (tableSumcheckSpec W I hI F cands input lay claimOf w fid hd hs hb he hT ξ).bind'
    fun tableClaims ↦
  (Spec.ret (Post := TablePost W I cands input claimOf)
      ((w.result lay).claims ++ tableClaims)).mono
    (fun _ hp ↦ by
      obtain ⟨ch, claim, evs, hsh, hl, rfl, hD⟩ := hp
      exact ⟨_, hD, rfl, fid.claims ξ ch claim evs hl hsh, _, _, rfl⟩) (fun _ _ h ↦ h)
    le_rfl le_rfl le_rfl

end Table

end
end Snark.M3.Generic
