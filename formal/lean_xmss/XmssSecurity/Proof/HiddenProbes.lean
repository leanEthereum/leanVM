module

public import Common.AdvBudget
public import Common.SufCmaRpm
import Mathlib.Algebra.BigOperators.Fin

/-!
# Probes of concealed chain values

For a uniform table, probes made before the disclosure of a cell can depend on the
other cells. Counting matches in each fiber of the table distribution charges the sum
of the probes, even when their allocation among cells is adaptive.
-/

public section
namespace LeanXmss.VerifierWitness
open HashSig OracleComp OracleSpec
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_counts (xs : List Digest) : ∑ v, xs.count v = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

private theorem fiber_matches (i : ι) (record : (ι → Digest) → List Digest)
    (blind : ∀ t u, (∀ j, j ≠ i → t j = u j) → record t = record u) :
    2^144 * (∑ t, (record t).count (t i)) = ∑ t, (record t).length := by
  classical
  let e := Equiv.funSplitAt i Digest
  let entries (u : {j // j ≠ i} → Digest) := record (e.symm (0, u))
  have same (v : Digest) (u : {j // j ≠ i} → Digest) : record (e.symm (v, u)) = entries u := by
    apply blind
    intro j ne
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, ne]
  have head (v : Digest) (u : {j // j ≠ i} → Digest) : (e.symm (v,u)) i = v := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  rw [← e.symm.sum_comp (fun t ↦ (record t).count (t i)),
    ← e.symm.sum_comp (fun t ↦ (record t).length), Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [same, head]
  rw [Finset.sum_comm (f := fun v u ↦ (entries u).count v), Finset.mul_sum]
  simp_rw [sum_counts]
  simp [Digest, Fintype.card_bitVec, Finset.mul_sum]
  rfl

/-- Across uniform hidden tables, each guessed value contributes one unit
even when the number of probes varies with the caller's previous disclosures. -/
theorem hidden_probe_card_le_total (record : (ι → Digest) → ι → List Digest)
    (blind : ∀ i t u, (∀ j, j ≠ i → t j = u j) → record t i = record u i) :
    2^144 * (Finset.univ.filter (fun t : ι → Digest ↦ ∃ i, t i ∈ record t i)).card ≤
      ∑ t, ∑ i, (record t i).length := by
  classical
  have per (t : ι → Digest) :
      (if ∃ i, t i ∈ record t i then 1 else 0) ≤ ∑ i, (record t i).count (t i) := by
    split
    · rename_i hit
      obtain ⟨i,hi⟩ := hit
      exact (List.count_pos_iff.mpr hi).trans_le (Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((record t j).count (t j))) (Finset.mem_univ i))
    · exact Nat.zero_le _
  rw [Finset.card_filter]
  calc
    _ ≤ 2^144 * (∑ t, ∑ i, (record t i).count (t i)) :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun t _ ↦ per t)
    _ = ∑ t, ∑ i, (record t i).length := by
      rw [Finset.sum_comm, Finset.mul_sum]
      simp_rw [fiber_matches _ _ (blind _)]
      rw [Finset.sum_comm]

/-- Counts with the uniform distribution on tables. The numerator counts tables on
which at least one probe matches a concealed cell. The log for a cell may depend on all
other cells. Repeated probes consume budget, as they do in the hash game. -/
theorem hidden_probe_card_le (record : (ι → Digest) → ι → List Digest)
    (blind : ∀ i t u, (∀ j, j ≠ i → t j = u j) → record t i = record u i)
    (q : Nat) (cost : ∀ t, ∑ i, (record t i).length ≤ q) :
    2^144 * (Finset.univ.filter (fun t : ι → Digest ↦ ∃ i, t i ∈ record t i)).card ≤
      Fintype.card (ι → Digest) * q := by
  exact (hidden_probe_card_le_total record blind).trans
    ((Finset.sum_le_sum fun t _ ↦ cost t).trans_eq (by simp))

/-- A caller may disclose an addressed cell or probe it with a digest. A probe returns
unit, so guessing a still-concealed value supplies no feedback in this experiment. -/
abbrev CellAccess (ι : Type) := (ι →ₒ Digest) + ((ι × Digest) →ₒ Unit)

private def probesBefore {α : Type} (t : ι → Digest) (i : ι) :
    OracleComp (CellAccess ι) α → List Digest
  | .pure _ => []
  | .queryBind (.inl j) k => if j = i then [] else probesBefore t i (k (t j))
  | .queryBind (.inr (j,v)) k =>
    if j = i then v :: probesBefore t i (k ()) else probesBefore t i (k ())

omit [Fintype ι] in
private theorem before_blind {α : Type} (a : OracleComp (CellAccess ι) α)
    (i : ι) (t u : ι → Digest) (agree : ∀ j, j ≠ i → t j = u j) :
    probesBefore t i a = probesBefore u i a := by
  induction a using OracleComp.inductionOn with
  | pure => rfl
  | query_bind addr k ih =>
    cases addr with
    | inl j =>
      change (if j = i then [] else _) = (if j = i then [] else _)
      by_cases eq : j = i
      · simp [eq]
      · simp only [eq, ite_false]
        rw [agree j eq]
        exact ih _
    | inr j =>
      rcases j with ⟨j,v⟩
      change (if j = i then v :: probesBefore t i (k ()) else probesBefore t i (k ())) =
        (if j = i then v :: probesBefore u i (k ()) else probesBefore u i (k ()))
      rw [ih ()]

/-- Only probes consume the direct budget. -/
@[expose] def probeCost : ι ⊕ (ι × Digest) → Nat := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)

private theorem before_budget {α : Type} (a : OracleComp (CellAccess ι) α) (q : Nat)
    (cost : Common.QueryCostAtMost a probeCost q) (t : ι → Digest) :
    ∑ i, (probesBefore t i a).length ≤ q := by
  induction a using OracleComp.inductionOn generalizing q with
  | pure =>
    change (∑ _ : ι, (0 : Nat)) ≤ q
    simp
  | query_bind addr k ih =>
    obtain ⟨fee,tail⟩ := (Common.isWeightBound_query_bind_iff ..).mp cost
    cases addr with
    | inl j =>
      refine (Finset.sum_le_sum (g := fun i ↦ (probesBefore t i (k (t j))).length) ?_).trans
        (ih (t j) _ (tail _))
      intro i _
      change (if j = i then [] else probesBefore t i (k (t j))).length ≤ _
      split <;> simp
    | inr j =>
      rcases j with ⟨j,v⟩
      have eq (i : ι) : (probesBefore t i (OracleComp.queryBind (spec := CellAccess ι) (.inr (j,v)) k)).length =
          (probesBefore t i (k ())).length + (if j = i then 1 else 0) := by
        change (if j = i then v :: probesBefore t i (k ()) else probesBefore t i (k ())).length = _
        split <;> simp
      change (∑ i, (probesBefore t i (OracleComp.queryBind (spec := CellAccess ι) (.inr (j,v)) k)).length) ≤ q
      simp_rw [eq]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h := ih () _ (tail ())
      change _ ≤ q - 1 at h
      change 1 ≤ q at fee
      omega

/-- Some probe matches its cell strictly before that cell's first disclosure. -/
def HiddenContact {α : Type} (a : OracleComp (CellAccess ι) α) (t : ι → Digest) : Prop :=
  ∃ i, t i ∈ probesBefore t i a

/-- Cell commands on the path determined by the sampled table. A probe receives
unit even when its candidate equals the hidden value. -/
@[expose] def cellCommands {α : Type} (t : ι → Digest) :
    OracleComp (CellAccess ι) α → List (ι ⊕ (ι × Digest))
  | .pure _ => []
  | .queryBind (.inl j) k => .inl j :: cellCommands t (k (t j))
  | .queryBind (.inr j) k => .inr j :: cellCommands t (k ())

/-- The proposed values at one cell strictly before its first disclosure. -/
def guessesBefore (i : ι) : List (ι ⊕ (ι × Digest)) → List Digest
  | [] => []
  | .inl j :: qs => if j = i then [] else guessesBefore i qs
  | .inr (j,v) :: qs => if j = i then v :: guessesBefore i qs else guessesBefore i qs

omit [Fintype ι] in
private theorem commands_probes {α : Type} (a : OracleComp (CellAccess ι) α) (t : ι → Digest) (i : ι) :
    guessesBefore i (cellCommands t a) = probesBefore t i a := by
  induction a using OracleComp.inductionOn with
  | pure => rfl
  | query_bind j k ih =>
    rcases j with j | ⟨j,v⟩
    · change (if j = i then [] else guessesBefore i (cellCommands t (k (t j)))) =
        (if j = i then [] else probesBefore t i (k (t j)))
      rw [ih (t j)]
    · change (if j = i then v :: guessesBefore i (cellCommands t (k ())) else guessesBefore i (cellCommands t (k ()))) =
        (if j = i then v :: probesBefore t i (k ()) else probesBefore t i (k ()))
      rw [ih ()]

omit [Fintype ι] in
theorem hiddenContact_iff_commands {α : Type} (a : OracleComp (CellAccess ι) α) (t : ι → Digest) :
    HiddenContact a t ↔ ∃ i, t i ∈ guessesBefore i (cellCommands t a) := by
  simp only [HiddenContact,commands_probes]

omit [Fintype ι] in
/-- A matching probe at the beginning of a run precedes any disclosure of its cell,
regardless of the continuation. -/
theorem hiddenContact_initial {α : Type} (t : ι → Digest) (i : ι)
    (k : Unit → OracleComp (CellAccess ι) α) :
    HiddenContact (.queryBind (.inr (i,t i)) k) t := by
  exact ⟨i, by simp [probesBefore]⟩

/-- A single budget across all cells bounds first contact, including callers that use
earlier disclosures to choose both the next address and its candidate value. -/
theorem pr_hidden_contact_le [SampleableType (ι → Digest)] {α : Type} (a : OracleComp (CellAccess ι) α) (q : Nat)
    (cost : Common.QueryCostAtMost a probeCost q) :
    Pr{let t ← $ᵗ (ι → Digest)}[HiddenContact a t] ≤ (q : ℝ≥0∞) / 2^144 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_of_le_mul
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
  apply (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by finiteness))).2
  have h := hidden_probe_card_le (fun t i ↦ probesBefore t i a) (before_blind a) q
    (before_budget a q cost)
  unfold HiddenContact
  rw [mul_comm, mul_comm (q : ℝ≥0∞)]
  have cast := (Nat.cast_le (α := ℝ≥0∞)).2 h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at cast
  convert cast using 3
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Number of probes made before the first disclosure of their addressed
cell, counted on the realized path. -/
def blindProbeCount (cmds : List (ι ⊕ (ι × Digest))) : Nat :=
  ∑ i, (guessesBefore i cmds).length

/-- Hidden contact costs the expected number of blind probes, including when
the allocation between chain queries and other work depends on earlier replies. -/
theorem pr_hidden_contact_le_expected [SampleableType (ι → Digest)] {α : Type}
    (a : OracleComp (CellAccess ι) α) :
    Pr{let t ← $ᵗ (ι → Digest)}[HiddenContact a t] ≤
      (∑' t, Pr{let v ← $ᵗ (ι → Digest)}[v = t] *
        (blindProbeCount (cellCommands t a) : ℝ≥0∞)) / 2^144 := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, tsum_fintype,
    ← Finset.mul_sum,blindProbeCount,commands_probes,← Nat.cast_sum]
  rw [ENNReal.div_eq_inv_mul, div_eq_mul_inv, mul_assoc]
  apply mul_le_mul_right
  rw [← div_eq_mul_inv]
  apply (ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by finiteness))).2
  have h := hidden_probe_card_le_total (fun t i ↦ probesBefore t i a) (before_blind a)
  rw [Nat.mul_comm] at h
  have cast := (Nat.cast_le (α := ℝ≥0∞)).2 h
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at cast
  convert cast using 3
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,HiddenContact]

/-- Caller coins and auxiliary information independent of the concealed predecessors may
be sampled first. The probability still uses a single budget for all leaves and chains. -/
theorem pr_hidden_contact_le_of_sampled_caller [SampleableType (ι → Digest)] {α : Type} (callers : ProbComp (OracleComp (CellAccess ι) α))
    (q : Nat) (cost : ∀ a ∈ support callers, Common.QueryCostAtMost a probeCost q) :
    Pr{let (a,t) ← callers >>= fun a ↦ (fun t : ι → Digest ↦ (a,t)) <$> ($ᵗ (ι → Digest))}[
      HiddenContact a t] ≤ (q : ℝ≥0∞) / 2^144 := by
  apply prEvent_bind_le_of_forall_le_of_support
  intro a ha
  simpa only [prEvent_map] using pr_hidden_contact_le a q (cost a ha)

end LeanXmss.VerifierWitness
end
