module

public import LeanVM.Facts.KeccakWords
public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.SplitIfs
import Mathlib.Logic.Basic

/-!
# A `KECCAK` step, as what it reads
-/

namespace LeanVM.Semantics

open LeanVM.Parameters

@[expose] public section

private theorem readCellsFold_eq_some_iff {n : ℕ} (read : K → Option E) (fp : K) (offset : Fin n → K)
    (l : List (Fin n)) (f : Fin n → E) :
    l.foldr (fun (c : Fin n) (acc : Option (Fin n → E)) ↦ do
        let v ← read (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0) = some f ↔
      (∀ c ∈ l, read (fp * offset c) = some (f c)) ∧ ∀ c ∉ l, f c = 0 := by
  induction l generalizing f with
  | nil =>
    simp only [List.foldr_nil, Option.some.injEq, List.not_mem_nil, false_imp_iff, implies_true,
      not_false_eq_true, forall_const, true_and]
    exact ⟨fun h c ↦ by rw [← h], fun h ↦ funext fun c ↦ (h c).symm⟩
  | cons c l ih =>
    simp only [List.foldr_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, List.mem_cons, forall_eq_or_imp, not_or, and_imp]
    constructor
    · rintro ⟨v, hv, rest, hrest, rfl⟩
      obtain ⟨hl, hz⟩ := (ih rest).mp hrest
      refine ⟨⟨by simpa using hv, fun c' hc' ↦ ?_⟩, fun c' hne hc' ↦ ?_⟩
      · by_cases h : c' = c
        · subst h; simpa using hv
        · simpa [h] using hl c' hc'
      · simp [hne, hz c' hc']
    · rintro ⟨⟨hc, hl⟩, hz⟩
      refine ⟨f c, hc, fun c' ↦ if c' ∈ l then f c' else 0, (ih _).mpr ⟨fun c' hc' ↦ ?_,
        fun c' hc' ↦ by simp [hc']⟩, funext fun c' ↦ ?_⟩
      · simpa [hc'] using hl c' hc'
      · by_cases h : c' = c
        · subst h; simp
        · by_cases hm : c' ∈ l
          · simp [h, hm]
          · simp [h, hm, hz c' h hm]

/-- **What a `KECCAK` that executes reads**: thirteen words that form an input in its input layout, and the
words its output layout writes of Keccak-f[1600] of it. -/
theorem executeWith_keccak_iff {read : K → Option E} {r r' : Registers K} {om : Vector K 9} {o9 oout : K}
    {f : KeccakFlags} :
    executeWith read r (.keccak om o9 oout f) = some r' ↔
      ∃ cells input, (∀ c, read (r.fp * keccakInputCellOffset om o9 c) = some (cells c)) ∧
        keccakInput f.input cells = some input ∧
        (∀ k < f.output.words, read (r.fp * (g ^ k * oout)) =
          some ((keccakWritten f.output (keccakF1600 input)).getD k 0)) ∧ r' = r.next := by
  have hg : ∀ {p : Prop} [Decidable p] {u : Unit}, (guard p : Option Unit) = some u ↔ p := by
    intro p _ u
    unfold guard
    split_ifs with h <;> simp [h]
  have hc : ∀ cells, readCells read r.fp (keccakInputCellOffset om o9) = some cells ↔
      ∀ c, read (r.fp * keccakInputCellOffset om o9 c) = some (cells c) := fun cells ↦
    (readCellsFold_eq_some_iff read r.fp _ _ cells).trans (by simp)
  simp only [executeWith_keccak, Option.bind_eq_bind, Option.bind_eq_some_iff, hc, hg, Option.pure_def,
    Option.some.injEq, exists_const, length_keccakWritten]
  refine exists_congr fun cells ↦ ?_
  rw [← exists_and_left]
  refine exists_congr fun input ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ eq_comm
  exact ⟨fun h k hk ↦ h ⟨k, hk.trans_le f.output.words_le⟩ hk, fun h k hk ↦ h k hk⟩

end

end LeanVM.Semantics
