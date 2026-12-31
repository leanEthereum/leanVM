/-
  LeanVM.Protocol.ToArkLib.GrandProductSecurity

  Round-by-round soundness of the parts of a grand-product step: a combiner, a sumcheck round or
  a combination challenge turns a false claim into a true one at few values.
  Candidate for ArkLib.
-/

module

public import LeanVM.Protocol.ToArkLib.GrandProduct
public import LeanVM.Protocol.ToCompPoly.Restriction

/-!
# Round-by-round soundness of a grand-product step

The parts of a step of the grand-product argument, on the typed framework, with the witness
`Unit` throughout (round-by-round soundness of the language `Gkr.relIn`: nothing is extracted),
and the facts the verifier program's doom on the bus uses (`EndToEnd.Front.BusGkr`):

* the combiner (`lambdaSecurity`): batching by powers (`Typed.batchSecurity`): a statement
  outside the layer relation combines into the family's first claim at `nside − 1` combiners at
  most, since two different value vectors combine to the same scalar at the roots of a
  polynomial of degree `nside − 1`;
* the sumcheck rounds: the layer's family, whose honest polynomials are consistent
  (`family_honest`) and whose invariant, the side condition, no challenge restores
  (`family_sound`);
* the descendants (`childrenSecurity`): their check is sound at error zero
  (`combineCheck_sound`): values that pass it and are the honest ones make the final claim the
  summand at the point;
* the combination challenges: a wrong value vector agrees with the honest one on one more
  coordinate at one challenge at most (`card_interpNext_le`), by
  `card_filter_restrictedZero_update_le` on the difference of the two tables (`agreeRel`); the
  interpolated statement is in the next layer's relation exactly when the statement before it is
  in the relation after all the challenges (`interpDone_mem_layerRel_iff`).

The side condition does not depend on a challenge: a statement that fails it stays outside every
relation, at no cost to any challenge.
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval OracleComp OracleSpec
open scoped NNReal ENNReal

@[expose] public section

namespace Gkr

variable {F : Type}

/-- The first `i` combination challenges as a partial point of the descendants' `ρ`
coordinates. -/
abbrev combPartial {i : ℕ} (u : Vector F i) : Partial F := Partial.ofVector 0 u

variable [Field F] [BEq F] [LawfulBEq F] [DecidableEq F] [SampleableType F]
  {X : Type} {ι : Type} {O : ι → Type} [∀ i, OracleInterface (O i)]
  (nside μ : ℕ) (leaves : X → (∀ i, O i) → Fin nside → CMlPolynomialEval F μ)
  (side : X → (∀ i, O i) → Prop)

section Layer

variable (ρ m : ℕ)

omit [DecidableEq F] [SampleableType F] [∀ i, OracleInterface (O i)] in
/-- The layer's family is sound: its invariant, the side condition, does not depend on the
challenge, so a challenge restores it at no value. -/
theorem family_sound [Finite F] : (family nside μ leaves side ρ m).Sound m :=
  fun ctx j c _ hinv ↦ by
    have : IsEmpty {x // (family nside μ leaves side ρ m).inv ctx (j + 1) (c.push x)} :=
      ⟨fun x ↦ hinv x.2⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-! ## The combiner -/

variable {S : Type} (inp : S → LayerStmt X F nside m)

omit [DecidableEq F] [SampleableType F] [∀ i, OracleInterface (O i)] in
/-- After the combiner, the family's first relation is the side condition and the combined claim
being the combination, by the same powers, of the trees' levels at the layer's point. -/
private theorem mem_rel_lambdaNext (hm : m + ρ ≤ μ) (s : LayerStmt X F nside m) (o : ∀ i, O i)
    (l : F) :
    ((lambdaNext nside m s l, o), ()) ∈ SumcheckRound.rel (family nside μ leaves side ρ m) 0 ↔
      side s.1 o ∧ powerBatch s.2.2 l =
        powerBatch (fun t ↦ evalMle (layerTable (leaves s.1 o t) m) s.2.1) l := by
  change side s.1 o ∧ (lambdaNext nside m s l).2.2 =
    partialSum (summand nside μ leaves ρ m (((s, l), o), ())) s.2.1 0 #v[] ↔ _
  rw [partialSum_summand_zero nside μ leaves ρ m hm s o l]
  exact Iff.rfl

omit [DecidableEq F] [SampleableType F] [∀ i, OracleInterface (O i)] in
/-- The combiner's batching hypothesis: a statement outside the relation has the levels' values
as true values, fixed before the combiner, which a combiner landing in the family's first relation
makes the combined claim's, and which differ from the claimed values. -/
theorem lambda_batch (hm : m + ρ ≤ μ) {relS : Set ((S × ∀ i, O i) × Unit)}
    (hinp : ∀ s o, ((s, o), ()) ∈ relS ↔ ((inp s, o), ()) ∈ layerRel nside μ leaves side m)
    (s : S) (o : ∀ i, O i) :
    ∃ a : Fin nside → F, ∀ w ρ', ((s, o), w) ∉ relS →
      (((((inp s, ρ'), (#v[], powerBatch (inp s).2.2 ρ')) :
          SumcheckRound.Stmt (LayerX X F nside m) F 0), o), w) ∈
        SumcheckRound.rel (family nside μ leaves side ρ m) 0 →
        a ≠ (inp s).2.2 ∧ powerBatch (inp s).2.2 ρ' = powerBatch a ρ' :=
  ⟨fun t ↦ evalMle (layerTable (leaves (inp s).1 o t) m) (inp s).2.1, fun w l hs hl ↦ by
    cases w
    obtain ⟨hz, hval⟩ := (mem_rel_lambdaNext nside μ leaves side ρ m hm (inp s) o l).mp hl
    exact ⟨fun he ↦ hs ((hinp s o).mpr ⟨hz, fun t ↦ congrFun he t⟩), hval⟩⟩

/-- The typed security half of the combiner at `(nside − 1) / |F|`. -/
def lambdaSecurity (hm : m + ρ ≤ μ) {relS : Set ((S × ∀ i, O i) × Unit)}
    (hinp : ∀ s o, ((s, o), ()) ∈ relS ↔ ((inp s, o), ()) ∈ layerRel nside μ leaves side m) :
    Typed.Security (lambdaStep nside m inp) relS
      (SumcheckRound.rel (family nside μ leaves side ρ m) 0)
      (Typed.drawErrors F (((nside - 1 : ℕ) : ℝ≥0) / (Nat.card F : ℝ≥0))) :=
  Typed.batchSecurity (lambda_batch nside μ leaves side ρ m inp hm hinp)

/-! ## The descendants -/

/-- After the descendants' message with `i` combination challenges drawn: the side condition
holds, and each tree's values agree with the honest ones on the challenges drawn so far. At
`i = 0` it is `childRel 0`: agreement on no challenge is equality. -/
def agreeRel (i : ℕ) : Set ((InterpStmt X F nside m ρ i × ∀ j, O j) × Unit) :=
  {p | side p.1.1.1.1 p.1.2 ∧
    ∀ t, RestrictedZero
      (diffTable (p.1.1.1.2.2 t) (children nside μ leaves ρ m p.1.1.1.1 p.1.2 p.1.1.1.2.1 t))
      (combPartial p.1.1.2)}

omit [SampleableType F] [∀ i, OracleInterface (O i)] in
/-- The descendants' check is sound: values that pass it and are the honest ones make the final
claim the summand at the point. -/
private theorem combineCheck_sound (s : SumcheckRound.Stmt (LayerX X F nside m) F m)
    (o : ∀ i, O i) (ch : Fin nside → CMlPolynomialEval F ρ)
    (hc : combineCheck nside ρ m s ch = true)
    (hout : ((childNext nside ρ m s ch, o), ()) ∈ agreeRel nside μ leaves side ρ m 0) :
    ((s, o), ()) ∈ SumcheckRound.rel (family nside μ leaves side ρ m) m := by
  obtain ⟨hz, hch⟩ := hout
  refine ⟨hz, ?_⟩
  have hch' : ∀ t, ch t = children nside μ leaves ρ m s.1.1.1 o s.2.1 t := fun t ↦ by
    have := hch t
    simp only [combPartial, Partial.ofVector_zero] at this
    exact (diffTable_restrictedZero_empty_iff _ _).mp this
  change s.2.2 = partialSum (summand nside μ leaves ρ m ((s.1, o), ())) s.1.1.2.1 m s.2.1
  rw [partialSum_self]
  rw [combineCheck, decide_eq_true_eq] at hc
  rw [hc, powerBatch]
  unfold summand
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp [hch', children, below]

/-- The typed security half of the descendants' message: no challenge. -/
def childrenSecurity :
    Typed.Security (sendChildren nside μ leaves ρ m)
      (SumcheckRound.rel (family nside μ leaves side ρ m) m)
      (agreeRel nside μ leaves side ρ m 0) (Typed.sayErrors _) :=
  Typed.sendCheckedSecurity fun s o w ch hc hout ↦ by
    cases w
    exact combineCheck_sound nside μ leaves side ρ m s o ch hc hout

/-! ## The combination challenges -/

omit [BEq F] [LawfulBEq F] [DecidableEq F] [SampleableType F] [∀ i, OracleInterface (O i)] in
/-- A statement outside the relation after `i` combination challenges is inside it after one
more at one challenge at most: some tree's agreement was broken, and is restored at one value at
most, or the side condition fails, at every value. -/
theorem card_interpNext_le [Finite F] {i : ℕ} (s : InterpStmt X F nside m ρ i) (o : ∀ j, O j)
    (hs : ((s, o), ()) ∉ agreeRel nside μ leaves side ρ m i) :
    Nat.card {c // ((interpNext nside ρ m s c, o), ()) ∈
      agreeRel nside μ leaves side ρ m (i + 1)} ≤ 1 := by
  have := Fintype.ofFinite F
  classical
  rw [natCard_subtype_eq_card_filter]
  by_cases hz : side s.1.1 o
  · have hne : ∃ t, ¬ RestrictedZero
        (diffTable (s.1.2.2 t) (children nside μ leaves ρ m s.1.1 o s.1.2.1 t))
        (combPartial s.2) := by
      by_contra h
      exact hs ⟨hz, fun t ↦ by_contra fun ht ↦ h ⟨t, ht⟩⟩
    obtain ⟨t, ht⟩ := hne
    refine (Finset.card_le_card fun c hc ↦ ?_).trans
      (card_filter_restrictedZero_update_le _ (combPartial s.2) i ht)
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have := hc.2.2 t
    simp only [show (interpNext nside ρ m s c).2 = s.2.push c from rfl, combPartial,
      Partial.ofVector_push, Nat.zero_add] at this
    exact this
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ hc ↦ hz hc.1)]
    exact zero_le_one

omit [BEq F] [LawfulBEq F] [DecidableEq F] [SampleableType F] [∀ i, OracleInterface (O i)] in
/-- The interpolated statement is in the next layer's relation exactly when the statement before
it is in the relation after all `ρ` combination challenges. -/
theorem interpDone_mem_layerRel_iff (s : InterpStmt X F nside m ρ ρ) (o : ∀ i, O i) :
    ((interpDone nside ρ m s, o), ()) ∈ layerRel nside μ leaves side (m + ρ) ↔
      ((s, o), ()) ∈ agreeRel nside μ leaves side ρ m ρ := by
  show (side s.1.1 o ∧ ∀ t, evalMle (layerTable (leaves s.1.1 o t) (m + ρ))
      (Vector.cast (Nat.add_comm ρ m) (s.2 ++ s.1.2.1)) = evalMle (s.1.2.2 t) s.2) ↔
    (side s.1.1 o ∧ ∀ t, RestrictedZero
      (diffTable (s.1.2.2 t) (children nside μ leaves ρ m s.1.1 o s.1.2.1 t)) (combPartial s.2))
  refine and_congr Iff.rfl (forall_congr' fun t ↦ ?_)
  rw [restrictedZero_of_all _ (combPartial s.2) s.2
      (fun k hk ↦ by simp [combPartial, Partial.ofVector, hk]), evalMle_diffTable,
    sub_eq_zero, evalMle_cast_append, eq_comm]
  exact Iff.rfl

end Layer

end Gkr

end
end LeanVM.Protocol
