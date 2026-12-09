module

public import XmssSecurity.Proof.ProgrammedChains
public import XmssSecurity.Proof.HiddenProbes

/-!
# Serving disclosed chain suffixes

A physical hash input identifies at most one chain position and candidate predecessor.
A handler that serves only disclosed suffixes agrees with the installed oracle unless
the input contains the exact predecessor of an undisclosed edge.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec

/-- A depth of three means no edge of the chain has been disclosed. -/
abbrev Depths := LeafIndex → ChainIndex → Fin 4

private def encode (p : PublicParameter) (j : Position × Digest) : HashInput :=
  chainInput p j.1.1 j.1.2.1 j.1.2.2 j.2

private theorem encode_inj (p : PublicParameter) : Function.Injective (encode p) := by
  rintro ⟨⟨k,i,s⟩,v⟩ ⟨⟨l,j,t⟩,w⟩ eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := chainInput_inj p eq
  rfl

/-- Decode the address and candidate value without consulting any secret chain data. -/
noncomputable def decodeProbe (p : PublicParameter) (x : HashInput) : Option (Position × Digest) :=
  Function.partialInv (encode p) x

theorem decodeProbe_eq_some (p : PublicParameter) (x : HashInput) (a : Position) (v : Digest) :
    decodeProbe p x = some (a,v) ↔ chainInput p a.1 a.2.1 a.2.2 v = x := by
  exact (encode_inj p).isPartialInv _ _

/-- At each chain, only edges at or above its disclosed depth consult the supplied
chain data. All other reads use the ordinary shared hash oracle. -/
noncomputable def visibleReply (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput) : OracleComp HashSpec HashOutput :=
  match decodeProbe p x with
  | none => oracleHashWithHash x
  | some (a,v) =>
    if (depth a.1 a.2.1).val ≤ a.2.2.val then
      if u a = v then pure (high a ++ opening u ends a.1 a.2.1 a.2.2.succ)
      else oracleHashWithHash x
    else oracleHashWithHash x

/-- The first discrepancy between the two handlers requires an exact guess of a
predecessor strictly below the currently disclosed depth. -/
theorem installed_eq_visible (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput)
    (avoid : ∀ a : Position, a.2.2.val < (depth a.1 a.2.1).val →
      decodeProbe p x ≠ some (a,u a)) :
    installed p u ends high x = visibleReply p u ends high depth x := by
  cases dec : decodeProbe p x with
  | none =>
    rw [visibleReply, dec]
    apply installed_miss
    intro a eq
    have := (decodeProbe_eq_some p x a (u a)).2 eq
    simp [dec] at this
  | some pair =>
    obtain ⟨a,v⟩ := pair
    have addr := (decodeProbe_eq_some p x a v).1 dec
    simp only [visibleReply, dec]
    by_cases same : u a = v
    · subst v
      have exposed : (depth a.1 a.2.1).val ≤ a.2.2.val :=
        Nat.le_of_not_gt (fun h ↦ avoid a h dec)
      simp only [ite_eq_left exposed, ite_true]
      rw [← addr, installed_hit]
      rfl
    · rw [← addr, wrong_predecessor p u ends high _ _ _ _ same]
      simp [same]

/-- Visible replies are determined by the disclosed suffixes, including the next
digest inside a full hash reply. No unrevealed predecessor influences a miss. -/
theorem visibleReply_congr (p : PublicParameter) (u v : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput)
    (agree : ∀ a : Position, (depth a.1 a.2.1).val ≤ a.2.2.val → u a = v a) :
    visibleReply p u ends high depth x = visibleReply p v ends high depth x := by
  unfold visibleReply
  cases dec : decodeProbe p x with
  | none => rfl
  | some pair =>
    obtain ⟨⟨k,i,s⟩,d⟩ := pair
    by_cases exposed : (depth k i).val ≤ s.val
    · simp only [ite_eq_left exposed, agree (k,i,s) exposed]
      have next : opening u ends k i s.succ = opening v ends k i s.succ := by
        unfold opening
        split
        · exact agree _ (Nat.le_trans exposed (Nat.le_succ _))
        · rfl
      rw [next]
    · simp only [ite_eq_right exposed]

/-- Translate a physical hash call to disclosure reads or one blind probe. The returned
hash action serves the full installed answer or asks the backing oracle on a miss.
A hidden guess receives no indication of success. -/
noncomputable def physicalProbe (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (x : HashInput) :
    OracleComp (CellAccess Position) (OracleComp HashSpec HashOutput) :=
  match decodeProbe p x with
  | none => pure (oracleHashWithHash x)
  | some (a,v) =>
    if (depth a.1 a.2.1).val ≤ a.2.2.val then
      .queryBind (.inl a) fun current ↦
        if current = v then
          if h : a.2.2.succ.val < 3 then
            .queryBind (.inl (a.1,a.2.1,⟨_,h⟩)) fun next ↦ pure (pure (BitVec.append (high a) next))
          else pure (pure (high a ++ ends a.1 a.2.1))
        else pure (oracleHashWithHash x)
    else .queryBind (.inr (a,v)) fun _ ↦ pure (oracleHashWithHash x)

/-- Before a chain position is disclosed, a call at its physical address records just
the proposed predecessor and forwards the input to the backing oracle. -/
theorem physicalProbe_hidden (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (a : Position) (v : Digest)
    (hidden : a.2.2.val < (depth a.1 a.2.1).val) :
    let x := chainInput p a.1 a.2.1 a.2.2 v
    physicalProbe p ends high depth x =
      .queryBind (.inr (a,v)) (fun _ ↦ pure (oracleHashWithHash x)) := by
  simp only [physicalProbe, (decodeProbe_eq_some p _ a v).2 rfl, ite_eq_right (Nat.not_le_of_gt hidden)]

/-- The cell experiment reads the table only for disclosures and acknowledges a probe
with unit. Interpreting a translated physical call gives exactly its visible reply. -/
theorem physicalProbe_reply (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput) :
    evalWithAnswerFn (fun t ↦ match t with | .inl a => u a | .inr _ => ())
      (physicalProbe p ends high depth x) = visibleReply p u ends high depth x := by
  unfold physicalProbe visibleReply
  cases dec : decodeProbe p x with
  | none => rfl
  | some pair =>
    obtain ⟨a,v⟩ := pair
    by_cases exposed : (depth a.1 a.2.1).val ≤ a.2.2.val
    · simp only [ite_eq_left exposed]
      change evalWithAnswerFn _ (if u a = v then _ else _) = _
      by_cases same : u a = v
      · simp only [ite_eq_left same, opening]
        split <;> rfl
      · simp only [ite_eq_right same]
        rfl
    · simp only [ite_eq_right exposed]
      rfl

/-- If the cell computation records no hidden contact, it returns exactly the same
hash action as the fully installed oracle, including the physical query on a miss. -/
theorem installed_eq_probe_reply (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (depth : Depths) (x : HashInput)
    (safe : ¬ HiddenContact (physicalProbe p ends high depth x) u) :
    installed p u ends high x =
      evalWithAnswerFn (fun t ↦ match t with | .inl a => u a | .inr _ => ())
        (physicalProbe p ends high depth x) := by
  rw [physicalProbe_reply]
  apply installed_eq_visible
  intro a hidden hit
  obtain rfl := (decodeProbe_eq_some p x a (u a)).1 hit
  apply safe
  rw [physicalProbe_hidden p ends high depth a (u a) hidden]
  exact hiddenContact_initial ..

private theorem cost_step {α : Type} (t : Position ⊕ (Position × Digest))
    (k : (CellAccess Position).Range t → OracleComp (CellAccess Position) α) (n : Nat) :
    Common.QueryCostAtMost (.queryBind t k) probeCost n ↔
      probeCost t ≤ n ∧ ∀ v, Common.QueryCostAtMost (k v) probeCost (n - probeCost t) := by
  exact Common.isWeightBound_query_bind_iff probeCost t k n

/-- Each physical hash input costs at most one guess, for every pattern of replies
to the disclosure operations. -/
theorem physicalProbe_cost (p : PublicParameter) (ends : Ends) (high : Position → BitVec 112)
    (depth : Depths) (x : HashInput) :
    Common.QueryCostAtMost (physicalProbe p ends high depth x) probeCost 1 := by
  unfold physicalProbe
  cases dec : decodeProbe p x with
  | none => apply Common.isWeightBound_pure
  | some pair =>
    obtain ⟨a,v⟩ := pair
    dsimp only
    split
    · apply (cost_step _ _ _).2
      refine ⟨Nat.zero_le _, fun current ↦ ?_⟩
      split
      · split
        · apply (cost_step _ _ _).2
          exact ⟨Nat.zero_le _, fun _ ↦ Common.isWeightBound_pure ..⟩
        · apply Common.isWeightBound_pure
      · apply Common.isWeightBound_pure
    · exact (cost_step _ _ _).2
        ⟨Nat.le_refl _, fun _ ↦ Common.isWeightBound_pure ..⟩

end LeanXmss.ProgrammedChains
end
