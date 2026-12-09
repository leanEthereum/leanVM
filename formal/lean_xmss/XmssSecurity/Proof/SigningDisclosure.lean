module

public import XmssSecurity.Proof.VisibleChains
public import XmssSecurity.Proof.InstalledChainGame
import Common.CostCombinators

/-!
# Disclosures by the ROM signer

The signer uses the backing hash oracle for the randomizer search and sibling subtrees.
Only a successful search issues cell reads. The returned state lowers the disclosure
threshold at the requested leaf before the adversary receives its answer.
-/

public section
namespace LeanXmss.ProgrammedChains
open HashSig HashSig.OverPermutation Verification VerifierWitness OracleComp OracleSpec
open Common Common.SufCma DerivationTable

/-- No chain predecessor is disclosed initially. -/
def initialDepths : Depths := fun _ _ ↦ 3

/-- A new opening exposes the suffix starting at its digit, in addition to every
previously exposed suffix. Other leaves retain their thresholds. -/
def disclose (depth : Depths) (k : LeafIndex) (digits : Encoding) : Depths :=
  fun l i ↦ if l = k then min (depth l i) (digits i) else depth l i

theorem disclose_le (depth : Depths) (k : LeafIndex) (digits : Encoding) (l : LeafIndex) (i : ChainIndex) :
    disclose depth k digits l i ≤ depth l i := by
  by_cases h : l = k <;> simp [disclose,h]
  exact min_le_left ..

/-- A position still hidden after a successful request was hidden beforehand.
At the requested leaf it is below the newly signed digit as well. -/
theorem hidden_after_disclose (depth : Depths) (k : LeafIndex) (digits : Encoding) (a : Position) :
    a.2.2.val < (disclose depth k digits a.1 a.2.1).val ↔
      a.2.2.val < (depth a.1 a.2.1).val ∧ (a.1 = k → a.2.2.val < (digits a.2.1).val) := by
  by_cases eq : a.1 = k <;> simp [disclose,eq]
  exact lt_min_iff

/-- Honest hash calls, caller coins and accesses to the concealed cells are distinct
operations. Only blind probes cost one unit. -/
abbrev DisclosureSpec := World + CellAccess Position

@[expose] def disclosureCost : DisclosureSpec.Domain → Nat :=
  Sum.elim (fun _ ↦ 0) probeCost

/-- The backing random oracle receives exactly the input issued by the signer. -/
abbrev backingHash : QueryImpl HashSpec (OracleComp DisclosureSpec) :=
  fun x ↦ liftM (DisclosureSpec.query (.inl (.inr x)))

/-- Interpret cell reads at a fixed table, ignore probe flags, and forward the
entire backing hash and coin interface. -/
def atTable (u : Position → Digest) : QueryImpl DisclosureSpec (OracleComp World) :=
  fun t ↦ match t with
    | .inl t => liftM (World.query t)
    | .inr (.inl a) => pure (u a)
    | .inr (.inr _) => pure ()

/-- At digit three the opening is public. All other digits read exactly the
corresponding predecessor through the disclosure interface. -/
def readOpening (ends : Ends) (k : LeafIndex) (i : ChainIndex) (d : Fin 4) :
    OracleComp DisclosureSpec Digest :=
  if h : d.val < 3 then liftM (DisclosureSpec.query (.inr (.inl (k,i,⟨d.val,h⟩))))
  else pure (ends k i)

theorem readOpening_atTable (u : Position → Digest) (ends : Ends) (k : LeafIndex) (i : ChainIndex)
    (d : Fin 4) : simulateQ (atTable u) (readOpening ends k i d) = pure (opening u ends k i d) := by
  unfold readOpening opening
  split
  · exact simulateQ_spec_query ..
  · exact simulateQ_pure ..

/-- A request returns its response together with the thresholds the caller uses next.
In particular, a failed search consumes its ordinary hash work and leaves the depths alone. -/
def disclosureSign (p : PublicParameter) (ends : Ends) (bases : LeafIndex → Message → Randomizer)
    (r : SigningRequest) (depth : Depths) : OracleComp DisclosureSpec (Option Signature × Depths) := do
  let some (rho,d,path) ← simulateQ backingHash (signingData p ends bases r)
    | return (none,depth)
  let openings ← sequenceFin fun i ↦ readOpening ends r.leafIndex i (d i)
  return (some (SignatureFields.toSignature ⟨r.leafIndex,rho,openings,path⟩),disclose depth r.leafIndex d)

private theorem sequence_pure {α : Type} {n : Nat} (f : Fin n → α) :
    sequenceFin (fun i ↦ pure (f i) : Fin n → OracleComp World α) = pure f := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim (fun i : Fin 0 ↦ i.elim0) f)
  | succ n ih =>
    rw [sequenceFin_succ, pure_bind, ih, pure_bind]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

private theorem ordinary_atTable {α : Type} (u : Position → Digest) (x : OracleComp HashSpec α) :
    simulateQ (atTable u) (simulateQ backingHash x) =
      simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) x := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1

/-- Interpreting explicit disclosures recovers the original signer's full byte reply,
on the same backing oracle and from arbitrary prior disclosure depths. -/
theorem disclosureSign_reply (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (bases : LeafIndex → Message → Randomizer) (r : SigningRequest) (depth : Depths) :
    Prod.fst <$> simulateQ (atTable u) (disclosureSign p ends bases r depth) =
      simulateQ (fun t ↦ hq t : QueryImpl HashSpec (OracleComp World)) (signFromOpenings p u ends bases r) := by
  rw [signFromOpenings_data]
  simp only [disclosureSign, simulateQ_bind, ordinary_atTable, map_bind, simulateQ_map, bind_pure_comp]
  rw [← bind_pure_comp]
  apply bind_congr
  rintro (_ | ⟨rho,d,path⟩)
  · simp
  · simp only [simulateQ_map, simulateQ_sequenceFin, Option.map_some]
    rw [show (fun i ↦ simulateQ (atTable u) (readOpening ends r.leafIndex i (d i))) =
      (fun i ↦ pure (opening u ends r.leafIndex i (d i))) from
        funext fun i ↦ readOpening_atTable .., sequence_pure]
    simp

theorem backingHash_zero {α : Type} (x : OracleComp HashSpec α) :
    QueryCostAtMost (simulateQ backingHash x) disclosureCost 0 :=
  isWeightBound_simulateQ _ (fun _ ↦ 0) _ (fun t ↦ isWeightBound_query (spec := DisclosureSpec) disclosureCost (.inl (.inr t)))
    (QueryCostAtMost.zero_weight x)

private theorem readOpening_zero (ends : Ends) (k : LeafIndex) (i : ChainIndex) (d : Fin 4) :
    QueryCostAtMost (readOpening ends k i d) disclosureCost 0 := by
  unfold readOpening
  split
  · exact isWeightBound_query disclosureCost _
  · exact isWeightBound_pure ..

/-- Honest signing has zero hidden-guess cost for every response path, including
the full retry window and all authentication subtrees. -/
theorem disclosureSign_zero (p : PublicParameter) (ends : Ends) (bases : LeafIndex → Message → Randomizer)
    (r : SigningRequest) (depth : Depths) : QueryCostAtMost (disclosureSign p ends bases r depth) disclosureCost 0 := by
  unfold disclosureSign
  apply (backingHash_zero _).bind (b := 0)
  rintro (_ | ⟨rho,d,path⟩)
  · exact isWeightBound_pure ..
  · have steps := sequenceFin_cost 0 _ fun i ↦ readOpening_zero ends r.leafIndex i (d i)
    rw [Nat.mul_zero] at steps
    exact steps.bind (b := 0) fun _ ↦ isWeightBound_pure ..

/-- A message trial is disjoint from the entire chain address space even for a
chosen message or a previously cached randomizer. -/
theorem decodeProbe_message (p : PublicParameter) (k : LeafIndex) (xs : HashInput) :
    decodeProbe p (thInput p (hashDomainFields (.message k)) xs) = none := by
  cases h : decodeProbe p _ with
  | none => rfl
  | some pair =>
    obtain ⟨a,v⟩ := pair
    exact False.elim (chainInput_ne_other_domain p _ _ _ _ (.message k) xs (by decide : (12 : BitVec 5) ≠ 1)
      ((decodeProbe_eq_some p _ a v).1 h))

end LeanXmss.ProgrammedChains
end
