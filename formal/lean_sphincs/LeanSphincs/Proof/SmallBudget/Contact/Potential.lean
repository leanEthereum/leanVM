module

public import LeanSphincs.Proof.SmallBudget.Contact.Pairs
public import LeanSphincs.Proof.SmallBudget.Contact.NearWitness
public import LeanSphincs.Proof.SmallBudget.Contact.RevealRate
public import LeanSphincs.Proof.SmallBudget.Linear.Payoff
public import LeanSphincs.Proof.CoverPotential.Game
public import LeanSphincs.Proof.Reduction.NoRepeat

@[expose] public section

/-! Pieces of the FORS contact potential (A4) of the scan signer (`D = digestBits`, 144): the creation
rate (`rateS`), the mass off the identity of the group of a message (`offMass`), the coin risk (`coinRiskF`)
and its mean after a new pair (`coinRiskF_newPair`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA
open leanSphincs.LoopWalk

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

theorem pairE_min_leF (F : (DigestCall → HashOutput) → ℝ≥0∞) :
    pairE (fun a => min 1 (F a)) ≤ min 1 (pairE F) :=
  tsum_min_leF _ F

/-! ### The potential -/

section DefsA4

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The creation rate of the scan signer: `(2 − landing)/2^D` per query. -/
noncomputable def rateS : ℝ≥0∞ := (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((1 - landing) + 1)

/-- The mass off the identity of the group of a message: a mean over the starts of a walk value. -/
noncomputable def offMass (parameter : PublicParameter) (data : PublicData) (s : State) (m : Message) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    gv nextRand landing (stOf parameter data m s) (fun _ => 1) 0 1 digestAttemptLimit

/-- The coin risk: the masses off the identity of the live messages and the creation rate of the budget. -/
noncomputable def coinRiskF (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (budget : ℕ) : ℝ≥0∞ :=
  ((live L Ms).map fun m => offMass K.p data s m).sum + budget * rateS

end DefsA4

section Basic

variable (K : Ctx)

theorem coinRiskF_mono (data : PublicData) (s : State) (Ms : List Message) (L : QueryLog SigningSpec) {k k' : ℕ}
    (h : k ≤ k') : coinRiskF K data s Ms L k ≤ coinRiskF K data s Ms L k' := by
  unfold coinRiskF
  gcongr

end Basic

/-! ### The mass off the identity -/

section OffMass

variable {parameter : PublicParameter} {data : PublicData}

theorem hitMass_le_offMass (s : State) (m : Message) :
    hitMass parameter data s m ≤ offMass parameter data s m := by
  unfold hitMass offMass gv
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun ρ _ => ?_)
  exact walk_mono _ (fun _ => le_rfl) bot_le le_rfl _ _

theorem offMass_untouched (s : State) (m : Message) (h : ∀ ρ, s.cache (blk parameter data m ρ) = none) :
    offMass parameter data s m = 0 := by
  unfold offMass
  rw [gv_fresh landing_le_one _ (fun ρ => by simp [stOf, h ρ])]
  simp

theorem offMass_congr {s s' : State} {m : Message}
    (h : ∀ ρ, s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ)) :
    offMass parameter data s' m = offMass parameter data s m := by
  have hst : stOf parameter data m s' = stOf parameter data m s := by
    funext ρ
    simp only [stOf]
    rw [h ρ]
  unfold offMass
  rw [hst]

theorem offMass_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (m : Message) : offMass parameter data s' m = offMass parameter data s m :=
  offMass_congr fun ρ => h (m, ρ)

theorem offMass_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) {m : Message}
    (hm : m ≠ p.1) :
    offMass parameter data (withPair parameter data s p u) m = offMass parameter data s m := by
  unfold offMass
  rw [stOf_withPair_other s p u hm]

theorem offMass_newPair (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    pairE (fun u => offMass parameter data (withPair parameter data s p u) p.1) ≤
      offMass parameter data s p.1 + rateS := by
  set cinv := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hcinv
  set st := stOf parameter data p.1 s with hstdef
  have hst : st p.2 = .fresh := by
    have h : s.cache (blk parameter data p.1 p.2) = none := hp0
    simp [hstdef, stOf, h]
  set Gh := gv nextRand landing (Function.update st p.2 .hit) (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit with hGh
  set Gm := gv nextRand landing (Function.update st p.2 .miss) (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit with hGm
  have hpt : ∀ u, offMass parameter data (withPair parameter data s p u) p.1 =
      if Landed (blockIndex (u firstCall)) then (fun _ : View => cinv * Gh) (viewOf u)
      else cinv * Gm := by
    intro u
    unfold offMass
    rw [stOf_withPair_self]
    split_ifs <;> rfl
  simp only [hpt]
  rw [pairE_landed (fun _ => cinv * Gh) (cinv * Gm), freshAvg_const _ Finset.univ_nonempty]
  have hc := creation_le (σ := nextRand) (p := landing) landing_le_one st (fun _ => (1 : ℝ≥0∞)) 0 1
    ENNReal.zero_ne_top ENNReal.one_ne_top p.2 hst digestAttemptLimit
    (fun j h0 hj => nextRand_pow_ne p.2 j h0 (lt_trans hj digestAttemptLimit_lt))
  have hupd : Function.update (fun _ : Randomness => (1 : ℝ≥0∞)) p.2 (0 + 1) = fun _ => 1 := by
    funext x
    by_cases hx : x = p.2
    · rw [hx, Function.update_self, zero_add]
    · rw [Function.update_of_ne hx]
  rw [hupd, zero_add, mul_one] at hc
  unfold offMass rateS
  calc landing * (cinv * Gh) + (1 - landing) * (cinv * Gm)
      = cinv * (landing * Gh + (1 - landing) * Gm) := by ring
    _ ≤ cinv * (gv nextRand landing st (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit + (1 - landing) + 1) :=
        mul_le_mul' le_rfl hc
    _ = _ := by ring

theorem offSum_newPair (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (l : List Message) (hl : l.Nodup) :
    pairE (fun u => (l.map fun m => offMass parameter data (withPair parameter data s p u) m).sum) ≤
      (l.map fun m => offMass parameter data s m).sum + rateS := by
  have hsame : ∀ (l' : List Message), p.1 ∉ l' → ∀ u,
      (l'.map fun m => offMass parameter data (withPair parameter data s p u) m).sum =
        (l'.map fun m => offMass parameter data s m).sum := by
    intro l' hnot u
    rw [List.map_congr_left fun m hm => offMass_withPair_other s p u fun h => hnot (h ▸ hm)]
  by_cases hp : p.1 ∈ l
  · have hperm : l.Perm (p.1 :: l.erase p.1) := List.perm_cons_erase hp
    have hnot : p.1 ∉ l.erase p.1 := fun h => ((List.Nodup.mem_erase_iff hl).1 h).1 rfl
    have hpt : ∀ u, (l.map fun m => offMass parameter data (withPair parameter data s p u) m).sum =
        offMass parameter data (withPair parameter data s p u) p.1 +
          ((l.erase p.1).map fun m => offMass parameter data s m).sum := by
      intro u
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons, hsame _ hnot u]
    simp only [hpt]
    rw [pairE_add, pairE_const, (hperm.map _).sum_eq, List.map_cons, List.sum_cons, add_right_comm]
    exact add_le_add (offMass_newPair s p hp0) le_rfl
  · simp only [hsame l hp, pairE_const]
    exact le_self_add

theorem offSum_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) (L : QueryLog SigningSpec)
    (m : Message) :
    ((live L (addMsg Ms m)).map fun m' => offMass parameter data s m').sum =
      ((live L Ms).map fun m' => offMass parameter data s m').sum := by
  unfold addMsg
  split_ifs with hm
  · rfl
  · have hun : ∀ ρ, s.cache (blk parameter data m ρ) = none := by
      intro ρ
      by_contra h
      exact hm (hM.mem m ρ h)
    unfold live
    rw [List.filter_cons]
    split_ifs
    · rw [List.map_cons, List.sum_cons, offMass_untouched s m hun, zero_add]
    · rfl

end OffMass

/-! ### A new pair -/

section NewPair

variable (K : Ctx) (data : PublicData) (wbar : ℝ≥0∞) (κ : ℕ → ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

theorem coinRiskF_newPair {s : State} {Ms : List Message} (hM : MInv K.p data s Ms) (L : QueryLog SigningSpec)
    (p : Pair) (hp0 : s.cache (pblk K.p data p firstCall) = none) (y : ℕ) :
    pairE (fun u => coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y) ≤
      coinRiskF K data s Ms L (y + 1) := by
  unfold coinRiskF
  rw [pairE_add, pairE_const, ← offSum_addMsg hM L p.1]
  have h := offSum_newPair (parameter := K.p) (data := data) s p hp0 (live L (addMsg Ms p.1))
    (live_nodup L (addMsg_nodup hM.nodup _))
  calc _ ≤ ((live L (addMsg Ms p.1)).map fun m => offMass K.p data s m).sum + rateS + (y : ℝ≥0∞) * rateS :=
        add_le_add h le_rfl
    _ = _ := by push_cast; ring

end NewPair

end leanSphincs.Security.ForsPotential
