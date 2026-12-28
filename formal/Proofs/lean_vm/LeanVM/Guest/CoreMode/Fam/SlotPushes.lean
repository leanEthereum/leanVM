/-
  LeanVM.Guest.CoreMode.Fam.SlotPushes

  An honest run's pushes are of whole slots (`EndExec.SlotPop`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.SlotPops
public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Main.Plan
import LeanVM.Core.Value.Bits

namespace LeanVM.Guest.EndExec

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Parameters LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Coverage (coveragePlan planSlots)
open LeanVM.Guest.B1.Main (xPlan sPlan pPlan coverage_eq plan_lt slotsOf)
open LeanVM.Guest.CoreMode (slotStride)

public section

/-- The streams of slots' offsets and gaps. -/
private abbrev slotNames : List String := ["child_claim_gap", "child_claim_index"]

private theorem slotPop_of_name {p : Pop} (h : p.1 ∉ slotNames) : SlotPop p := fun hp ↦
  absurd (by simpa [slotNames] using hp) h

private theorem count_slot (k : ℕ) : Hints.count (Prover.slotCells * k) = gen ^ (slotStride * k) := by
  rw [Hints.count, gpow]; rfl

private theorem slotGaps_le {N : ℕ} : ∀ (os : List ℕ) (a : ℕ), (∀ o ∈ os, o < N) → ∀ d ∈ Prover.slotGaps a os, d < N
  | [], _, _, d, hd => by simp [Prover.slotGaps] at hd
  | o :: os, a, h, d, hd => by
    rw [Prover.slotGaps] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · have := h o List.mem_cons_self; omega
    · exact slotGaps_le os (o + 1) (fun o' ho ↦ h o' (List.mem_cons_of_mem _ ho)) d hd

/-- **A child's slots pushed are whole slots.** -/
theorem childSlotPushes_slotPop {os : List ℕ} (h : ∀ o ∈ os, o < 2 ^ 32) :
    ∀ p ∈ Hints.childSlotPushes os, SlotPop p := by
  intro p hp
  unfold Hints.childSlotPushes at hp
  split at hp
  · simp at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact slotPop_of_name (by simp)
  split at hp
  all_goals
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    intro _ x hx
    rw [List.mem_singleton.mp hx]
  · exact ⟨d, slotGaps_le os 0 h d hd, count_slot d⟩
  · exact ⟨d, h d hd, count_slot d⟩

private theorem listPushes_name {n : String} {es : List Hints.Entry} (hn : n ∉ slotNames) :
    ∀ p ∈ Hints.listPushes n es, SlotPop p := by
  intro p hp
  unfold Hints.listPushes at hp
  rcases List.mem_append.mp hp with hp | hp
  · split at hp
    · simp at hp
    · rw [List.mem_singleton.mp hp]; exact slotPop_of_name (by simp)
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
    exact slotPop_of_name hn

private theorem xmssHints_name {pk : LeanXmss.PublicKey} {m : HashSig.Message} {σ : LeanXmss.Signature} :
    ∀ p ∈ Hints.xmssHints pk m σ, SlotPop p := by
  intro p hp
  refine slotPop_of_name ?_
  simp only [Hints.xmssHints, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem sphincsHints_name {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} :
    ∀ p ∈ Hints.sphincsHints pk m σ, SlotPop p := by
  intro p hp
  refine slotPop_of_name ?_
  simp only [Hints.sphincsHints, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨_, -, rfl | rfl | rfl⟩) |
    ⟨_, -, rfl | rfl | rfl | rfl | rfl⟩) | rfl) <;> simp

private theorem merkleHints_name : ∀ (zeros : ℕ) (phases : List (List Opening)),
    ∀ p ∈ Hints.merkleHints zeros phases, SlotPop p
  | zeros, ph :: phs, p, hp => by
    rw [Hints.merkleHints] at hp
    rcases List.mem_append.mp hp with hp | hp
    · refine slotPop_of_name ?_
      simp only [Hints.levelHints, Hints.levelHintsAt, Hints.queryPushes, Hints.capPushes, List.mem_append,
        List.mem_flatMap, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with ⟨_, _, (rfl | rfl) | ⟨_, _, rfl⟩⟩ | rfl | rfl <;> simp
    · exact merkleHints_name 0 phs p hp
  | _, [], p, hp => by simp [Hints.merkleHints] at hp

private theorem childHints_name {bytecode : List K} {iv : Digest256} {c : Child} :
    ∀ p ∈ Hints.childHints bytecode iv c, SlotPop p := by
  intro p hp
  unfold Hints.childHints at hp
  split at hp
  · dsimp only at hp
    rcases List.mem_append.mp hp with hp | hp
    · refine slotPop_of_name ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    · exact merkleHints_name _ _ p hp
  · simp at hp

private theorem daHints_name {c : DaClaim} {w : Da.MatrixWitness} : ∀ p ∈ Hints.daHints c w, SlotPop p := by
  intro p hp
  refine slotPop_of_name ?_
  unfold Hints.daHints at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  rcases List.mem_cons.mp hp with rfl | hp
  · simp
  obtain ⟨j, -, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨row, -, rfl⟩ := List.mem_map.mp hp
  simp

private theorem leanPcsQueryPushes_name {walked : ℕ} {positions : List ℕ} {place : ℕ} {q : LeanPcs.Opening × ℕ} :
    ∀ p ∈ Hints.leanPcsQueryPushes walked positions place q, SlotPop p := by
  intro p hp
  refine slotPop_of_name ?_
  unfold Hints.leanPcsQueryPushes at hp
  dsimp only at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    · split at hp
      · rw [List.mem_singleton.mp hp]; simp
      · simp at hp
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
    simp

private theorem leanPcsLevelHints_name {openings : List LeanPcs.Opening} :
    ∀ p ∈ Hints.leanPcsLevelHints openings, SlotPop p := by
  intro p hp
  unfold Hints.leanPcsLevelHints at hp
  dsimp only at hp
  rcases List.mem_append.mp hp with hp | hp
  · refine slotPop_of_name ?_
    simp only [Hints.leanPcsCapPushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  · obtain ⟨_, -, hp⟩ := List.mem_flatMap.mp hp
    exact leanPcsQueryPushes_name p hp

private theorem leanPcsStatementHints_name {openingProofs : List OpenedLeanPcsClaim} :
    ∀ p ∈ Hints.leanPcsStatementHints openingProofs, SlotPop p := by
  intro p hp
  unfold Hints.leanPcsStatementHints at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact slotPop_of_name (by simp)
  rcases List.mem_append.mp hp with hp | hp
  swap
  · rw [List.mem_singleton.mp hp]; exact slotPop_of_name (by simp [Hints.leanPcsPeriods])
  obtain ⟨⟨bytes, proof⟩, -, hp⟩ := List.mem_flatMap.mp hp
  dsimp only at hp
  unfold Hints.leanPcsOpeningProofHints at hp
  split at hp
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · refine slotPop_of_name ?_
        unfold Hints.leanPcsClaimHints at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
          simp
      · rw [List.mem_singleton.mp hp]; exact slotPop_of_name (by simp)
    · obtain ⟨_, -, hp⟩ := List.mem_flatMap.mp hp
      exact leanPcsLevelHints_name p hp
  · simp at hp

variable {s : NodeStatement} {w : NodeWitness}

private theorem xSlots_lt (hl : GuestLimits s w) {xs : List ℕ} (h : xs ∈ (xPlan s w).childSlots) :
    ∀ o ∈ xs, o < 2 ^ 32 := fun o ho ↦ by
  have hm : o ∈ slotsOf (xPlan s w) := List.mem_append_right _ (List.mem_flatten.mpr ⟨xs, h, ho⟩)
  have h1 := plan_lt _ _ _ o hm
  have h2 := hl.planSlotsBelow2Pow23
  rw [coverage_eq] at h2
  simp only [xPlan] at h2
  omega

private theorem sSlots_lt (hl : GuestLimits s w) {xs : List ℕ} (h : xs ∈ (sPlan s w).childSlots) :
    ∀ o ∈ xs, o < 2 ^ 32 := fun o ho ↦ by
  have hm : o ∈ slotsOf (sPlan s w) := List.mem_append_right _ (List.mem_flatten.mpr ⟨xs, h, ho⟩)
  have h1 := plan_lt _ _ _ o hm
  have h2 := hl.planSlotsBelow2Pow23
  rw [coverage_eq] at h2
  simp only [sPlan] at h2
  omega

private theorem pSlots_lt (hl : GuestLimits s w) {xs : List ℕ} (h : xs ∈ (pPlan s w).childSlots) :
    ∀ o ∈ xs, o < 2 ^ 32 := fun o ho ↦ by
  have hm : o ∈ slotsOf (pPlan s w) := List.mem_append_right _ (List.mem_flatten.mpr ⟨xs, h, ho⟩)
  have h1 := plan_lt _ _ _ o hm
  have h2 := hl.planSlotsBelow2Pow23
  rw [coverage_eq] at h2
  simp only [pPlan] at h2
  omega

/-- **An honest run's pushes are of whole slots.** -/
theorem honestPushes_slotPop {bytecode : List K} {iv : Digest256} (hl : GuestLimits s w) :
    ∀ p ∈ Hints.honestPushes bytecode iv s w, SlotPop p := by
  intro p hp
  unfold Hints.honestPushes at hp
  dsimp only at hp
  simp only [List.append_assoc] at hp
  rcases List.mem_append.mp hp with hp | hp
  · refine slotPop_of_name ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp
  rcases List.mem_append.mp hp with hp | hp
  · exact listPushes_name (by simp) p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact listPushes_name (by simp) p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact listPushes_name (by simp) p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hp
    exact slotPop_of_name (by simp)
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨_, -, hp⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    · exact xmssHints_name p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨_, -, hp⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    · exact sphincsHints_name p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨_, -, hp⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    · exact leanPcsStatementHints_name p hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨⟨slot, first, second⟩, -, hp⟩ := List.mem_flatMap.mp hp
    dsimp only at hp
    refine slotPop_of_name ?_
    simp only [Hints.leanPcsMergeHints, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at hp
    rcases hp with rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Hints.leanPcsPeriods]
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨⟨⟨⟨c, xs⟩, ss⟩, ps⟩, hm, hp⟩ := List.mem_flatMap.mp hp
    have h0 := List.of_mem_zip hm
    have h1 := List.of_mem_zip h0.1
    have h2 := List.of_mem_zip h1.1
    dsimp only at hp
    simp only [List.cons_append] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    rcases List.mem_append.mp hp with hp | hp
    · exact childSlotPushes_slotPop (xSlots_lt hl h2.2) p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact childSlotPushes_slotPop (sSlots_lt hl h1.2) p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact childSlotPushes_slotPop (pSlots_lt hl h0.2) p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    rcases List.mem_cons.mp hp with rfl | hp
    · exact slotPop_of_name (by simp)
    · exact childHints_name p hp
  rcases List.mem_append.mp hp with hp | hp
  · refine slotPop_of_name ?_
    split at hp
    · rw [List.mem_singleton.mp hp]; simp
    · simp only [Hints.batchPushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
  rcases List.mem_append.mp hp with hp | hp
  · cases hm : w.daMatrix with
    | none => rw [hm] at hp; simp at hp
    | some c => rw [hm] at hp; exact daHints_name p hp
  · rw [List.mem_singleton.mp hp]; exact slotPop_of_name (by simp)

end

end LeanVM.Guest.EndExec
