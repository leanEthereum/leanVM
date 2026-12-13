/-
  Guest.Functions.Place.ArmKidsDem

  `open_stacked`'s callees with their demands, all of them.
-/

module

public import Guest.Functions.Place.ArmKidsFs
public import Guest.Functions.Place.ArmKidsLp
public import Guest.Functions.Place.ArmKidsLq
public import Guest.Functions.Place.ArmKidsRes

/-!
# The arm's callees with their demands

`mem_osKidKs`: the body's calls' kinds; `arm_kidsDemT`: every one complete with its demand within its bound, by a tree
of its predicate (`KidsDemT`), kind by kind.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **The body's calls' kinds**: the head's two, each level's, each closing round's, the finish's. -/
theorem mem_osKidKs {c : OsCfg} {K : OsKidK} (h : K ∈ osKidKs c) :
    (∃ i < 2, K = .asg i) ∨
      (∃ l < c.levels.length, K = .om l ∨ K = .lp l ∨ K = .lq l ∨ (l ≠ c.yrLevel ∧ (K = .spf l ∨ K = .izl l))) ∨
      (∃ j < c.yrLog, K = .otr j) ∨ K = .ffm ∨
      (∃ l < c.yrLevel, K = .izb l ∨ K = .res l ∨ K = .izr l ∨ K = .slow l) := by
  simp only [osKidKs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_range, List.mem_map] at h
  rcases h with ((((h | ⟨l, hl, hK⟩) | ⟨j, hj, rfl⟩) | rfl) | ⟨l, hl, rfl⟩) | ⟨l, hl, hK⟩
  · rcases h with rfl | rfl
    · exact Or.inl ⟨0, by omega, rfl⟩
    · exact Or.inl ⟨1, by omega, rfl⟩
  · refine Or.inr (Or.inl ⟨l, hl, ?_⟩)
    split_ifs at hK with hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
      rcases hK with rfl | rfl | rfl | rfl | rfl <;> simp [hy]
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, Or.inl rfl⟩)))
  · rcases hK with rfl | rfl | rfl <;> exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, hl, by simp⟩)))

/-- **The arm's callees are complete with their demands within their bounds, by their trees' predicates.** -/
theorem arm_kidsDemT {Bk : FnId → ℕ} {m ri : ℕ} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} {H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1} {Lin : Layout}
    {sqE etabs : ℕ} (A : ArmKidHyps fs cert κ Bk m ri H Lin sqE etabs) (name : FnId) (fp : ℕ) :
    KidsDemT fs cert κ (osKidDs fs cert H name Lin fp) (osKidTs fs Bk H) (osKidBs fs (osCfgR m ri) Bk) := by
  have hyr := arm_yr m A.hm ri
  refine kidsDemT_map (osKidD fs cert H name Lin fp) (OsKidK.T fs Bk H)
    (fun K ↦ max (fs (K.f (osCfgR m ri))) (Bk (K.f (osCfgR m ri)))) (osKidKs (osCfgR m ri)) fun K hK _ ↦ ?_
  rcases mem_osKidKs hK with ⟨i, hi, rfl⟩ | ⟨l, hl, h⟩ | ⟨j, hj, rfl⟩ | rfl | ⟨l, hl, h⟩
  · exact kidOk_asg A name fp hi
  · rcases h with rfl | rfl | rfl | ⟨hy, rfl | rfl⟩
    · exact kidOk_om A name fp hl
    · exact kidOk_lp A name fp hl
    · exact kidOk_lq A name fp hl
    · exact kidOk_spf A name fp (by omega)
    · exact kidOk_izl A name fp (by omega)
  · exact kidOk_otr A name fp hj
  · exact kidOk_ffm A name fp
  · rcases h with rfl | rfl | rfl | rfl
    · exact kidOk_izb A name fp hl
    · exact kidOk_res A name fp hl
    · exact kidOk_izr A name fp hl
    · exact kidOk_slow A name fp hl

end
end LeanVM.Guest.Functions.Arm
