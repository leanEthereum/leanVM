module

public import X86.Pilot.NodeAggLists

/-!
# `Node::__aggregate_with`: `claim_lists`' two vectors

Back from `claim_lists` (146), its result in the frame at 704 and 728 (`new146`): each a vector, capacity its length
(`newVec`), holding the child's claims (`newVal`: the copy's bytes, read-only at the call), its block fresh, so apart
from the lists' block and the earlier lists (`newSep`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

section
variable [AllocModel]

/-- A vector a callee returns, its block fresh. -/
theorem newVec {d d' : MachineData} {v p P : BitVec 64} {N : Nat} (hc : capAt d'.dmem v = N)
    (hp : ptrAt d'.dmem v = p) (hl : lenAt d'.dmem v = N) (hb : N * 64 < 2 ^ 63) (hph : ClaimLists.Ph d d'.dmem p P N)
    (hlv : N ≠ 0 → live d'.dmem p = some (64 * N)) (hv : Mapped d.dmem v 24) :
    VecAt d'.dmem v 64 ∧ capAt d'.dmem v = lenAt d'.dmem v := by
  refine ⟨⟨Nat.le_of_eq (hl.trans hc.symm), by rw [hc]; exact hb, fun h0 => ?_⟩, hc.trans hl.symm⟩
  rw [hc] at h0 ⊢
  rw [hp]
  obtain ⟨hnz, ⟨a, b, c, e⟩, -⟩ := hph.2 h0
  refine ⟨hnz, by rw [Nat.mul_comm]; exact hlv h0, by rw [Nat.mul_comm]; exact c, by rw [Nat.mul_comm]; exact a,
    by rw [Nat.mul_comm]; exact e, ?_⟩
  rw [Nat.mul_comm]
  exact apart_fresh b hv a (by omega) (by omega)

/-- Its claims: the copy's. -/
theorem newVal {d d' : MachineData} {v p P : BitVec 64} {N : Nat} (hp : ptrAt d'.dmem v = p)
    (hl : lenAt d'.dmem v = N) (hph : ClaimLists.Ph d d'.dmem p P N) (hP : N ≠ 0 → Mapped d.dmem P (64 * N)) :
    claimsV d'.dmem v = claimsB d.dmem P N := by
  unfold claimsV
  rw [hp, hl]
  by_cases h0 : N = 0
  · subst h0; rfl
  · obtain ⟨-, ⟨-, -, c, -⟩, cp⟩ := hph.2 h0
    exact claimsB_copied cp c (hP h0)

omit [AllocModel] in
theorem blkR_of {d : DataMem} {v p : BitVec 64} {N : Nat} (hc : capAt d v = N) (hp : ptrAt d v = p) :
    blkR d v 64 = (p, if N = 0 then 0 else N * 64) := by
  unfold blkR blkAt; rw [hc, hp]

omit [AllocModel] in
/-- Two fresh blocks added to a separated list of data memory. -/
theorem newSep {d : DataMem} {a : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} {x y : BitVec 64 × Nat}
    (hs : Sep (a :: l)) (hmap : ∀ r ∈ a :: l, r.2 ≠ 0 → Mapped d r.1 r.2)
    (hx : x.2 ≠ 0 → NoWrap x.1 x.2 ∧ ∀ t < x.2, d.get? (x.1 + BitVec.ofNat 64 t) = none)
    (hy : y.2 ≠ 0 → NoWrap y.1 y.2 ∧ ∀ t < y.2, d.get? (y.1 + BitVec.ofNat 64 t) = none)
    (hxy : x.2 ≠ 0 → y.2 ≠ 0 → Apart x.1 x.2 y.1 y.2) : Sep (a :: (l ++ [x, y])) := by
  have ap : ∀ r ∈ a :: l, ∀ z : BitVec 64 × Nat,
      (z.2 ≠ 0 → NoWrap z.1 z.2 ∧ ∀ t < z.2, d.get? (z.1 + BitVec.ofNat 64 t) = none) →
      r.2 ≠ 0 → z.2 ≠ 0 → Apart r.1 r.2 z.1 z.2 := fun r hr z hz h0 h0' =>
    (apart_fresh (hz h0').2 (hmap r hr h0) (hz h0').1 (by omega) (by omega)).symm
  unfold ADCallees.Sep at hs ⊢
  rw [List.pairwise_cons] at hs ⊢
  refine ⟨fun b hb => ?_, List.pairwise_append.mpr ⟨hs.2, .cons (fun b hb => ?_) (List.pairwise_singleton _ _),
    fun r hr b hb => ?_⟩⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact hs.1 b hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ap a (by simp) _ hx
      · exact ap a (by simp) _ hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact hxy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ap r (List.mem_cons_of_mem _ hr) _ hx
    · exact ap r (List.mem_cons_of_mem _ hr) _ hy

end

variable [XHostV] [AllocModel] {F : Fns} {K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem fa_add (m : MachineData) (a b : Nat) : fa m a + BitVec.ofNat 64 b = fa m (a + b) := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end X86.Pilot.NodeAggStepLists
