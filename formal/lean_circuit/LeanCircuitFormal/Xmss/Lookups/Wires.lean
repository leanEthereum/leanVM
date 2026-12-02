module

public import LeanCircuitFormal.Xmss.Lookups.Pushes

/-!
# The wires and lookups between rows, and the public input
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open List (mem_append_left mem_append_right mem_singleton_self mem_cons_self mem_cons_of_mem)

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

theorem BusFacts.chainFirst (h : BusFacts c pi w) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    w.cell 0 (64 * (2 * j + θ)) 14 = 1 ∧ w.cell 0 (64 * (2 * j + θ)) 15 = 0 ∧
      w.cell 0 (64 * (2 * j + θ)) 16 = 0 ∧ w.cell 0 (64 * (2 * j + θ)) 0 = w.cell 2 j 2 ∧
      w.cell 0 (64 * (2 * j + θ)) 1 = w.cell 2 j 3 ∧
      w.cell 0 (64 * (2 * j + θ)) 2 = sigChainKey θ (w.cell 2 j) := by
  have hu := h.pull_chains (z := 64 * (2 * j + θ)) (by omega)
    (mem_append_left _ (mem_singleton_self _))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inl ⟨j, hj, mem_sigPushes.2 ⟨θ, hθ, Or.inl rfl⟩⟩)))
  have e := h.wire h.keys10 hu hp rfl rfl (gp_congr (by omega))
  exact ⟨congrFun e 2, congrFun e 3, congrFun e 4, congrFun e 5, congrFun e 6, congrFun e 7⟩

theorem BusFacts.chainNext (h : BusFacts c pi w) {z : Nat} (hz : z < 2048) (h63 : z % 64 ≠ 63) :
    w.cell 0 (z + 1) 14 = w.cell 0 z 14 * gDigitK (w.cell 0 z 3) (w.cell 0 z 4) (w.cell 0 z 5) ∧
      w.cell 0 (z + 1) 15 = accLowK z (w.cell 0 z) ∧ w.cell 0 (z + 1) 16 = accHighK z (w.cell 0 z) ∧
      ∀ i < 3, w.cell 0 (z + 1) i = w.cell 0 z i := by
  have hu := h.pull_chains (z := z + 1) (by omega) (mem_append_left _ (mem_singleton_self _))
  have hp := h.mem_pushes.2 (Or.inr (Or.inl ⟨z, hz, mem_chainsPushes.2 (Or.inl rfl)⟩))
  have e := h.wire h.keys10 hu hp rfl rfl (gp_congr (by omega))
  refine ⟨congrFun e 2, congrFun e 3, congrFun e 4, fun i hi ↦ ?_⟩
  interval_cases i
  exacts [congrFun e 5, congrFun e 6, congrFun e 7]

theorem BusFacts.chainLast (h : BusFacts c pi w) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    w.cell 0 (64 * (2 * j + θ) + 63) 14 * gDigitK (w.cell 0 (64 * (2 * j + θ) + 63) 3)
        (w.cell 0 (64 * (2 * j + θ) + 63) 4) (w.cell 0 (64 * (2 * j + θ) + 63) 5) =
        word (gpowWord 124) ∧
      accLowK (64 * (2 * j + θ) + 63) (w.cell 0 (64 * (2 * j + θ) + 63)) = w.cell 2 j (14 + 2 * θ) ∧
      accHighK (64 * (2 * j + θ) + 63) (w.cell 0 (64 * (2 * j + θ) + 63)) =
        w.cell 2 j (15 + 2 * θ) ∧
      w.cell 0 (64 * (2 * j + θ) + 63) 0 = w.cell 2 j 2 ∧
      w.cell 0 (64 * (2 * j + θ) + 63) 1 = w.cell 2 j 3 ∧
      w.cell 0 (64 * (2 * j + θ) + 63) 2 = sigChainKey θ (w.cell 2 j) := by
  have hu := h.pull_sig hj (mem_append_right _ (List.mem_flatMap.2
    ⟨θ, List.mem_range.2 hθ, mem_append_right _ (mem_cons_of_mem _ mem_cons_self)⟩))
  have hp := h.mem_pushes.2 (Or.inr (Or.inl ⟨64 * (2 * j + θ) + 63, by omega,
    mem_chainsPushes.2 (Or.inl rfl)⟩))
  have e := h.wire h.keys10 hu hp rfl rfl (gp_congr (by omega))
  exact ⟨(congrFun e 2).symm, (congrFun e 3).symm, (congrFun e 4).symm, (congrFun e 5).symm,
    (congrFun e 6).symm, (congrFun e 7).symm⟩

theorem BusFacts.leafHeader (h : BusFacts c pi w) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    w.cell 1 (4 * (2 * j + θ)) 0 = w.cell 2 j 2 ∧ w.cell 1 (4 * (2 * j + θ)) 1 = w.cell 2 j 3 ∧
      w.cell 1 (4 * (2 * j + θ)) 2 = w.cell 2 j (8 + θ) + word (address TWEAK_LEAF 0 (layerHi θ) 0) := by
  have hu := h.pull_leaf (z := 4 * (2 * j + θ)) (by omega) (mem_append_left _ (mem_append_left _
    (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_singleton_self _⟩))))))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inl
    ⟨j, hj, mem_sigPushes.2 ⟨θ, hθ, Or.inr (Or.inl rfl)⟩⟩)))
  have e := h.wire h.keys12 hu hp rfl rfl (gp_congr (by omega))
  exact ⟨congrFun e 2, congrFun e 3, congrFun e 4⟩

theorem BusFacts.leafItems (h : BusFacts c pi w) {z : Nat} (hz : z < 128) {k : Nat} (hk : k < 17)
    {i : Nat} (hi : leafItem (z % 4) k = some i) :
    w.cell 1 z (2 * k) = w.cell 0 (64 * (z / 4) + (63 - i)) 12 ∧
      w.cell 1 z (2 * k + 1) = w.cell 0 (64 * (z / 4) + (63 - i)) 13 := by
  have hi58 : i < 58 := by
    unfold leafItem at hi
    split_ifs at hi with hc
    cases hi
    omega
  have hu := h.pull_leaf hz (u := tupleOf [word (chanId 11), gp (64 * (z / 4) + (63 - i)),
      w.cell 1 z (2 * k), w.cell 1 z (2 * k + 1)])
    (mem_append_left _ (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, by
        rw [hi]; exact mem_singleton_self _⟩))))))
  have hp := h.mem_pushes.2 (Or.inr (Or.inl ⟨64 * (z / 4) + (63 - i), by omega,
    mem_chainsPushes.2 (Or.inr ⟨by unfold chainActive; omega, rfl⟩)⟩))
  have e := h.wire h.keys11 hu hp rfl rfl rfl
  exact ⟨congrFun e 2, congrFun e 3⟩

theorem BusFacts.claimsWire (h : BusFacts c pi w) {z : Nat} (hz : z < 7) {m : Nat} (hm : m < 7) :
    w.cell 4 z (17 + m) = w.cell 4 (z + 1) m := by
  have hu := h.pull_claims (z := z + 1) (by omega) (mem_append_left _ (mem_append_left _
    (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_singleton_self _⟩)))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨z, by omega, mem_claimsPushes.2 (Or.inl ⟨hz, rfl⟩)⟩)))))
  have e := congrFun (h.wire h.keys13 hu hp rfl rfl rfl) ⟨m + 2, show m + 2 < 16 by omega⟩
  rw [tupleOf_map_apply hm, tupleOf_map_apply hm] at e
  exact e.symm

theorem BusFacts.sigClaim (h : BusFacts c pi w) {j : Nat} (hj : j < 16) {i : Nat} (hi : i < 8) :
    w.cell 2 j i = w.cell 4 ((8 * j + i) / 17) ((8 * j + i) % 17) := by
  have hu := h.pull_sig hj (mem_append_left _ (mem_singleton_self _))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨8 * j / 17, by omega, mem_claimsPushes.2 (Or.inr ⟨j, mem_claimsOfRow.2
      ⟨hj, by omega, by omega⟩, rfl⟩)⟩)))))
  have e := congrFun (h.wire h.keys7 hu hp rfl rfl rfl) ⟨i + 2, show i + 2 < 16 by omega⟩
  rw [tupleOf_map_apply hi, tupleOf_map_apply hi] at e
  rw [e]
  by_cases hlt : 8 * j - 17 * (8 * j / 17) + i < 17
  · rw [show (8 * j + i) / 17 = 8 * j / 17 by omega,
      show (8 * j + i) % 17 = 8 * j - 17 * (8 * j / 17) + i by omega]
  · rw [show (8 * j + i) / 17 = 8 * j / 17 + 1 by omega,
      show 8 * j - 17 * (8 * j / 17) + i = 17 + (8 * j + i) % 17 by omega]
    exact h.claimsWire (by omega) (by omega)

theorem BusFacts.sigPathEnd (h : BusFacts c pi w) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    w.cell 3 (16 * (2 * j + θ) + 15) 1 = (if θ = 0 then w.cell 2 j 9 else 0) ∧
      w.cell 3 (16 * (2 * j + θ) + 15) 6 = (if θ = 0 then w.cell 2 j 18 else w.cell 2 j 0) ∧
      w.cell 3 (16 * (2 * j + θ) + 15) 7 = (if θ = 0 then w.cell 2 j 19 else w.cell 2 j 1) ∧
      w.cell 3 (16 * (2 * j + θ) + 15) 8 = w.cell 2 j 2 ∧
      w.cell 3 (16 * (2 * j + θ) + 15) 9 = w.cell 2 j 3 := by
  have hu := h.pull_sig hj (mem_append_right _ (List.mem_flatMap.2
    ⟨θ, List.mem_range.2 hθ, mem_append_right _ (mem_cons_of_mem _ (mem_cons_of_mem _
      mem_cons_self))⟩))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨16 * (2 * j + θ) + 15, by omega, mem_pathPushes.2 rfl⟩))))
  have e := h.wire h.keys9 hu hp rfl rfl (gp_congr (by omega))
  exact ⟨(congrFun e 2).symm, (congrFun e 3).symm, (congrFun e 4).symm, (congrFun e 5).symm,
    (congrFun e 6).symm⟩

theorem BusFacts.pathStart (h : BusFacts c pi w) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    pathIndex (w.cell 3 (16 * (2 * j + θ))) = w.cell 2 j (8 + θ) ∧
      w.cell 3 (16 * (2 * j + θ)) 8 = w.cell 2 j 2 ∧ w.cell 3 (16 * (2 * j + θ)) 9 = w.cell 2 j 3 := by
  have hu := h.pull_path (z := 16 * (2 * j + θ)) (by omega) (mem_append_left _ (mem_append_left _
    (mem_append_right _ (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_singleton_self _⟩))))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inl
    ⟨j, hj, mem_sigPushes.2 ⟨θ, hθ, Or.inr (Or.inr rfl)⟩⟩)))
  have e := h.wire h.keys8 hu hp rfl rfl (gp_congr (by omega))
  exact ⟨congrFun e 2, congrFun e 3, congrFun e 4⟩

theorem BusFacts.pathUp (h : BusFacts c pi w) {z : Nat} (hz : z < 512) (h16 : z % 16 ≠ 0) :
    pathIndex (w.cell 3 z) = w.cell 3 (z - 1) 1 ∧ w.cell 3 z 2 = w.cell 3 (z - 1) 6 ∧
      w.cell 3 z 3 = w.cell 3 (z - 1) 7 ∧ w.cell 3 z 8 = w.cell 3 (z - 1) 8 ∧
      w.cell 3 z 9 = w.cell 3 (z - 1) 9 := by
  have hu := h.pull_path hz (mem_append_right _
    (mem_gated.2 ⟨ind_eq_one.2 h16, mem_singleton_self _⟩))
  have hp := h.mem_pushes.2 (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨z - 1, by omega, mem_pathPushes.2 rfl⟩))))
  have e := h.wire h.keys9 hu hp rfl rfl (gp_congr (by omega))
  exact ⟨congrFun e 2, congrFun e 3, congrFun e 4, congrFun e 5, congrFun e 6⟩

theorem BusFacts.stmtPublic (h : BusFacts c pi w) : ∀ i (hi : i < 4), w.cell 5 0 i = word pi[i] := by
  have hu := h.pull_stmt (u := tupleOf (word (chanId 1) :: (List.range 4).map (w.cell 5 0)))
    (mem_append_left _ (mem_append_left _ mem_cons_self))
  have e := h.push1 (pull_mem_pushes h.sat hu) rfl
  rw [publicTuple, h.publicChannel] at e
  have l := list_eq_of_tupleOf e (by simp) (by simp)
  simp only [List.cons.injEq, true_and] at l
  intro i hi
  have := congrArg (fun l ↦ l.getD i 0) l
  simpa [List.getD_eq_getElem?_getD, hi] using this

end LeanCircuitFormal.Xmss

end
