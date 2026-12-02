module

public import LeanCircuitFormal.Xmss.Lookups.Wires

/-!
# The Keccak calls each row makes, and the links of a satisfying witness
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Xmss
open List (mem_append_left mem_append_right mem_singleton_self mem_cons_self mem_cons_of_mem)

variable {c : Circuit} {pi : LeanVM.Protocol.Digest256} {w : Witness}

theorem BusFacts.chainStep (h : BusFacts c pi w) {z : Nat} (hz : z < 2048) {s : Nat} (hs : s < 3)
    (h1 : w.cell 0 z (3 + s) = 1) :
    KCall (oneBlockLanes (chainMsg z (w.cell 0 z) s)) (fun i ↦ w.cell 0 z (8 + 2 * s + i)) 2 :=
  h.kcall (by omega)
    (fun _ hu ↦ h.pull_chains hz (mem_append_right _ (List.mem_flatMap.2
      ⟨s, List.mem_range.2 hs, mem_gated.2 ⟨h1, mem_append_left _ hu⟩⟩)))
    (h.pull_chains hz (mem_append_right _ (List.mem_flatMap.2
      ⟨s, List.mem_range.2 hs, mem_gated.2 ⟨h1, mem_append_right _ (mem_singleton_self _)⟩⟩)))
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))

theorem BusFacts.leafA (h : BusFacts c pi w) {z : Nat} (hz : z < 128) :
    KCall (leafInA (w.cell 1 z)) (fun i ↦ w.cell 1 z (59 + i)) 25 :=
  h.kcall le_rfl
    (fun _ hu ↦ h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ hu)))))
    (h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_right _ mem_cons_self))))
    (fun _ ↦ h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ mem_cons_self)))))
    (fun _ ↦ h.pull_leaf hz (mem_append_left _ (mem_append_left _ (mem_append_right _
      (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self))))))

theorem BusFacts.leafB (h : BusFacts c pi w) {z : Nat} (hz : z < 128) (h4 : z % 4 ≠ 0) :
    KCall (leafInB (w.cell 1 (z - 1))) (fun i ↦ w.cell 1 z (34 + i)) 25 := by
  have hI : ∀ u ∈ kin (gp (6690 + 2 * (z - 1))) (leafInB (w.cell 1 (z - 1))), u ∈ pulls c w :=
    fun _ hu ↦ h.pull_leaf (z := z - 1) (by omega) (mem_append_left _ (mem_append_right _ hu))
  have hg : ind (z % 4 ≠ 0) = 1 := ind_eq_one.2 h4
  rw [show 6690 + 2 * (z - 1) = 6688 + 2 * z by omega] at hI
  exact h.kcall le_rfl hI
    (h.pull_leaf hz (mem_append_right _ (mem_gated.2 ⟨hg, mem_cons_self⟩)))
    (fun _ ↦ h.pull_leaf hz (mem_append_right _ (mem_gated.2 ⟨hg, mem_cons_of_mem _ mem_cons_self⟩)))
    (fun _ ↦ h.pull_leaf hz (mem_append_right _ (mem_gated.2
      ⟨hg, mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)⟩)))

theorem BusFacts.sigMsgCall (h : BusFacts c pi w) {j θ : Nat} (hj : j < 16) (hθ : θ < 2) :
    KCall (oneBlockLanes (sigMsg θ (w.cell 2 j))) (fun i ↦ w.cell 2 j (14 + 2 * θ + i)) 2 :=
  h.kcall (by omega)
    (fun _ hu ↦ h.pull_sig hj (mem_append_right _ (List.mem_flatMap.2
      ⟨θ, List.mem_range.2 hθ, mem_append_left _ hu⟩)))
    (h.pull_sig hj (mem_append_right _ (List.mem_flatMap.2
      ⟨θ, List.mem_range.2 hθ, mem_append_right _ mem_cons_self⟩)))
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))

theorem BusFacts.pathLeaf (h : BusFacts c pi w) {g : Nat} (hg : g < 32) :
    KCall (leafInB (w.cell 1 (4 * g + 3))) (fun i ↦ w.cell 3 (16 * g) (2 + i)) 2 := by
  have h0 := h.pull_path (z := 16 * g) (by omega) (mem_append_left _ (mem_append_right _
    (mem_gated.2 ⟨ind_eq_one.2 (by omega), mem_singleton_self _⟩)))
  rw [show 6696 + 8 * (16 * g / 16) = 6690 + 2 * (4 * g + 3) by omega] at h0
  exact h.kcall (by omega)
    (fun _ hu ↦ h.pull_leaf (z := 4 * g + 3) (by omega) (mem_append_left _ (mem_append_right _ hu)))
    h0 (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))

theorem BusFacts.pathNode (h : BusFacts c pi w) {z : Nat} (hz : z < 512) :
    KCall (oneBlockLanes (pathMsg z (w.cell 3 z))) (fun i ↦ w.cell 3 z (6 + i)) 2 :=
  h.kcall (by omega)
    (fun _ hu ↦ h.pull_path hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_left _ (mem_append_left _ hu))))))
    (h.pull_path hz (mem_append_left _ (mem_append_left _ (mem_append_left _
      (mem_append_right _ (mem_singleton_self _))))))
    (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))

theorem BusFacts.claimsCall (h : BusFacts c pi w) {z : Nat} (hz : z < 8) (h0 : 0 < z) :
    KCall (claimsIn (w.cell 4 (z - 1))) (fun i ↦ w.cell 4 z (24 + i)) 25 := by
  have hI : ∀ u ∈ kin (gp (6945 + (z - 1))) (claimsIn (w.cell 4 (z - 1))), u ∈ pulls c w :=
    fun _ hu ↦ h.pull_claims (z := z - 1) (by omega) (mem_append_left _ (mem_append_right _ hu))
  have hg : ind (z ≠ 0) = 1 := ind_eq_one.2 (by omega)
  rw [show 6945 + (z - 1) = 6944 + z by omega] at hI
  exact h.kcall le_rfl hI
    (h.pull_claims hz (mem_append_right _ (mem_gated.2 ⟨hg, mem_cons_self⟩)))
    (fun _ ↦ h.pull_claims hz (mem_append_right _ (mem_gated.2 ⟨hg, mem_cons_of_mem _ mem_cons_self⟩)))
    (fun _ ↦ h.pull_claims hz (mem_append_right _ (mem_gated.2
      ⟨hg, mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)⟩)))

theorem BusFacts.stmtDigest (h : BusFacts c pi w) :
    KCall (claimsIn (w.cell 4 7)) (fun i ↦ w.cell 5 0 (16 + i)) 16 :=
  h.kcall (by omega)
    (fun _ hu ↦ h.pull_claims (z := 7) (by omega) (mem_append_left _ (mem_append_right _ hu)))
    (h.pull_stmt (mem_append_left _ (mem_append_left _ (mem_cons_of_mem _ mem_cons_self))))
    (fun _ ↦ h.pull_stmt (mem_append_left _ (mem_append_left _
      (mem_cons_of_mem _ (mem_cons_of_mem _ mem_cons_self)))))
    (fun h ↦ absurd h (by decide))

theorem BusFacts.stmtCall (h : BusFacts c pi w) :
    KCall (oneBlockLanes (stmtMsg (w.cell 5 0))) (fun i ↦ w.cell 5 0 i) 16 :=
  h.kcall (by omega)
    (fun _ hu ↦ h.pull_stmt (mem_append_left _ (mem_append_right _ hu)))
    (h.pull_stmt (mem_append_right _ mem_cons_self))
    (fun _ ↦ h.pull_stmt (mem_append_right _ (mem_cons_of_mem _ mem_cons_self)))
    (fun h ↦ absurd h (by decide))

/-- **The links of the bus facts.** -/
theorem BusFacts.links (h : BusFacts c pi w) : Links w.cell pi where
  chainsRow _ hz := h.chainsRow hz
  chainFirst _ hj _ hθ := h.chainFirst hj hθ
  chainNext _ hz h63 := h.chainNext hz h63
  chainLast _ hj _ hθ := h.chainLast hj hθ
  chainStep _ hz _ hs h1 := h.chainStep hz hs h1
  leafRow _ hz := h.leafRow hz
  leafHeader _ hj _ hθ := h.leafHeader hj hθ
  leafItems _ hz _ hk _ hi := h.leafItems hz hk hi
  leafA _ hz := h.leafA hz
  leafB _ hz h4 := h.leafB hz h4
  sigClaim _ hj _ hi := h.sigClaim hj hi
  sigMsgCall _ hj _ hθ := h.sigMsgCall hj hθ
  sigPathEnd _ hj _ hθ := h.sigPathEnd hj hθ
  pathRow _ hz := h.pathRow hz
  pathStart _ hj _ hθ := h.pathStart hj hθ
  pathLeaf _ hg := h.pathLeaf hg
  pathUp _ hz h16 := h.pathUp hz h16
  pathNode _ hz := h.pathNode hz
  claimsRow _ hz := h.claimsRow hz
  claimsCall _ hz h0 := h.claimsCall hz h0
  stmtPublic := h.stmtPublic
  stmtDigest := h.stmtDigest
  stmtCall := h.stmtCall

end LeanCircuitFormal.Xmss

end
