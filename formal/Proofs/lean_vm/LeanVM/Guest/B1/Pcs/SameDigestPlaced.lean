/-
  LeanVM.Guest.B1.Pcs.SameDigestPlaced

  `pcs_same_digest` complete, placed, within its frame, by a tree that pops nothing and is exact.
-/

module

public import LeanVM.Guest.B1.Pcs.PathPlacedMergeParts
public import LeanVM.Guest.B1.Pcs.PowerAt
public import LeanVM.Guest.B1.Pcs.SameDigestExact
public import LeanVM.Guest.B1.Pcs.SameDigest
import LeanVM.Guest.CoreRef

/-!
# `pcs_same_digest`, placed

`pcs_same_digest` loads nothing and calls nothing, so it is a pure leaf: its relation on a node's
cells (`pcs_same_digest_complete`) lifts to a placed tree, which is its frame, pops nothing and is
exact at every node (`pcs_same_digest_noWit`, `pcs_same_digest_exactOk`).

* `sameDigest_total`: a valid tree of `pcs_same_digest` is exactly its frame;
* **`sameDigest_placed`**: the placed lemma `pcs_path`'s merge takes (`SameDigestPlacedHyp`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.Digest (noLoad loads_none)

@[expose] public section

variable {cert : FnId → V → ℕ}

theorem sameDigest_leafOk :
    Lift.Stmt.leafOkList noLoad (fn% «pcs_same_digest»).body = true := by
  decide +kernel

/-- `pcs_same_digest` is pure on its own. -/
theorem sameDigest_pure : coreProgram.PureIn [fn_idx% «pcs_same_digest»] :=
  Lift.pureIn_of_leafOk (find% «pcs_same_digest») sameDigest_leafOk

/-- **A valid tree of `pcs_same_digest` is exactly its frame.** -/
theorem sameDigest_total {fs : FnId → ℕ} (rd : Reader) (t : Tree) (args rets : List E)
    (hn : t.name = fn_idx% «pcs_same_digest») (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) : t.total fs = fs fn_idx% «pcs_same_digest» := by
  have hf := find% «pcs_same_digest»
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs kids =>
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', -, es, vs, hw, -, -, hkv⟩ := hv
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    have hall := Lift.walk_leafOk (σ := σ) _ sameDigest_leafOk
    rw [hw] at hall
    have hpure : ∀ e ∈ es, e.pure [fn_idx% «pcs_same_digest»] := by
      have := walk_pure (σ := σ) (fn% «pcs_same_digest»).body
        (sameDigest_pure _ (List.mem_singleton_self _) _ hf)
      rwa [hw] at this
    rw [Lift.calls_nil_of_leafOk hall] at hkv
    rw [Tree.BufsOk, events_node hf hw, allocs_pure hpure] at hb
    obtain ⟨rfl, -⟩ := hb
    cases kids with
    | nil => simp [total_node, Tree.totalKids]
    | cons _ _ => exact hkv.elim

/-- **`pcs_same_digest` is complete, placed**: on a node's cells and its even cells, within its
frame, reading no layout and returning nothing, by a tree that pops nothing and is exact. -/
theorem sameDigest_placed : SameDigestPlacedHyp cert := by
  intro d
  have h : CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_same_digest»
      [] (digestOdd d ++ digestEven d) (Returns [])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (LeanVM.Guest.Deployed.fs fn_idx% «pcs_same_digest») :=
    CompleteAtDTBR.static pcs_same_digest_noWit pcs_same_digest_exactOk
      (completeAtDTB_of_relIn sameDigest_pure (List.mem_singleton_self _)
        (fun rd t rets' hn hv hb ↦ le_of_eq (sameDigest_total rd t _ rets' hn hv hb))
        fun rd _ _ ↦ Lift.relIn_of_leaf (find% «pcs_same_digest») sameDigest_leafOk
          (fun σ es vs _ hw A hA ↦ by
            rw [loads_nil_of_leafOk sameDigest_leafOk hw] at hA
            exact absurd hA List.not_mem_nil)
          (pcs_same_digest_complete rd d)).toR
  have h2 : CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16 fn_idx% «pcs_same_digest»
      [] (digestOdd d ++ digestEven d) (Returns []) (PopsExact [])
      (LeanVM.Guest.Deployed.fs fn_idx% «pcs_same_digest») :=
    h.mono le_rfl fun rd t hT ↦ ⟨SameStreams.of_eq hT.1, hT.2⟩
  exact h2

end
end LeanVM.Guest.B1.Pcs
