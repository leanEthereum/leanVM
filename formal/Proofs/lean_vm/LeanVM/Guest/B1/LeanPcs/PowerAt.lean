/-
  LeanVM.Guest.B1.LeanPcs.PowerAt

  `lean_pcs_power` complete, placed, within any bound of its trees' words, by a tree that pops nothing
  and is exact at every node.
-/

module

public import LeanVM.Guest.B1.LeanPcs.RoundsStatic
public import LeanVM.Guest.B1.Digest.PlacedLib
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Memory.NoWitness
public import LeanVM.Core.Memory.Size

/-!
# `lean_pcs_power`, placed

`lean_pcs_power` loads nothing and calls nothing, so it is a pure leaf: its relation at `n_g = g^n`,
`n < 2^LEAN_PCS_Q_BITS` (`lean_pcs_power_holds`), lifts to a placed tree within any bound `B` of its trees'
words (`TotalLe`, which the words' static certificate gives).

* `CompleteAtDTBR.static`: a function with no witness hint and exact hints is complete by trees
  that pop nothing and are exact at every node.
* `lean_pcs_power_completeAt`: `lean_pcs_power` at `[x, g^n]` returns `x^n`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Digest (noLoad loads_none)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **What the tree of a function with no witness hint and exact hints satisfies**: it pops
nothing and is exact at every node. -/
theorem CompleteAtDTBR.static {κ : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out : List E → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ} (hw : NoWitG f)
    (he : ExactOk f) (h : CompleteAtDTBR fs cert κ f Lin args Out T B) :
    CompleteAtDTBR fs cert κ f Lin args Out
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hwi, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hwi, hd, fun rd hl hm ↦
    let ⟨t, ht, _⟩ := hr rd hl hm
    ⟨t, ht, pops_nil_of_noWitness hw ht.2.1 ht.1 rd, every_exact_of_ok he ht.2.1 ht.1⟩⟩

/-- A walk of a body without a load loads nothing. -/
theorem loads_nil_of_leafOk {ss : List Stmt} (h : Lift.Stmt.leafOkList noLoad ss = true) {σ : Val}
    {es : List Ev} {vs : List V} (hw : walk σ ss = .ret es vs) : loadAddrs σ es = [] := by
  have := Lift.walk_leafOk (σ := σ) ss h
  rw [hw] at this
  exact loads_none this

theorem power_leafOk : Lift.Stmt.leafOkList noLoad (fn% «lean_pcs_power»).body = true := by
  decide +kernel

/-- `lean_pcs_power` is pure on its own. -/
theorem power_pure : coreProgram.PureIn [fn_idx% «lean_pcs_power»] :=
  Lift.pureIn_of_leafOk (find% «lean_pcs_power») power_leafOk

/-- **`lean_pcs_power` is complete, placed**: at `n_g = g^n`, `n < 2^LEAN_PCS_Q_BITS`, on any words of its
caller, it returns `x^n`, within a bound `B` of its trees' words, by a tree that pops nothing and
is exact at every node. -/
theorem lean_pcs_power_completeAt (κ : ℕ) (x : E) {n : ℕ} (hn : n < 2 ^ leanPcsQBits) (Lin : Main.Layout)
    {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «lean_pcs_power» (fun _ ↦ B)) :
    CompleteAtDTBR fs cert κ fn_idx% «lean_pcs_power» Lin [x, gen ^ n] (Returns [x ^ n])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd)) B :=
  CompleteAtDTBR.static lean_pcs_power_noWit lean_pcs_power_exactOk
    (completeAtDTB_of_relIn power_pure (List.mem_singleton_self _)
      (fun rd t rets' hn hv hb ↦ hT rd t _ rets' hn hv hb) fun rd _ _ ↦
      Lift.relIn_of_leaf (find% «lean_pcs_power») power_leafOk
        (fun σ es vs _ hw A hA ↦ by
          rw [loads_nil_of_leafOk power_leafOk hw] at hA
          exact absurd hA List.not_mem_nil)
        ((lean_pcs_power_holds rd [x, gen ^ n] [x ^ n]).mpr
          (show ∃ m < 2 ^ leanPcsQBits, gen ^ n = gen ^ m ∧ [x ^ n] = [x ^ m] from
            ⟨n, hn, rfl, rfl⟩))).toR

end
end LeanVM.Guest.B1.LeanPcs
