/-
  LeanVM.Guest.LogicKeccakOrder

  A run's `KECCAK` table from its chains: the run's `KECCAK` steps in the order `keccakOrder` gives
  them, a valid execution's table when each step holds at its position after the state of the step
  it continues.
-/

module

public import LeanVM.Guest.LogicKeccak
public import LeanVM.Prover.ExecuteOrder
import Mathlib.Data.List.Nodup

/-!
# A table from the run's chains

`orderRows ks regs`: the registers `regs` of a run's `KECCAK` steps, each with its hinted value
(`kFree`), in the order of their chains
`ks` (`LeanVM.Prover.Exec.keccakOrder`: each step continues at most one earlier step, and no two
the same, `ChainOk`), step `j` at position `orderPos ks j`. When each step holds at its position,
after the state of the step it continues if it continues one and after any state if not
(`keccakRowsHold_order`), the table holds: a continued step sits right after the step it
continues (`keccakOrder_adj`). On a run that halts, its `KECCAK` steps as `regs`, the execution
is valid and its table exact (`validExecution_order`).
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover.Exec

@[expose] public section

/-- Step `j`'s position in the order of the chains `ks`. -/
def orderPos (ks : Array KStep) (j : ℕ) : ℕ := (positionsOf ks.size (keccakOrder ks)).getD j 0

/-- Step `j`'s hinted value. -/
def kFree (ks : Array KStep) (j : ℕ) : Vector UInt8 18 := (ks.toList.getD j default).free

/-- The registers `regs` of the steps with their hinted values, in the order of the chains `ks`. -/
def orderRows (ks : Array KStep) (regs : List (Registers K)) : List (Registers K × Vector UInt8 18) :=
  (keccakOrder ks).map fun j ↦ (regs.getD j ⟨0, 0⟩, kFree ks j)

/-- In a list without duplicates, an element has one index. -/
private theorem nodup_index {l : List ℕ} (h : l.Nodup) {i k x : ℕ} (hi : l[i]? = some x)
    (hk : l[k]? = some x) : i = k := by
  obtain ⟨hi1, hi2⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
  exact h.getElem_inj_iff.mp (hi2.trans hk2.symm)

/-- **The table in the chains' order holds** when each step holds at its position, with output
`S j`, after the state of the step it continues (`kPred`), or any state if it continues none. -/
theorem keccakRowsHold_order {prog : LeanIsaProgram} {read : K → Option E} {ks : Array KStep}
    (hc : ChainOk ks) {regs : List (Registers K)} (S : ℕ → KeccakState)
    (hrow : ∀ j < ks.size, ∀ prev, (∀ w, kPred ks j = some w → prev = S w) →
      keccakRow? prog read (orderPos ks j) prev (kFree ks j) (regs.getD j ⟨0, 0⟩) = some (S j)) :
    KeccakRowsHold prog read 0 zeroState (orderRows ks regs) := by
  have hnd := keccakOrder_nodup hc
  have hlt : ∀ y ∈ keccakOrder ks, y < ks.size := fun y hy ↦ (keccakOrder_mem hc).mp hy
  rw [keccakRowsHold_iff]
  refine ⟨(keccakOrder ks).map S, by simp [orderRows], fun i hi ↦ ?_⟩
  have hi' : i < (keccakOrder ks).length := by simpa [orderRows] using hi
  obtain ⟨j, hj⟩ : ∃ j, (keccakOrder ks)[i]? = some j := ⟨_, List.getElem?_eq_getElem hi'⟩
  have hpos : orderPos ks j = i := positionsOf_getD hnd hlt hj
  have hrw : (orderRows ks regs)[i] = (regs.getD j ⟨0, 0⟩, kFree ks j) := by
    have h : (orderRows ks regs)[i]? = some (regs.getD j ⟨0, 0⟩, kFree ks j) := by
      simp [orderRows, List.getElem?_map, hj]
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h)
  have hout : ((keccakOrder ks).map S).getD i zeroState = S j := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, hj]
  rw [hrw, hout, show 0 + i = orderPos ks j by rw [hpos, Nat.zero_add]]
  refine hrow j (hlt _ (List.mem_iff_getElem?.mpr ⟨i, hj⟩)) _ fun w hw ↦ ?_
  obtain ⟨i', hw', hj'⟩ := infix_getElem? (keccakOrder_adj hc hw)
  obtain rfl := nodup_index hnd hj' hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, hw']

/-- `regs` in the chains' order is a permutation of `regs`. -/
theorem orderRows_perm {ks : Array KStep} (hc : ChainOk ks) {regs : List (Registers K)}
    (hlen : regs.length = ks.size) : ((orderRows ks regs).map (·.1)).Perm regs := by
  rw [orderRows, List.map_map]
  have h := (keccakOrder_perm hc).map fun j ↦ regs.getD j ⟨0, 0⟩
  refine h.trans (List.Perm.of_eq (List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_))
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **A halting run with its `KECCAK` steps in the chains' order is a valid execution**, its table
exact, when each step holds at its position after the state of the step it continues. -/
theorem validExecution_order {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {input : PublicInput} {n : ℕ} (hb : HoldsPublicInput input (⟨κ, L, 0, []⟩ : Execution prog))
    (hrun : run prog L n Registers.initial = some (Registers.final prog)) {ks : Array KStep}
    (hc : ChainOk ks) (hlen : (keccakStepsInRun prog L n Registers.initial).length = ks.size)
    (hsz : ks.size ≤ 2 ^ 30) (S : ℕ → KeccakState)
    (hrow : ∀ j < ks.size, ∀ prev, (∀ w, kPred ks j = some w → prev = S w) →
      keccakRow? prog L.read (orderPos ks j) prev (kFree ks j)
        ((keccakStepsInRun prog L n Registers.initial).getD j ⟨0, 0⟩) = some (S j)) :
    ValidExecution prog input
        ⟨κ, L, n, orderRows ks (keccakStepsInRun prog L n Registers.initial)⟩ ∧
      Execution.KeccakRowsExact
        (⟨κ, L, n, orderRows ks (keccakStepsInRun prog L n Registers.initial)⟩ : Execution prog) := by
  have hp := orderRows_perm hc hlen
  refine ⟨⟨hb, hrun, ⟨[], by rw [List.append_nil]; exact hp.symm⟩, ?_,
    keccakRowsHold_order hc S hrow⟩, hp.symm⟩
  rw [← List.length_map (f := (·.1)), hp.length_eq, hlen]
  exact hsz

end

end LeanVM.Guest
