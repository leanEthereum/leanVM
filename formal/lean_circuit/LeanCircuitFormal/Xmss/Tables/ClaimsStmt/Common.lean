module

public import LeanCircuitFormal.Xmss.Vocab
public import LeanCircuitFormal.Compile
public import LeanCircuitFormal.Structure
public import LeanCircuitFormal.Xmss.Tables.Chains.Lemmas

/-!
# Helpers for the `claim list` and `statement` tables
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile

/-- Prover data the tables' rows do not read. -/
def noData : ProverData K := fun _ _ ↦ #[]

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem word_gpow (e : UInt64) : word (gpowWord e) = gp e.toNat := by
  rw [word_gpowWord, word_two_pow_mod]

theorem channel_pull {n : Nat} (ch : Channel K (fields n)) (msg : Vector (Expression K) n) :
    Channel.pull ch msg = flushChan .pull ch msg none := rfl

/-- Entry `i` of an array built from its indices. -/
theorem getElem!_map_range {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (hi : i < n) :
    (Array.map f (Array.range n))[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using hi)]
  simp

/-- Reading `n` entries from `k` of an array built from its indices. -/
theorem map_getElem!_map_range (env : Environment K) (f : Nat → Expression K) {m n k : Nat}
    (h : k + n ≤ m) :
    (List.range n).map (fun i ↦ env ((Array.map f (Array.range m))[k + i]!)) =
      (List.range n).map fun i ↦ env (f (k + i)) :=
  List.map_congr_left fun i hi ↦ by
    rw [getElem!_map_range f (by have := List.mem_range.mp hi; omega)]

theorem map_getElem!_map_range₀ (env : Environment K) (f : Nat → Expression K) {m n : Nat}
    (h : n ≤ m) :
    (List.range n).map (fun i ↦ env ((Array.map f (Array.range m))[i]!)) =
      (List.range n).map fun i ↦ env (f i) := by
  simpa using map_getElem!_map_range env f (k := 0) (by omega : 0 + n ≤ m)

/-- Reading `n` lanes from `k` of a one-block call's input. -/
theorem map_eval_oneBlockExpr (env : Environment K) (msg : Array (Expression K)) {n k : Nat}
    (h : k + n ≤ 25) :
    (List.range n).map (fun i ↦ env ((oneBlockExpr msg)[k + i]!)) =
      (List.range n).map fun i ↦ oneBlockLanes (msg.toList.map (Expression.eval env)) (k + i) :=
  List.map_congr_left fun i hi ↦ Chains.eval_oneBlockExpr env msg (by
    have := List.mem_range.mp hi; simp only [STATE_LANES]; omega)

theorem map_eval_oneBlockExpr₀ (env : Environment K) (msg : Array (Expression K)) {n : Nat}
    (h : n ≤ 25) :
    (List.range n).map (fun i ↦ env ((oneBlockExpr msg)[i]!)) =
      (List.range n).map (oneBlockLanes (msg.toList.map (Expression.eval env))) := by
  simpa using map_eval_oneBlockExpr env msg (k := 0) (by omega : 0 + n ≤ 25)

end LeanCircuitFormal.Xmss

end
