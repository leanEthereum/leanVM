module

public import ProverAsm.Runtime.Sites.Common

/-!
# The dispatch sites of `lean_vm_core::cpu` (C6)

The dispatches of the executor (`crates/prover/lean_vm_core/src/cpu/{trace,segments,execute}.rs`)
in the pinned prover, at the model level (`ProverAsm/Runtime/Sites.md`):

- `trace::Rows::append` (three instances, for the `Srow`, `Drow` and `Krow` tables): task `t` copies
  its source chunk to the rows from `at_t`, each row's `bytecode_read` advanced; the tasks' rows
  follow each other (`traceAppend_deterministic`).
- `segments::finish`, its count pass: `chunks_mut` over the run's per-pc counts in chunks of
  `PCS = 4096` pcs; pc `j`'s counts in every segment become the serial counts before it
  (`scanCounts`, `finishCounts_deterministic`).
- `segments::finish`, its fixups: `for_each_mut` over the segments, each fixing its own rows
  (`finishFixups_deterministic`).
- `execute::Plan::new`: `map_collect` of a part per run of `LISTS = 1024` hint lists, each read only
  (`planNew_deterministic`).

`segments::dispatch` (`map_collect` of the speculative segment runs) writes the shared pages'
cells that each segment owns and is merged by `segments::merge`: its determinism is the segment
executor's proof (B2.3), not a schema.
-/

namespace ProverAsm.Runtime

public section

/-- **`Rows::append` is deterministic**: every tiling of its tasks, in every order that keeps each
worker's claims in order, writes each row from `pos 0` (the table's old length) to `pos n` as its
task's source row `row i`, where task `t` writes `len t` rows from `pos t` and the next task starts
where it stops. -/
theorem traceAppend_deterministic {R : Type} {pos len : Nat → Nat} (h : Consecutive pos len)
    (row : Nat → R) {T n : Nat} {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π)
    (v : Nat → R) :
    runClaims (loopEff (mapRange pos (fun t ↦ pos t + len t) (fun i _ ↦ row i))) π v =
      fun i ↦ if pos 0 ≤ i ∧ i < pos n then row i else v i :=
  consecutive_deterministic h _ ht hr v

/-- One pc's counts made serial: each segment's count, in order, becomes the total before it, and
the total grows by it (`(*c, *total) = (*total, *total + *c)`). -/
def scanCounts : Nat → List Nat → Nat × List Nat
  | tot, [] => (tot, [])
  | tot, c :: cs => let r := scanCounts (tot + c) cs; (r.1, tot :: r.2)

theorem scanCounts_nil (tot : Nat) : scanCounts tot [] = (tot, []) := by
  simp only [scanCounts]

theorem scanCounts_cons (tot c : Nat) (cs : List Nat) :
    scanCounts tot (c :: cs) = ((scanCounts (tot + c) cs).1, tot :: (scanCounts (tot + c) cs).2) := by
  simp only [scanCounts]

/-- `scanCounts` ends at the total of the counts. -/
theorem scanCounts_fst : ∀ (tot : Nat) (cs : List Nat), (scanCounts tot cs).1 = tot + cs.sum
  | _, [] => by simp [scanCounts]
  | tot, c :: cs => by simp only [scanCounts, scanCounts_fst (tot + c) cs, List.sum_cons]; omega

/-- **`finish`'s count pass is deterministic**: every tiling of its chunks of `4096` pcs, in every
order that keeps each worker's claims in order, makes every pc's counts serial. -/
theorem finishCounts_deterministic {P T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((P + 4096 - 1) / 4096) cs) (hr : Reorder cs π) (v : Nat → Nat × List Nat) :
    runClaims (loopEff (mapRange (chunkLo 4096) (chunkHi 4096 P)
        (fun _ x ↦ scanCounts x.1 x.2))) π v =
      fun j ↦ if j < P then scanCounts (v j).1 (v j).2 else v j :=
  chunks_deterministic (by decide) _ ht hr v

/-- **`finish`'s fixups are deterministic**: every tiling of `for_each_mut`'s chunks of `w > 0`
segments fixes each segment's own rows (`fix k`). -/
theorem finishFixups_deterministic {O : Type} (fix : Nat → O → O) {w len T : Nat} (hw : 0 < w)
    {cs π : List Claim} (ht : Tiles T 0 ((len + w - 1) / w) cs) (hr : Reorder cs π)
    (v : Nat → O) :
    runClaims (loopEff (mapRange (chunkLo w) (chunkHi w len) fix)) π v =
      fun k ↦ if k < len then fix k (v k) else v k :=
  chunks_deterministic hw fix ht hr v

/-- **`Plan::new`'s dispatch is deterministic**: every tiling of its parts writes part `t` as
`part t`, a function of the hint lists alone. -/
theorem planNew_deterministic {Q : Type} (part : Nat → Q) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → Q) :
    runClaims (loopEff (mapRange id (· + 1) (fun t _ ↦ part t))) π v =
      fun t ↦ if t < n then part t else v t :=
  slots_deterministic _ ht hr v

end

end ProverAsm.Runtime
