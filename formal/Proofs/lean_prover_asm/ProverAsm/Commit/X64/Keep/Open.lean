module

public import ProverAsm.Commit.X64.Keep.Run
public import ProverAsm.Commit.X64.Keep.Closure
public import ProverAsm.Commit.X64.Keep.Rows

/-!
# The Merkle sink's calls match their steps (`KeepOpen`'s `ClosureMatchesSteps`)

`keepClosure_matches`: every call of `commit_keeping`'s sink closure from the sink's precondition for the Merkle
job at the pins `pin` (`keepJob`, its bytes `keepJ`, its heap `merkleHeap`) runs to its postcondition of the
one-block claim's steps, or stops (`closure_run`, one segment a call: `closureMatches_of_run`). The facts
`closure_run` takes beyond the sink's precondition come from the pins' entry and the Merkle context:

- the closure's environment word, the builder's address, mapped and not wrapping: a table of the job's
  invariant (`envTab`, `keepTabs`);
- `absorb`'s precondition at the tail jump (`apreW_of_call`): the invariant with `absorb`'s tables, the
  `call_mut` slot's bytes the start's (`CommitPre`'s `ClaimOnceVtableAt`), the builder's leaf hasher `new`'s
  (`leafOk_builder0`), the block's rows within `2^63` bytes (`keepLog_le_18`);
- the builder's layout and regions (`layout_of_pin`), the model's flags in the gap (`flags_of_pin`), the
  block's rows the model's (`rowsOf_blockRows_commit`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A cache budget fits two rows or more. -/
theorem planFit_pos (w r : Nat) : 1 ≤ planFit w r := by
  unfold planFit
  exact le_log2_of_pow_le (Nat.le_max_right _ _)

/-- **The block log is at most `18`** from `2^12` rows on: the deep pass starts strictly inside the layers, and the
block log is at most a cache budget's rows (`planFit 2^18`, `planFit 2^17`). -/
theorem chosenLog_le {T N r ρ : Nat} (hN : 12 ≤ N) (hρ1 : 1 ≤ ρ) (hρ : ρ < N) : chosenLog T N r ρ ≤ 18 := by
  have h17 := planFit_lt (w := 2 ^ 17) (rw := r) (by omega)
  have h18 := planFit_lt (w := 2 ^ 18) (rw := r) (le_refl _)
  have p17 := planFit_pos (2 ^ 17) r
  have p18 := planFit_pos (2 ^ 18) r
  have hpar : planParLog T N ≤ N - 8 := by
    unfold planParLog; simp only [hN, ↓reduceIte]; exact Nat.min_le_right _ _
  unfold chosenLog planDeepStart
  dsimp only
  generalize planFit (2 ^ 17) r = f17 at *
  generalize planFit (2 ^ 18) r = f18 at *
  generalize planParLog T N = pl at *
  have hdeep : (if N - ρ ≤ f18 then f18 else f17) ≤ 18 ∧ 1 ≤ (if N - ρ ≤ f18 then f18 else f17) := by
    split <;> omega
  generalize (if N - ρ ≤ f18 then f18 else f17) = dp at *
  have hc : 0 < max (max (N - dp) pl) ρ ∧ max (max (N - dp) pl) ρ < N := by omega
  simp only [hc, and_self, ↓reduceIte]
  omega

end

end ProverAsm.Commit.X64.Keep
