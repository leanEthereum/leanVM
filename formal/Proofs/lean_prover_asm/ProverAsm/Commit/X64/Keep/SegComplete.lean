module

public import ProverAsm.Commit.X64.Complete.Spec

/-!
# `complete`'s run cut at its `lock xadd`

A sink call's segments end at `complete`'s `lock xadd` (`Complete.cX`, the arrival's atomic access). From any
of `complete`'s cuts but the `lock xadd`, `complete`'s loop (`Complete.complete_step`, each step lowering its
measure) reaches the `lock xadd`, the return or a stop (`to_xadd`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Keccak
open ProverAsm.Commit.X64.Complete
open ProverX64V3Clmul.Commit.MerkleBuilderComplete

@[expose] public section

section
variable [Host] {k : Nat} {c : Call}

/-- **To the `lock xadd`**: from a cut of `complete` other than its `lock xadd` (`node 5`), the machine
reaches the `lock xadd`, the return or a stop. -/
theorem to_xadd (hk : Placed code k) (hp : PreC c) (hHM : HashManySpec c.S0) {j : Nat} (hj : j ≠ 5)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out c.Hx (node j) (fact c j) g st) :
    Eventually (step1 Host.exe) (fun s => c.Done s ∨ AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out c.Hx cX c.PX g' s)
      st := by
  refine Cfg.spec2 node (fun _ => c.Hx) (fun j => if j = 5 then fun _ _ => False else fact c j) (μ c)
    (fun j g st hA => ?_) (j := j) (by rw [ite_eq_right hj]; exact hA)
  by_cases h5 : j = 5
  · subst h5; exact (by simpa using hA.p : False).elim
  rw [ite_eq_right h5] at hA
  refine (complete_step hk hp hHM j g st (fun h => absurd h h5) hA).mono fun s h => ?_
  rcases h with (h | h) | ⟨j', g', h, hlt⟩
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · by_cases h5' : j' = 5
    · subst h5'; exact .inl (.inr (.inr ⟨g', h⟩))
    · exact .inr ⟨j', g', by rw [ite_eq_right h5']; exact h, hlt⟩

end

end

end ProverAsm.Commit.X64.Keep
