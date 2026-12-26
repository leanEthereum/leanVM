module

public import ProverX64V3Clmul.BitFold.NibFin

/-!
# `BitFold::new` on x86v3clmul meets its contract

`new_spec`: placed anywhere, with the runtime's `malloc`, `memset` and `memcpy` meeting their
contracts, `BitFold::new` returns as `NewPost` says or stops (`NewSpec`). The proof walks the table
of cuts (`node`, `fact`, `heap`) by `Cfg.spec2`, each step lowering the measure `μ`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

public section

variable [Host] {k : Nat}

/-- **Every cut's step.** -/
theorem step (hp : Placed code k) {c : Call} (he : Entry c) (hmal : MallocSpec c.rt c.S)
    (hset : MemsetSpec c.S) (hcpy : MemcpySpec c.S) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : At2 k c.m0 frameSize (Out c) (heap c j) (node j) (fact c j) g st (rtRel c.σ.own)) :
    Goal k c j g st :=
  match j, hA with
  | 0, hA => entry_step hp he hmal hA
  | 1, hA => alloc1_step hp he hset hA
  | 2, hA => zeroed_step hp he hA
  | 3, hA => tab_step hp he hcpy hA
  | 4, hA => copied_step hp he hset hA
  | 5, hA => tabDone_step hp he hmal hA
  | 6, hA => alloc2_step hp he hA
  | _ + 7, hA => nib_step hp he hA

/-- **`BitFold::new` meets its contract**, the runtime's `malloc`, `memset` and `memcpy` meeting
theirs. -/
theorem new_spec (hp : Placed code k) {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hset : MemsetSpec S) (hcpy : MemcpySpec S) : NewSpec rt S := by
  intro σ ws m0 hpre
  let c : Call := ⟨rt, S, σ, ws, m0⟩
  have he : Entry c := Entry.of hpre
  rw [hp.label (j := 0) (by rfl), Nat.add_zero]
  exact Cfg.spec2 node (heap c) (fact c) (μ c) (step hp he hmal hset hcpy) (j := 0) (entry_at he)

end

end ProverX64V3Clmul.BitFold
