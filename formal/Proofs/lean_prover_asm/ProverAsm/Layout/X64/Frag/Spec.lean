module

public import ProverAsm.Layout.X64.Frag.Exit
public import ProverAsm.Heavy

/-!
# `layout_of` and the `mu` check inlined into `cpu::prove_execution`: the fragment's contract

`layoutOfFrag_spec`: with `prove_execution`'s code placed at `k`, the fragment of `proveLayoutOfLoc` from
directive 69 meets `LayoutOfFragSpec`, its exits directive 118 (`Ok`) and 112 (`Err`), under `layout_of`'s
contract (`LayoutOfSpec`). The fragment does not dispatch: its exits state `FragRt` (the runtime after
`layout_of`), with no pool obligation.

The proof: `start_at` (`c0`), `start_call` (the walk to `layout_of`'s call, its contract, `cL`), `cL_exit` (the
`mu` check, the `Err` writes).
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **The `layout_of` fragment's contract** (`Contract.Layout.LayoutOfFragSpec`), from directive 69 to directive
118 or 112 of `prove_execution`'s code placed at `k`. -/
theorem layoutOfFrag_spec [Host] {k : Nat} (hp : Placed code k) (rt : Runtime) (S Sl : Nat) :
    LayoutOfFragSpec rt S Sl (Host.addrOf (k + 69)) (Host.addrOf (k + 118)) (Host.addrOf (k + 112))
      proveLayoutOfLoc := by
  intro hSl hlo σ pool wp cell T sc m h
  have hS8 : 8 ≤ S := by omega
  have h0 := start_at (k := k) h hS8 (Out := OutL S σ m) (H := fun _ _ => False) (P := P0 m) (fun _ hp => hp.2) rfl
  exact (start_call hp h hSl hlo h0.toRel).bind fun st hst =>
    hst.elim (fun ⟨_, hA⟩ => cL_exit hp h hS8 hA) fun hs => .done _ (.inr (.inr hs))

#guard_axioms layoutOfFrag_spec

end

end ProverAsm.Layout.X64.Frag
