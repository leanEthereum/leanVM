module

public import X86.Pilot.LayoutOfModel

/-!
# `cpu::layout::layout_of`: what `prove` reads of it

`layoutOf lb lm rows` is `layout_of(log_bytecode, log_mem, rows)` (`stable_prover/lean_vm_core/src/cpu/layout.rs`)
restricted to the fields `prove_scalars` reads (`LayoutV`): `shape.mu`, `rows`, `taus` and each placement's `n_vars`
and `offset`, over `LayoutOfModel`'s machine-word model (`col_kappas` over `col_kappa_sources`, `placements_of`,
`stack_offsets`, all wrapping as the release build does). The bus blocks are left out: `prove` passes them on whole.

`Prove2Model.Callees` fixes its layout to this model: `Callees.La` is `LayoutV`, `Callees.layoutOf` is `layoutOf`.
-/

namespace X86.Model.LeanVmCore.Layout

open X86.Pilot

@[expose] public section

/-- What `prove_scalars` reads of `layout_of`'s `Layout`. -/
structure LayoutV where
  /-- `shape.mu`. -/
  mu : Nat
  /-- `rows`. -/
  rows : List Nat
  /-- `taus`. -/
  taus : List Nat
  /-- `placements[i].n_vars`, `none` for a virtual column. -/
  places : List (Option Nat)
  /-- `placements[i]` as `(n_vars, offset)` words (`Placement::VIRTUAL` is `(u64::MAX, 0)`). -/
  placements : List (BitVec 64 × BitVec 64)

/-- `col_kappas(log_mem, log_bytecode, table_logs(rows))`. -/
def kappasOf (lb lm : Nat) (rows : List Nat) : List (Option (BitVec 64)) :=
  LayoutOf.kappas (BitVec.ofNat 64 lb) (BitVec.ofNat 64 lm) (LayoutOf.tau fun t => rows.getD t 0)

/-- **`layout_of(log_bytecode, log_mem, rows)`**, the fields `prove` reads. -/
def layoutOf (lb lm : Nat) (rows : List Nat) : LayoutV :=
  ⟨LayoutOf.mu (kappasOf lb lm rows), (List.range 6).map (rows.getD · 0),
    (List.range 6).map (LayoutOf.tau fun t => rows.getD t 0), (kappasOf lb lm rows).map (Option.map BitVec.toNat),
    LayoutOf.placements (kappasOf lb lm rows)⟩

end

end X86.Model.LeanVmCore.Layout
