import Isa.Parameters.PohligHellman

/-! **The kernel-checked Pohlig–Hellman constants read the field alone.** `PohligHellman` checks
nine exponentiations in the kernel; it imports `Common.Statement.Field` and none of the proofs that were
`lean_vm`'s, so an edit of the discrete logarithm or its proofs (`Fast/DiscreteLog.lean`) rebuilds no
check. This module fails to build if its imports reach any other module of them (`cost`, `iop`, `isa`,
`pcs`, `zkvm`, `guest`, and `Common.FieldBits`, `Common.GetElemDecide`). -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    [`Common.FieldBits, `Common.GetElemDecide, `Cost, `Iop, `Isa, `Pcs, `Zkvm, `Guest].any (·.isPrefixOf m) &&
      m != `Isa.Parameters.PohligHellman
  unless reached.isEmpty do
    throwError m!"the Pohlig–Hellman constants import {reached.toList}: keep them on the field \
      alone (see `LeanVM/Parameters/PohligHellmanFirewall.lean`)"
