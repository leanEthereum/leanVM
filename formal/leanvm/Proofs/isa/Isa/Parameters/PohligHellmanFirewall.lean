import Isa.Parameters.PohligHellman

/-! **The kernel-checked Pohlig–Hellman constants read the field alone.** `PohligHellman` checks
nine exponentiations in the kernel; it imports `Spec.Common.Field` and nothing of `isa`, so
an edit of the discrete logarithm or its proofs (`Zkvm/Extraction/Fast/DiscreteLog.lean`) rebuilds no check. This
module fails to build if its imports reach any other module of `isa`, `iop`, `snark`, `zkvm` or `guest`. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    [`Isa, `Iop, `Snark, `Zkvm, `Guest].any (·.isPrefixOf m) && m != `Isa.Parameters.PohligHellman
  unless reached.isEmpty do
    throwError m!"the Pohlig–Hellman constants import {reached.toList}: keep them on the field \
      alone (see `Isa/Parameters/PohligHellmanFirewall.lean`)"
