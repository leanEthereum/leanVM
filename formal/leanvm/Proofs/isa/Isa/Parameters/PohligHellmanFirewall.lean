import Isa.Parameters.PohligHellman

/-! **The kernel-checked Pohlig–Hellman constants read the field and its words' products alone.**
`PohligHellman` checks nine exponentiations in the kernel; it imports the field and the products and
powers on words (`Spec.Common.Field`, `common`'s `Common.PowN` with `Common.MulN`, `Common.MulNBits`
and `Common.MulNPoly`) and nothing of `isa`, so an edit of the discrete logarithm or its proofs
(`Zkvm/Extraction/Fast/DiscreteLog.lean`) rebuilds no check. This module fails to build if its
imports reach any other module of `isa`, `iop`, `snark`, `zkvm` or `guest`. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    [`Isa, `Iop, `Snark, `Zkvm, `Guest].any (·.isPrefixOf m) && m != `Isa.Parameters.PohligHellman
  unless reached.isEmpty do
    throwError m!"the Pohlig–Hellman constants import {reached.toList}: keep them on the field \
      and its words' products (see `Isa/Parameters/PohligHellmanFirewall.lean`)"
